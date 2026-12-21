import Biscuit.Authorizer
import BiscuitProofs.Crypto.PayloadInjectivity
import BiscuitProofs.Crypto.ChainSecurity
import BiscuitProofs.Format.CodecSoundness
import BiscuitProofs.Datalog.Monotonicity

/-!
# End-to-End Composition Proofs (`BiscuitProofs.EndToEnd`)

Composes all three formal proof pillars with `Biscuit.Authorizer`:
1. **Wire + Verification Soundness**: `raw_bytes_verify_sound`, `parseToken_verify_sound`,
   and `parseToken_authorize_requires_valid_chain` (combining `CodecSoundness`, `ChainSecurity`,
   and `Biscuit.Authorizer`).
2. **End-to-End Raw-Byte Cryptographic Security**: `biscuit_raw_bytes_seal_immutable`,
   `biscuit_raw_bytes_third_party_bound`, `biscuit_raw_bytes_non_stripping`, and
   `biscuit_raw_bytes_unforgeable` (lifting `ChainSecurity`'s `VCVio` EUF-CMA reductions
   directly to serialized wire bytes decoded via `decodeRawToken`).
3. **End-to-End Authorization Monotonicity & Non-Escalation**:
   `biscuit_end_to_end_attenuation_monotonicity` (lifting `Monotonicity.attenuation_monotonicity`
   and `Monotonicity.fact_non_escalation`).
4. **Master End-to-End Theorem**: `biscuit_end_to_end_security`.
-/

namespace BiscuitProofs

open Biscuit
open Biscuit.Crypto
open Biscuit.Crypto.Payload
open Biscuit.Format
open Biscuit.Format.Protobuf
open Biscuit.Datalog
open BiscuitProofs.Crypto
open BiscuitProofs.Format
open BiscuitProofs.Datalog
open OracleSpec OracleComp ENNReal

/-! ## 1. Raw-Byte Token Verification Soundness -/

/-- **Raw-Byte Token Verification Soundness**:
    If serialized bytes decode via `decodeRawToken` to `tok` and pass `verifyChain` under `rootPk`,
    then `tok` satisfies `ChainValid` under `rootPk`, and no distinct canonical `RawToken`
    fitting within `limits` can serialize to `bytes`. -/
theorem raw_bytes_verify_sound {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (bytes : ByteArray)
    (tok : RawToken) (allowSealed : Bool := true) (limits : DecodeLimits := {})
    (hdec : decodeRawToken bytes limits = .ok tok)
    (hver : verifyChain S.toSignatureSuite rootPk tok allowSealed = .ok ()) :
    ChainValid S rootPk tok allowSealed ∧
    (∀ tok' : RawToken,
      3 ≤ limits.maxDepth →
      RawTokenFits64 tok' →
      (encodeRawToken tok').size ≤ limits.maxMessageSize →
      encodeRawToken tok' = bytes →
      tok' = tok) := by
  refine ⟨(verifyChain_ok_iff S rootPk tok allowSealed).mp hver, ?_⟩
  intro tok' hd hfit hlim henc
  have hrt := rawToken_roundtrip tok' limits hd hfit hlim
  rw [henc, hdec] at hrt
  exact Except.ok.inj hrt.symm

/-- **High-Level `parseToken` Verification Soundness**:
    If `Biscuit.parseToken` succeeds on raw wire `bytes`, then `bytes` decodes to `tok.raw`,
    `tok.raw` satisfies `ChainValid` under `rootPk`, and `tok.raw` is the unique canonical
    preimage of `bytes` under `encodeRawToken`. -/
theorem parseToken_verify_sound {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (bytes : ByteArray)
    (tok : Token) (allowSealed : Bool := true) (limits : DecodeLimits := {})
    (hparse : Biscuit.parseToken S.toSignatureSuite rootPk bytes allowSealed limits = .ok tok) :
    decodeRawToken bytes limits = .ok tok.raw ∧
    ChainValid S rootPk tok.raw allowSealed ∧
    (∀ tok' : RawToken,
      3 ≤ limits.maxDepth →
      RawTokenFits64 tok' →
      (encodeRawToken tok').size ≤ limits.maxMessageSize →
      encodeRawToken tok' = bytes →
      tok' = tok.raw) := by
  unfold Biscuit.parseToken at hparse
  cases hdec : decodeRawToken bytes limits with
  | error e =>
      simp [hdec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hparse
  | ok raw =>
      simp only [hdec, pure, Except.pure, bind, Except.bind] at hparse
      cases hver : verifyChain S.toSignatureSuite rootPk raw allowSealed with
      | error e =>
          simp [hver, throw, throwThe, MonadExceptOf.throw] at hparse
      | ok u =>
          simp only [hver] at hparse
          have hrawEq : tok.raw = raw := by
            revert hparse
            generalize (forIn' (m := Except AuthError) [0 : (#[raw.authority] ++ raw.blocks).size]
              (SymbolTable.empty, Array.mkEmpty (#[raw.authority] ++ raw.blocks).size) _) = loopRes
            intro hparse
            cases loopRes with
            | error _ => cases hparse
            | ok st =>
                cases hparse
                rfl
          rw [hrawEq]
          exact ⟨rfl, raw_bytes_verify_sound S rootPk bytes raw allowSealed limits hdec hver⟩

/-- **End-to-End `parseToken` + `Authorizer.addToken` + `Authorizer.authorize` Gate**:
    Whenever raw wire `bytes` are parsed with `Biscuit.parseToken`, loaded into an `Authorizer`
    via `Authorizer.addToken`, and allowed by `Authorizer.authorize`, `parseToken` succeeded on
    `bytes`, yielding a decoded token `tok` satisfying `ChainValid` and canonical wire-encoding
    uniqueness. -/
theorem parseToken_authorize_requires_valid_chain {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (bytes : ByteArray)
    (auth0 : Authorizer) (allowSealed : Bool := true) (decodeLimits : DecodeLimits := {})
    (idx : Nat)
    (hallow : (do
      let tok ← Biscuit.parseToken S.toSignatureSuite rootPk bytes allowSealed decodeLimits
      let auth ← auth0.addToken tok
      pure auth.authorize) = .ok (.allow idx)) :
    ∃ tok : Token,
      Biscuit.parseToken S.toSignatureSuite rootPk bytes allowSealed decodeLimits = .ok tok ∧
      decodeRawToken bytes decodeLimits = .ok tok.raw ∧
      ChainValid S rootPk tok.raw allowSealed ∧
      (∀ tok' : RawToken,
        3 ≤ decodeLimits.maxDepth →
        RawTokenFits64 tok' →
        (encodeRawToken tok').size ≤ decodeLimits.maxMessageSize →
        encodeRawToken tok' = bytes →
        tok' = tok.raw) := by
  cases hparse : Biscuit.parseToken S.toSignatureSuite rootPk bytes allowSealed decodeLimits with
  | error e =>
      simp [hparse, bind, Except.bind] at hallow
  | ok tok =>
      exact ⟨tok, rfl, parseToken_verify_sound S rootPk bytes tok allowSealed decodeLimits hparse⟩

/-! ## 2. End-to-End Raw-Byte Cryptographic Security (`VCVio`) -/

section RawBytesSecurity

open scoped Classical

/-- Placeholder `RawToken` used when raw-byte decoding fails in lifted reductions. -/
def dummyRawToken : RawToken where
  authority := {
    block := ByteArray.empty
    nextKey := { algorithm := .ed25519, bytes := ByteArray.empty }
    signature := ByteArray.empty
  }
  blocks := #[]
  proof := .nextSecret ByteArray.empty

/-- Decode raw wire bytes, falling back to `dummyRawToken` on decode error. -/
def decodeRawTokenOrDummy (bytes : ByteArray) (limits : DecodeLimits := {}) : RawToken :=
  match decodeRawToken bytes limits with
  | .ok tok => tok
  | .error _ => dummyRawToken

private lemma evalDist_bind_pure_bool_le {α : Type} (joint : ProbComp α) (f g : α → Bool)
    (himp : ∀ x ∈ support joint, f x = true → g x = true) :
    𝒟[joint >>= fun x => pure (f x)] {true} ≤ 𝒟[joint >>= fun x => pure (g x)] {true} := by
  refine OracleComp.evalDist_bind_apply_mono_of_support joint _ _ (measurableSet_singleton true) ?_
  intro x hx
  cases hfx : f x with
  | false => simp
  | true => simp [himp x hx hfx]

private lemma runWithLoggedOracle_bind_pure {ι : Type} {spec : OracleSpec ι}
    {α β : Type} (impl : QueryImpl spec ProbComp)
    (oa : OracleComp (unifSpec + spec) α) (f : α → β) :
    OracleComp.runWithLoggedOracle impl (oa >>= fun a => pure (f a)) =
      (fun p => (f p.1, p.2)) <$> OracleComp.runWithLoggedOracle impl oa := by
  simp only [OracleComp.runWithLoggedOracle, simulateQ_bind, simulateQ_pure,
    WriterT.run_bind, WriterT.run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
  congr 1; funext x; simp

/-! ### 2a. Raw-Byte Seal Immutability -/

/-- Raw-byte adversary attempting to extend a serialized sealed token. -/
structure RawBytesSealAdversary where
  main (sealedBytes : ByteArray) : ProbComp ByteArray

/-- Lift a raw-byte seal adversary to a `RawToken`-level `SealImmutabilityAdversary`. -/
def liftRawSealAdv (limits : DecodeLimits) (adv : RawBytesSealAdversary) :
    SealImmutabilityAdversary where
  main sealedTok := do
    let bytes' ← adv.main (encodeRawToken sealedTok)
    pure (decodeRawTokenOrDummy bytes' limits)

/-- Winning predicate on raw wire bytes for seal immutability: bytes must decode and verify. -/
noncomputable def rawBytesSealWin (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (limits : DecodeLimits)
    (pk : ByteArray) (bytes' : ByteArray) : Bool :=
  match decodeRawToken bytes' limits with
  | .ok tok' => sealImmutabilityWin S alg rootPk prefixTok pk tok'
  | .error _ => false

/-- Raw-byte seal immutability security experiment. -/
noncomputable def rawBytesSealExperiment (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (limits : DecodeLimits)
    (adv : RawBytesSealAdversary) : ProbComp Bool := do
  let (pk, sk) ← (S.algOf alg).keygen
  let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
  let finalSig ← (S.algOf alg).sign pk sk sealMsg
  let bytes' ← adv.main (encodeRawToken (makeSealedPrefix alg prefixTok pk finalSig))
  pure (rawBytesSealWin S alg rootPk prefixTok limits pk bytes')

/-- Raw-byte seal immutability advantage. -/
noncomputable def rawBytesSealAdvantage (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (limits : DecodeLimits)
    (adv : RawBytesSealAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (rawBytesSealExperiment S alg rootPk prefixTok limits adv) {true}

/-- **End-to-End Raw-Byte Seal Immutability**:
    Any adversary receiving serialized wire bytes of a sealed token and producing raw wire bytes
    that decode via `decodeRawToken` and verify as an extended v1 token reduces directly to
    EUF-CMA under `pk_n`. -/
theorem biscuit_raw_bytes_seal_immutable
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (rootPk : PublicKey)
    (prefixTok : RawToken) (limits : DecodeLimits)
    (hproto : prefixTok.lastBlock.block.size = 0 ∨ prefixTok.lastBlock.block.get! 0 ≠ 0)
    (adv : RawBytesSealAdversary) :
    rawBytesSealAdvantage S alg rootPk prefixTok limits adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (sealImmutabilityReduction S alg prefixTok (liftRawSealAdv limits adv)) := by
  have hlift : rawBytesSealAdvantage S alg rootPk prefixTok limits adv ≤
      sealImmutabilityAdvantage S alg rootPk prefixTok (liftRawSealAdv limits adv) := by
    let joint : ProbComp (ByteArray × ByteArray) := do
      let (pk, sk) ← (S.algOf alg).keygen
      let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
      let finalSig ← (S.algOf alg).sign pk sk sealMsg
      let bytes' ← adv.main (encodeRawToken (makeSealedPrefix alg prefixTok pk finalSig))
      pure (pk, bytes')
    let f : ByteArray × ByteArray → Bool := fun t => rawBytesSealWin S alg rootPk prefixTok limits t.1 t.2
    let g : ByteArray × ByteArray → Bool := fun t =>
      sealImmutabilityWin S alg rootPk prefixTok t.1 (decodeRawTokenOrDummy t.2 limits)
    have hL : rawBytesSealExperiment S alg rootPk prefixTok limits adv = (joint >>= fun t => pure (f t)) := by
      simp [rawBytesSealExperiment, joint, f]
    have hR : sealImmutabilityExperiment S alg rootPk prefixTok (liftRawSealAdv limits adv) =
        (joint >>= fun t => pure (g t)) := by
      simp [sealImmutabilityExperiment, liftRawSealAdv, joint, g]
    rw [rawBytesSealAdvantage, sealImmutabilityAdvantage,
      ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, hL, hR]
    refine evalDist_bind_pure_bool_le joint f g ?_
    rintro ⟨pk, bytes'⟩ _ hf
    dsimp only [f, g, rawBytesSealWin, decodeRawTokenOrDummy] at hf ⊢
    cases hdec : decodeRawToken bytes' limits with
    | error _ => simp [hdec] at hf
    | ok tok' => simpa [hdec] using hf
  exact hlift.trans (seal_immutability S alg rootPk prefixTok hproto (liftRawSealAdv limits adv))

/-! ### 2b. Raw-Byte Third-Party Non-Transplantability -/

/-- Raw-byte adversary with access to a third-party external-signature issuer oracle,
    outputting raw serialized wire bytes. -/
structure RawBytesThirdPartyAdversary where
  main (extPk : ByteArray) :
    OracleComp (unifSpec + ThirdPartyOracleSpec) (PublicKey × ByteArray × Nat)

/-- Lift a raw-byte third-party adversary to a `RawToken`-level `ThirdPartyAdversary`. -/
def liftRawThirdPartyAdv (limits : DecodeLimits) (adv : RawBytesThirdPartyAdversary) :
    ThirdPartyAdversary where
  main extPk := do
    let (rootPk, bytes', blkIdx) ← adv.main extPk
    pure (rootPk, decodeRawTokenOrDummy bytes' limits, blkIdx)

/-- Winning predicate on raw wire bytes for third-party non-transplantability. -/
noncomputable def rawBytesThirdPartyWin (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (limits : DecodeLimits) (extPk : ByteArray) (rootPk : PublicKey)
    (bytes' : ByteArray) (blkIdx : Nat) (log : QueryLog ThirdPartyOracleSpec) : Bool :=
  match decodeRawToken bytes' limits with
  | .ok tok => thirdPartyTransplantWin S extAlg extPk rootPk tok blkIdx log
  | .error _ => false

/-- Raw-byte third-party non-transplantability experiment. -/
noncomputable def rawBytesThirdPartyExperiment (S : DeterministicSuite unifSpec)
    (extAlg : Algorithm) (limits : DecodeLimits) (adv : RawBytesThirdPartyAdversary) :
    ProbComp Bool := do
  let (extPk, extSk) ← (S.algOf extAlg).keygen
  let ((rootPk, bytes', blkIdx), log) ←
    OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) (adv.main extPk)
  pure (rawBytesThirdPartyWin S extAlg limits extPk rootPk bytes' blkIdx log)

/-- Raw-byte third-party non-transplantability advantage. -/
noncomputable def rawBytesThirdPartyAdvantage (S : DeterministicSuite unifSpec)
    (extAlg : Algorithm) (limits : DecodeLimits) (adv : RawBytesThirdPartyAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (rawBytesThirdPartyExperiment S extAlg limits adv) {true}

/-- **End-to-End Raw-Byte Third-Party Binding**:
    Replaying or forging a third-party `ExternalSignature` inside raw serialized token bytes
    onto a fresh `(blockData, prevSig)` lineage reduces directly to EUF-CMA under `external_pk`. -/
theorem biscuit_raw_bytes_third_party_bound
    (S : DeterministicSuite unifSpec) (extAlg : Algorithm) (limits : DecodeLimits)
    (adv : RawBytesThirdPartyAdversary) :
    rawBytesThirdPartyAdvantage S extAlg limits adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (thirdPartyReduction S extAlg (liftRawThirdPartyAdv limits adv)) := by
  have hlift : rawBytesThirdPartyAdvantage S extAlg limits adv ≤
      thirdPartyTransplantAdvantage S extAlg (liftRawThirdPartyAdv limits adv) := by
    let joint : ProbComp (ByteArray × PublicKey × ByteArray × Nat × QueryLog ThirdPartyOracleSpec) := do
      let (extPk, extSk) ← (S.algOf extAlg).keygen
      let ((rootPk, bytes', blkIdx), log) ←
        OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) (adv.main extPk)
      pure (extPk, rootPk, bytes', blkIdx, log)
    let f : ByteArray × PublicKey × ByteArray × Nat × QueryLog ThirdPartyOracleSpec → Bool :=
      fun t => rawBytesThirdPartyWin S extAlg limits t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
    let g : ByteArray × PublicKey × ByteArray × Nat × QueryLog ThirdPartyOracleSpec → Bool :=
      fun t => thirdPartyTransplantWin S extAlg t.1 t.2.1
        (decodeRawTokenOrDummy t.2.2.1 limits) t.2.2.2.1 t.2.2.2.2
    have hL : rawBytesThirdPartyExperiment S extAlg limits adv = (joint >>= fun t => pure (f t)) := by
      simp [rawBytesThirdPartyExperiment, joint, f]
    have hR : thirdPartyTransplantExperiment S extAlg (liftRawThirdPartyAdv limits adv) =
        (joint >>= fun t => pure (g t)) := by
      unfold thirdPartyTransplantExperiment liftRawThirdPartyAdv
      simp only [runWithLoggedOracle_bind_pure, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, joint, g]
    rw [rawBytesThirdPartyAdvantage, thirdPartyTransplantAdvantage,
      ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, hL, hR]
    refine evalDist_bind_pure_bool_le joint f g ?_
    rintro ⟨extPk, rootPk, bytes', blkIdx, log⟩ _ hf
    dsimp only [f, g, rawBytesThirdPartyWin, decodeRawTokenOrDummy] at hf ⊢
    cases hdec : decodeRawToken bytes' limits with
    | error _ => simp [hdec] at hf
    | ok tok => simpa [hdec] using hf
  exact hlift.trans (third_party_non_transplantable S extAlg (liftRawThirdPartyAdv limits adv))

/-! ### 2c. Raw-Byte Attenuation Non-Stripping -/

/-- Raw-byte adversary attempting to strip an attenuation block from serialized wire bytes. -/
structure RawBytesAttenuationStripAdversary where
  main (honestBytes : ByteArray) : ProbComp ByteArray

/-- Lift a raw-byte attenuation-stripping adversary to `AttenuationStripAdversary`. -/
def liftRawAttStripAdv (limits : DecodeLimits) (adv : RawBytesAttenuationStripAdversary) :
    AttenuationStripAdversary where
  main honestTok := do
    let bytes' ← adv.main (encodeRawToken honestTok)
    pure (decodeRawTokenOrDummy bytes' limits)

/-- Winning predicate on raw wire bytes for attenuation non-stripping. -/
noncomputable def rawBytesAttStripWin (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (limits : DecodeLimits)
    (pk honestMsg : ByteArray) (bytes' : ByteArray) : Bool :=
  match decodeRawToken bytes' limits with
  | .ok tok' => attenuationStripWin S alg rootPk prefixTok pk honestMsg tok'
  | .error _ => false

/-- Raw-byte attenuation non-stripping experiment. -/
noncomputable def rawBytesAttStripExperiment (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (limits : DecodeLimits)
    (adv : RawBytesAttenuationStripAdversary) : ProbComp Bool := do
  let (pk, sk) ← (S.algOf alg).keygen
  let (nextPk, nextSk) ← (S.algOf nextAlg).keygen
  let nextKp : KeyPair := ⟨⟨nextAlg, nextPk⟩, ⟨nextAlg, nextSk⟩⟩
  let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
    (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
  let attSig ← (S.algOf alg).sign pk sk honestMsg
  let bytes' ← adv.main (encodeRawToken
    (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig))
  pure (rawBytesAttStripWin S alg rootPk prefixTok limits pk honestMsg bytes')

/-- Raw-byte attenuation non-stripping advantage. -/
noncomputable def rawBytesAttStripAdvantage (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (limits : DecodeLimits)
    (adv : RawBytesAttenuationStripAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist
    (rawBytesAttStripExperiment S alg rootPk prefixTok attData nextAlg attExtSig? limits adv) {true}

/-- **End-to-End Raw-Byte Attenuation Non-Stripping**:
    Dropping or replacing attenuation block `i ≥ 1` on serialized wire bytes reduces directly
    to EUF-CMA under `pk_{i-1}`. -/
theorem biscuit_raw_bytes_non_stripping
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (rootPk : PublicKey)
    (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (limits : DecodeLimits)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : RawBytesAttenuationStripAdversary) :
    rawBytesAttStripAdvantage S alg rootPk prefixTok attData nextAlg attExtSig? limits adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (attenuationStripReduction S alg prefixTok attData nextAlg attExtSig?
          (liftRawAttStripAdv limits adv)) := by
  have hlift : rawBytesAttStripAdvantage S alg rootPk prefixTok attData nextAlg attExtSig? limits adv ≤
      attenuationStripAdvantage S alg rootPk prefixTok attData nextAlg attExtSig?
        (liftRawAttStripAdv limits adv) := by
    let joint : ProbComp (ByteArray × ByteArray × ByteArray) := do
      let (pk, sk) ← (S.algOf alg).keygen
      let (nextPk, nextSk) ← (S.algOf nextAlg).keygen
      let nextKp : KeyPair := ⟨⟨nextAlg, nextPk⟩, ⟨nextAlg, nextSk⟩⟩
      let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
        (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
      let attSig ← (S.algOf alg).sign pk sk honestMsg
      let bytes' ← adv.main (encodeRawToken
        (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig))
      pure (pk, honestMsg, bytes')
    let f : ByteArray × ByteArray × ByteArray → Bool :=
      fun t => rawBytesAttStripWin S alg rootPk prefixTok limits t.1 t.2.1 t.2.2
    let g : ByteArray × ByteArray × ByteArray → Bool :=
      fun t => attenuationStripWin S alg rootPk prefixTok t.1 t.2.1 (decodeRawTokenOrDummy t.2.2 limits)
    have hL : rawBytesAttStripExperiment S alg rootPk prefixTok attData nextAlg attExtSig? limits adv =
        (joint >>= fun t => pure (f t)) := by
      simp [rawBytesAttStripExperiment, joint, f]
    have hR : attenuationStripExperiment S alg rootPk prefixTok attData nextAlg attExtSig?
          (liftRawAttStripAdv limits adv) =
        (joint >>= fun t => pure (g t)) := by
      simp [attenuationStripExperiment, liftRawAttStripAdv, joint, g]
    rw [rawBytesAttStripAdvantage, attenuationStripAdvantage,
      ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, hL, hR]
    refine evalDist_bind_pure_bool_le joint f g ?_
    rintro ⟨pk, honestMsg, bytes'⟩ _ hf
    dsimp only [f, g, rawBytesAttStripWin, decodeRawTokenOrDummy] at hf ⊢
    cases hdec : decodeRawToken bytes' limits with
    | error _ => simp [hdec] at hf
    | ok tok' => simpa [hdec] using hf
  exact hlift.trans
    (attenuation_non_stripping S alg rootPk prefixTok attData nextAlg attExtSig?
      hSignFromSk (liftRawAttStripAdv limits adv))

/-! ### 2d. Raw-Byte Multi-Block Chain Unforgeability -/

/-- Raw-byte adversary attempting to forge a valid serialized Biscuit token against an
    `(L + 1)`-block honest v1 chain. -/
structure RawBytesChainForgeAdversary where
  main (rootPk : ByteArray) (honestBytes : ByteArray) : ProbComp ByteArray

/-- Lift a raw-byte chain forgery adversary to `ChainForgeAdversary`. -/
def liftRawChainForgeAdv (limits : DecodeLimits) (adv : RawBytesChainForgeAdversary) :
    ChainForgeAdversary where
  main rootPk honestTok := do
    let bytes' ← adv.main rootPk (encodeRawToken honestTok)
    pure (decodeRawTokenOrDummy bytes' limits)

/-- Winning predicate on raw wire bytes for multi-block chain unforgeability. -/
noncomputable def rawBytesChainForgeWin (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (L : ℕ) (limits : DecodeLimits) (keys : Fin (L + 2) → ByteArray × ByteArray)
    (pairs : Fin (L + 1) → ByteArray × Signature) (bytes' : ByteArray) : Bool :=
  match decodeRawToken bytes' limits with
  | .ok tok' => decide (∃ k : Fin (L + 1), chainForgeAt S alg L keys pairs tok' k = true)
  | .error _ => false

/-- Raw-byte multi-block chain unforgeability experiment. -/
noncomputable def rawBytesChainForgeExperiment (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (L : ℕ) (blockDatas : Fin (L + 1) → ByteArray) (limits : DecodeLimits)
    (adv : RawBytesChainForgeAdversary) : ProbComp Bool := do
  let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
  let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keys L (Nat.le_refl L)
  let bytes' ← adv.main (keys ⟨0, by omega⟩).1 (encodeRawToken honestTok)
  pure (rawBytesChainForgeWin S alg L limits keys pairs bytes')

/-- Raw-byte multi-block chain unforgeability advantage. -/
noncomputable def rawBytesChainForgeAdvantage (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (L : ℕ) (blockDatas : Fin (L + 1) → ByteArray) (limits : DecodeLimits)
    (adv : RawBytesChainForgeAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist
    (rawBytesChainForgeExperiment S alg L blockDatas limits adv) {true}

/-- **End-to-End Raw-Byte Chain Unforgeability**:
    Over an `(L + 1)`-block honest v1 chain serialized to raw Protobuf bytes, any raw-byte
    forgery adversary's advantage (decoded via `decodeRawToken` and verified via `verifyChain`)
    is bounded by `(L + 1)` times the EUF-CMA advantage of `chainReduction`. -/
theorem biscuit_raw_bytes_unforgeable
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (limits : DecodeLimits)
    (adv : RawBytesChainForgeAdversary) :
    rawBytesChainForgeAdvantage S alg L blockDatas limits adv ≤
      (L + 1 : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (chainReduction S alg L blockDatas (liftRawChainForgeAdv limits adv)) := by
  have hlift : rawBytesChainForgeAdvantage S alg L blockDatas limits adv ≤
      chainForgeAdvantage S alg L blockDatas (liftRawChainForgeAdv limits adv) := by
    let joint : ProbComp ((Fin (L + 2) → ByteArray × ByteArray) ×
        (Fin (L + 1) → ByteArray × Signature) × ByteArray) := do
      let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
      let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keys L (Nat.le_refl L)
      let bytes' ← adv.main (keys ⟨0, by omega⟩).1 (encodeRawToken honestTok)
      pure (keys, pairs, bytes')
    let f : (Fin (L + 2) → ByteArray × ByteArray) ×
        (Fin (L + 1) → ByteArray × Signature) × ByteArray → Bool :=
      fun t => rawBytesChainForgeWin S alg L limits t.1 t.2.1 t.2.2
    let g : (Fin (L + 2) → ByteArray × ByteArray) ×
        (Fin (L + 1) → ByteArray × Signature) × ByteArray → Bool :=
      fun t => decide (∃ k : Fin (L + 1),
        chainForgeAt S alg L t.1 t.2.1 (decodeRawTokenOrDummy t.2.2 limits) k = true)
    have hL : rawBytesChainForgeExperiment S alg L blockDatas limits adv =
        (joint >>= fun t => pure (f t)) := by
      simp [rawBytesChainForgeExperiment, joint, f]
    have hR : chainForgeExperiment S alg L blockDatas (liftRawChainForgeAdv limits adv) =
        (joint >>= fun t => pure (g t)) := by
      simp [chainForgeExperiment, liftRawChainForgeAdv, joint, g]
    rw [rawBytesChainForgeAdvantage, chainForgeAdvantage,
      ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, hL, hR]
    refine evalDist_bind_pure_bool_le joint f g ?_
    rintro ⟨keys, pairs, bytes'⟩ _ hf
    dsimp only [f, g, rawBytesChainForgeWin] at hf ⊢
    rw [decide_eq_true_eq]
    dsimp only [decodeRawTokenOrDummy]
    cases hdec : decodeRawToken bytes' limits with
    | error _ => simp [hdec] at hf
    | ok tok' =>
        simp only [hdec, decide_eq_true_eq] at hf
        exact hf
  exact hlift.trans
    (chain_euf_cma_unforgeable S alg L blockDatas (liftRawChainForgeAdv limits adv))

end RawBytesSecurity

/-! ## 3. End-to-End Authorization Monotonicity & Non-Escalation -/

/-- **End-to-End Authorization Monotonicity & Non-Escalation**:
    Appending any attenuation block `B = (factsB, rulesB, checksB)` at block index `k ≥ 1`
    to an authority-scoped token + authorizer `(wT, rulesT, checksT, policies)`:
    1. **Attenuation Monotonicity**: If `(T ++ [B])` is allowed with `policyIndex`, then `T`
       is also allowed with the exact same `policyIndex`.
    2. **Base-Fact Isolation**: Adding `B`'s base facts leaves the authority-trusted fact slice
       (`{.authorizer, .block 0}`) invariant.
    3. **Fact Non-Escalation**: No rule in `B` (regardless of its `trusting` annotations) can
       derive any new fact trusted by `authorityTrustedOrigins`. -/
theorem biscuit_end_to_end_attenuation_monotonicity
    (wT : World) (rulesT : Array ScopedRule) (checksT : Array ScopedCheck) (policies : Array Policy)
    (k : Nat) (hk : k ≥ 1)
    (factsB : Array Fact) (rulesB : Array ScopedRule) (checksB : Array ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : Expr.FfiTable)
    (hcap : StepCapOk limits.maxSteps wT.steps)
    (hrulesT : ∀ sr ∈ rulesT.toList,
      (sr.origin = .authorizer ∨ sr.origin = .block 0) ∧
      IsAuthorityScoped sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys)
    (hchecksT : ∀ sc ∈ checksT.toList, ∀ q ∈ sc.check.queries.toList,
      IsAuthorityScoped sc.origin q.scopes sc.blockScopes st.publicKeys extKeys)
    (hpolicies : ∀ pol ∈ policies.toList, ∀ q ∈ pol.queries.toList,
      IsAuthorityScoped .authorizer q.scopes #[] st.publicKeys extKeys)
    (hrulesB : ∀ sr ∈ rulesB.toList, sr.origin = .block k) :
    (∀ policyIndex,
      Authorizes (wT.addFacts (.block k) factsB) (rulesT ++ rulesB) (checksT ++ checksB)
        policies st extKeys limits ffi policyIndex →
      Authorizes wT rulesT checksT policies st extKeys limits ffi policyIndex) ∧
    (trustedSlice authorityTrustedOrigins (wT.addFacts (.block k) factsB).facts =
      trustedSlice authorityTrustedOrigins wT.facts) ∧
    (∀ w' tf,
      (wT.addFacts (.block k) factsB).runRules rulesB st extKeys limits ffi = .ok w' →
      tf ∈ w'.facts.toList →
      tf ∉ (wT.addFacts (.block k) factsB).facts.toList →
      authorityTrustedOrigins.trusts tf.origins = false) := by
  refine ⟨fun policyIndex hallow =>
    attenuation_monotonicity wT rulesT checksT policies k hk factsB rulesB checksB
      st extKeys limits ffi policyIndex hcap hrulesT hchecksT hpolicies hrulesB hallow,
    (trustedSlice_addFacts_attenuation wT k hk factsB).1, ?_⟩
  intro w' tf hrun hmem hnew
  exact fact_non_escalation (wT.addFacts (.block k) factsB) rulesB st extKeys limits ffi w'
    (fun sr hsr => ⟨k, hk, hrulesB sr hsr⟩) hrun tf hmem hnew

/-! ## 4. Master End-to-End Biscuit Security Theorem -/

/-- **Master End-to-End Security Theorem**:
    Unifies the complete Eclipse Biscuit wire → cryptographic → Datalog security stack:
    1. **Wire & Cryptographic Gate (`parseToken` + `Authorizer`)**: Every `.allow` authorization
       on raw wire bytes guarantees `parseToken` succeeded, `ChainValid` holds under `rootPk`, and
       no distinct canonical `RawToken` produces those bytes (`CodecSoundness` + `ChainSecurity`).
    2. **v1 Payload Domain Separation**: `blockPayloadV1`, `externalPayloadV1`, and valid-block
       `sealPayload` occupy pairwise disjoint byte domains (`PayloadInjectivity`).
    3. **Raw-Byte Chain Unforgeability (`VCVio`)**: Any adversary against an `(L + 1)`-block
       serialized v1 chain has forgery advantage bounded by `(L + 1)` times the EUF-CMA advantage
       of `chainReduction` (`CodecSoundness` + `ChainSecurity`).
    4. **Attenuation Monotonicity & Non-Escalation**: Appending any block `k ≥ 1` cannot escalate
       authority-trusted facts and can only narrow allowed authorization decisions (`Monotonicity`). -/
theorem biscuit_end_to_end_security
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (decodeLimits : DecodeLimits)
    (adv : RawBytesChainForgeAdversary) :
    -- (1) Wire & Verification Soundness of `parseToken` → `Authorizer.addToken` → `Authorizer.authorize`
    (∀ (rootPk : PublicKey) (bytes : ByteArray) (auth0 : Authorizer)
       (allowSealed : Bool) (idx : Nat),
      (do
        let tok ← Biscuit.parseToken S.toSignatureSuite rootPk bytes allowSealed decodeLimits
        let auth ← auth0.addToken tok
        pure auth.authorize) = .ok (.allow idx) →
      ∃ tok : Token,
        Biscuit.parseToken S.toSignatureSuite rootPk bytes allowSealed decodeLimits = .ok tok ∧
        decodeRawToken bytes decodeLimits = .ok tok.raw ∧
        ChainValid S rootPk tok.raw allowSealed ∧
        (∀ tok' : RawToken,
          3 ≤ decodeLimits.maxDepth →
          RawTokenFits64 tok' →
          (encodeRawToken tok').size ≤ decodeLimits.maxMessageSize →
          encodeRawToken tok' = bytes →
          tok' = tok.raw)) ∧
    -- (2) v1 Payload Domain Separation
    (∀ d₁ pk₁ ps₁ es₁ d₂ ps₂,
      blockPayloadV1 d₁ pk₁ ps₁ es₁ ≠ externalPayloadV1 d₂ ps₂) ∧
    (∀ d₁ pk₁ s₁ d₂ pk₂ ps₂ es₂,
      (d₁.size = 0 ∨ d₁.get! 0 ≠ 0) →
      sealPayload d₁ pk₁ s₁ ≠ blockPayloadV1 d₂ pk₂ ps₂ es₂) ∧
    -- (3) Raw-Byte Multi-Block Chain EUF-CMA Unforgeability
    (rawBytesChainForgeAdvantage S alg L blockDatas decodeLimits adv ≤
      (L + 1 : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (chainReduction S alg L blockDatas (liftRawChainForgeAdv decodeLimits adv))) ∧
    -- (4) Datalog Attenuation Monotonicity & Non-Escalation
    (∀ (wT : World) (rulesT : Array ScopedRule) (checksT : Array ScopedCheck)
       (policies : Array Policy) (k : Nat) (_ : k ≥ 1)
       (factsB : Array Fact) (rulesB : Array ScopedRule) (checksB : Array ScopedCheck)
       (st : SymbolTable) (extKeys : Array (Option PublicKey))
       (limits : RunLimits) (ffi : Expr.FfiTable),
      StepCapOk limits.maxSteps wT.steps →
      (∀ sr ∈ rulesT.toList,
        (sr.origin = .authorizer ∨ sr.origin = .block 0) ∧
        IsAuthorityScoped sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys) →
      (∀ sc ∈ checksT.toList, ∀ q ∈ sc.check.queries.toList,
        IsAuthorityScoped sc.origin q.scopes sc.blockScopes st.publicKeys extKeys) →
      (∀ pol ∈ policies.toList, ∀ q ∈ pol.queries.toList,
        IsAuthorityScoped .authorizer q.scopes #[] st.publicKeys extKeys) →
      (∀ sr ∈ rulesB.toList, sr.origin = .block k) →
      (∀ policyIndex,
        Authorizes (wT.addFacts (.block k) factsB) (rulesT ++ rulesB) (checksT ++ checksB)
          policies st extKeys limits ffi policyIndex →
        Authorizes wT rulesT checksT policies st extKeys limits ffi policyIndex) ∧
      (trustedSlice authorityTrustedOrigins (wT.addFacts (.block k) factsB).facts =
        trustedSlice authorityTrustedOrigins wT.facts) ∧
      (∀ w' tf,
        (wT.addFacts (.block k) factsB).runRules rulesB st extKeys limits ffi = .ok w' →
        tf ∈ w'.facts.toList →
        tf ∉ (wT.addFacts (.block k) factsB).facts.toList →
        authorityTrustedOrigins.trusts tf.origins = false)) :=
  ⟨fun rootPk bytes auth0 allowSealed idx hallow =>
    parseToken_authorize_requires_valid_chain S rootPk bytes auth0 allowSealed decodeLimits idx hallow,
   fun d₁ pk₁ ps₁ es₁ d₂ ps₂ => Crypto.blockPayloadV1_ne_externalPayloadV1 d₁ d₂ pk₁ ps₁ es₁ ps₂,
   fun d₁ pk₁ s₁ d₂ pk₂ ps₂ es₂ h => sealPayload_ne_blockPayloadV1 d₁ d₂ pk₁ pk₂ s₁ ps₂ es₂ h,
   biscuit_raw_bytes_unforgeable S alg L blockDatas decodeLimits adv,
   fun wT rulesT checksT policies k hk factsB rulesB checksB st extKeys limits ffi
       hcap hrulesT hchecksT hpolicies hrulesB =>
    biscuit_end_to_end_attenuation_monotonicity wT rulesT checksT policies k hk
      factsB rulesB checksB st extKeys limits ffi hcap hrulesT hchecksT hpolicies hrulesB⟩

end BiscuitProofs
