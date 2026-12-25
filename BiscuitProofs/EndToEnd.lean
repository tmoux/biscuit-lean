import Biscuit.Authorizer
import BiscuitProofs.Crypto.PayloadInjectivity
import BiscuitProofs.Crypto.ChainSecurity
import BiscuitProofs.Format.CodecSoundness
import BiscuitProofs.Datalog.Monotonicity
import BiscuitProofs.Datalog.SymbolInvariance

/-!
# End-to-End Composition Proofs (`BiscuitProofs.EndToEnd`)

Composes all formal proof layers directly over `Biscuit.parseToken → Authorizer.addToken → Authorizer.authorize`:
1. **Wire + Verification Soundness**: `raw_bytes_verify_sound`, `parseToken_verify_sound`,
   and `parseToken_authorize_requires_valid_chain`.
2. **End-to-End Raw-Byte Cryptographic Security (`VCVio`)**: `biscuit_raw_bytes_seal_immutable`,
   `biscuit_raw_bytes_third_party_bound`, `biscuit_raw_bytes_non_stripping`, and
   `biscuit_raw_bytes_unforgeable`.
3. **End-to-End Authorization Monotonicity & Non-Escalation**:
   `biscuit_end_to_end_attenuation_monotonicity`.
4. **Composed End-to-End Authorization Unforgeability**:
   `biscuit_end_to_end_authorization_unforgeable` — genuinely composes Protobuf decoding
   (`CodecSoundness`), v0/v1 payload domain separation & unconditional block-0 injectivity
   (`PayloadInjectivity`), `VCVio` EUF-CMA chain unforgeability (`ChainSecurity`),
   multi-block Datalog attenuation monotonicity (`Monotonicity`), and `SymbolTable` extension
   invariance (`SymbolInvariance`) into a single security bound over serialized wire bytes.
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
            generalize parseSignedBlocksLoop limits 0 (raw.authority :: raw.blocks.toList)
              SymbolTable.empty (Array.mkEmpty (1 + raw.blocks.size)) = loopRes
            intro hparse
            cases loopRes with
            | error _ => cases hparse
            | ok st => cases hparse; rfl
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

private lemma runWithLoggedOracle_bind_pure {ι : Type} {spec : OracleSpec ι}
    {α β : Type} (impl : QueryImpl spec ProbComp)
    (oa : OracleComp (unifSpec + spec) α) (f : α → β) :
    OracleComp.runWithLoggedOracle impl (oa >>= fun a => pure (f a)) =
      (fun p => (f p.1, p.2)) <$> OracleComp.runWithLoggedOracle impl oa := by
  simp only [OracleComp.runWithLoggedOracle, simulateQ_bind, simulateQ_pure,
    WriterT.run_bind, WriterT.run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
  congr 1; funext x; simp

/-- Generic lift of any `RawToken`-level winning predicate through `decodeRawToken` /
    `decodeRawTokenOrDummy`. -/
private lemma rawBytes_lift_advantage_le {α : Type}
    (joint : ProbComp (α × ByteArray)) (limits : DecodeLimits)
    (tokWin : α → RawToken → Bool)
    (rawExp tokExp : ProbComp Bool)
    (hRaw : rawExp = (joint >>= fun p => pure (match decodeRawToken p.2 limits with
      | .ok tok => tokWin p.1 tok | .error _ => false)))
    (hTok : tokExp = (joint >>= fun p => pure (tokWin p.1 (decodeRawTokenOrDummy p.2 limits)))) :
    ProbCompRuntime.probComp.evalDist rawExp {true} ≤
      ProbCompRuntime.probComp.evalDist tokExp {true} := by
  rw [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, hRaw, hTok]
  refine evalDist_bind_pure_bool_le joint _ _ fun ⟨_, bytes⟩ _ hf => ?_
  dsimp only [decodeRawTokenOrDummy]
  cases hdec : decodeRawToken bytes limits with
  | error _ => simp [hdec] at hf
  | ok tok => simpa [hdec] using hf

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
  let joint : ProbComp (ByteArray × ByteArray) := do
    let (pk, sk) ← (S.algOf alg).keygen
    let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
    let finalSig ← (S.algOf alg).sign pk sk sealMsg
    let bytes' ← adv.main (encodeRawToken (makeSealedPrefix alg prefixTok pk finalSig))
    pure (pk, bytes')
  refine (rawBytes_lift_advantage_le joint limits (sealImmutabilityWin S alg rootPk prefixTok)
    _ _ (by simp [rawBytesSealExperiment, rawBytesSealWin, joint])
    (by simp [sealImmutabilityExperiment, liftRawSealAdv, joint])).trans
    (seal_immutability S alg rootPk prefixTok hproto (liftRawSealAdv limits adv))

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
  let joint : ProbComp ((ByteArray × PublicKey × Nat × QueryLog ThirdPartyOracleSpec) × ByteArray) := do
    let (extPk, extSk) ← (S.algOf extAlg).keygen
    let ((rootPk, bytes', blkIdx), log) ←
      OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) (adv.main extPk)
    pure ((extPk, rootPk, blkIdx, log), bytes')
  refine (rawBytes_lift_advantage_le joint limits
    (fun t tok => thirdPartyTransplantWin S extAlg t.1 t.2.1 tok t.2.2.1 t.2.2.2)
    _ _ (by simp [rawBytesThirdPartyExperiment, rawBytesThirdPartyWin, joint])
    (by
      unfold thirdPartyTransplantExperiment liftRawThirdPartyAdv
      simp only [runWithLoggedOracle_bind_pure, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, joint])).trans
    (third_party_non_transplantable S extAlg (liftRawThirdPartyAdv limits adv))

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
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : RawBytesAttenuationStripAdversary) :
    rawBytesAttStripAdvantage S alg rootPk prefixTok attData nextAlg attExtSig? limits adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (attenuationStripReduction S alg prefixTok attData nextAlg attExtSig?
          (liftRawAttStripAdv limits adv)) := by
  let joint : ProbComp ((ByteArray × ByteArray) × ByteArray) := do
    let (pk, sk) ← (S.algOf alg).keygen
    let (nextPk, nextSk) ← (S.algOf nextAlg).keygen
    let nextKp : KeyPair := ⟨⟨nextAlg, nextPk⟩, ⟨nextAlg, nextSk⟩⟩
    let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
      (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
    let attSig ← (S.algOf alg).sign pk sk honestMsg
    let bytes' ← adv.main (encodeRawToken
      (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig))
    pure ((pk, honestMsg), bytes')
  refine (rawBytes_lift_advantage_le joint limits
    (fun t tok' => attenuationStripWin S alg rootPk prefixTok t.1 t.2 tok')
    _ _ (by simp [rawBytesAttStripExperiment, rawBytesAttStripWin, joint])
    (by simp [attenuationStripExperiment, liftRawAttStripAdv, joint])).trans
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
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : RawBytesChainForgeAdversary) :
    rawBytesChainForgeAdvantage S alg L blockDatas limits adv ≤
      (L + 1 : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (chainReduction S alg L blockDatas (liftRawChainForgeAdv limits adv)) := by
  let joint : ProbComp (((Fin (L + 2) → ByteArray × ByteArray) ×
      (Fin (L + 1) → ByteArray × Signature)) × ByteArray) := do
    let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
    let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keys L (Nat.le_refl L)
    let bytes' ← adv.main (keys ⟨0, by omega⟩).1 (encodeRawToken honestTok)
    pure ((keys, pairs), bytes')
  refine (rawBytes_lift_advantage_le joint limits
    (fun t tok' => decide (∃ k : Fin (L + 1), chainForgeAt S alg L t.1 t.2 tok' k = true))
    _ _ (by simp [rawBytesChainForgeExperiment, rawBytesChainForgeWin, joint])
    (by simp [chainForgeExperiment, liftRawChainForgeAdv, joint])).trans
    (chain_euf_cma_unforgeable S alg L blockDatas hSignFromSk (liftRawChainForgeAdv limits adv))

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

/-! ## 4. Composed End-to-End Authorization Unforgeability -/

section ComposedEndToEnd

open scoped Classical

private theorem parseSignedBlocksLoop_append (decodeLimits : DecodeLimits) :
    ∀ (sbs : List SignedBlock) (i : Nat) (tokenSt : SymbolTable) (acc : Array Protobuf.Block)
      (outSt : SymbolTable) (outBlks : Array Protobuf.Block),
      parseSignedBlocksLoop decodeLimits i sbs tokenSt acc = .ok (outSt, outBlks) →
      ∃ suffix : Array Protobuf.Block, outBlks = acc ++ suffix
  | [], _, _, acc, _, _, h => by
      simp only [parseSignedBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨#[], by simpa using h.2.symm⟩
  | sb :: rest, i, tokenSt, acc, outSt, outBlks, h => by
      unfold parseSignedBlocksLoop at h
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases hdec : decodeBlock sb.block decodeLimits with
      | error _ => rw [hdec] at h; cases h
      | ok blk =>
          rw [hdec] at h; simp only [] at h
          cases hv : validateBlockVersion i sb.externalSignature.isSome blk with
          | error _ => rw [hv] at h; cases h
          | ok _ =>
              rw [hv] at h; simp only [] at h
              cases hfb : tokenSt.forBlock sb.externalSignature.isSome blk.symbols blk.publicKeys with
              | error _ => rw [hfb] at h; cases h
              | ok pair =>
                  rw [hfb] at h; simp only [] at h
                  cases hvs : validateBlockSymbols pair.2 blk with
                  | error _ => rw [hvs] at h; cases h
                  | ok _ =>
                      rw [hvs] at h; simp only [] at h
                      obtain ⟨suf, hsuf⟩ := parseSignedBlocksLoop_append decodeLimits rest (i + 1)
                        pair.1 (acc.push blk) outSt outBlks h
                      exact ⟨#[blk] ++ suf, by rw [hsuf]; exact Array.ext' (by simp)⟩

/-- Every `Token` returned by `Biscuit.parseToken` has its authority block decoded at index `0`. -/
theorem parseToken_authority_block {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (bytes : ByteArray)
    (tok : Token) (allowSealed : Bool) (limits : DecodeLimits)
    (hparse : Biscuit.parseToken S.toSignatureSuite rootPk bytes allowSealed limits = .ok tok) :
    ∃ (blk0 : Protobuf.Block) (restBlks : List Protobuf.Block),
      decodeBlock tok.raw.authority.block limits = .ok blk0 ∧
      tok.blocks.toList = blk0 :: restBlks := by
  unfold Biscuit.parseToken at hparse
  cases hdec : decodeRawToken bytes limits with
  | error _ => simp [hdec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hparse
  | ok raw =>
      simp only [hdec, pure, Except.pure, bind, Except.bind] at hparse
      cases hver : verifyChain S.toSignatureSuite rootPk raw allowSealed with
      | error _ => simp [hver, throw, throwThe, MonadExceptOf.throw] at hparse
      | ok _ =>
          simp only [hver] at hparse
          cases hloop : parseSignedBlocksLoop limits 0 (raw.authority :: raw.blocks.toList)
              SymbolTable.empty (Array.mkEmpty (1 + raw.blocks.size)) with
          | error _ => rw [hloop] at hparse; cases hparse
          | ok res =>
              rw [hloop] at hparse; cases hparse
              unfold parseSignedBlocksLoop at hloop
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hloop
              cases hd0 : decodeBlock raw.authority.block limits with
              | error _ => rw [hd0] at hloop; cases hloop
              | ok blk0 =>
                  rw [hd0] at hloop; simp only [] at hloop
                  cases hv : validateBlockVersion 0 raw.authority.externalSignature.isSome blk0 with
                  | error _ => rw [hv] at hloop; cases hloop
                  | ok _ =>
                      rw [hv] at hloop; simp only [] at hloop
                      cases hfb : SymbolTable.empty.forBlock raw.authority.externalSignature.isSome
                          blk0.symbols blk0.publicKeys with
                      | error _ => rw [hfb] at hloop; cases hloop
                      | ok pair =>
                          rw [hfb] at hloop; simp only [] at hloop
                          cases hvs : validateBlockSymbols pair.2 blk0 with
                          | error _ => rw [hvs] at hloop; cases hloop
                          | ok _ =>
                              rw [hvs] at hloop; simp only [] at hloop
                              obtain ⟨suf, hsuf⟩ := parseSignedBlocksLoop_append limits raw.blocks.toList
                                1 pair.1 ((Array.mkEmpty (1 + raw.blocks.size)).push blk0) res.1 res.2 hloop
                              refine ⟨blk0, suf.toList, rfl, ?_⟩
                              rw [hsuf, Array.toList_append]
                              simp [Array.mkEmpty]

private theorem parseSignedBlocksLoop_decode (decodeLimits : DecodeLimits) :
    ∀ (sbs : List SignedBlock) (i : Nat) (tokenSt : SymbolTable) (acc : Array Protobuf.Block)
      (outSt : SymbolTable) (outBlks : Array Protobuf.Block),
      parseSignedBlocksLoop decodeLimits i sbs tokenSt acc = .ok (outSt, outBlks) →
      ∃ (hsz : outBlks.size = acc.size + sbs.length),
      (∀ j (hj : j < acc.size), outBlks[j]'(by omega) = acc[j]'hj) ∧
      (∀ k (hk : k < sbs.length),
        decodeBlock (sbs[k]'hk).block decodeLimits = .ok (outBlks[acc.size + k]'(by omega)))
  | [], _, _, acc, _, _, h => by
      simp only [parseSignedBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨by simp, fun _ _ => rfl, fun k hk => by simp at hk⟩
  | sb :: rest, i, tokenSt, acc, outSt, outBlks, h => by
      unfold parseSignedBlocksLoop at h
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases hdec : decodeBlock sb.block decodeLimits with
      | error _ => rw [hdec] at h; cases h
      | ok blk =>
          rw [hdec] at h; simp only [] at h
          cases hv : validateBlockVersion i sb.externalSignature.isSome blk with
          | error _ => rw [hv] at h; cases h
          | ok _ =>
              rw [hv] at h; simp only [] at h
              cases hfb : tokenSt.forBlock sb.externalSignature.isSome blk.symbols blk.publicKeys with
              | error _ => rw [hfb] at h; cases h
              | ok pair =>
                  rw [hfb] at h; simp only [] at h
                  cases hvs : validateBlockSymbols pair.2 blk with
                  | error _ => rw [hvs] at h; cases h
                  | ok _ =>
                      rw [hvs] at h; simp only [] at h
                      obtain ⟨hsz, hacc, hrest⟩ := parseSignedBlocksLoop_decode decodeLimits rest (i + 1)
                        pair.1 (acc.push blk) outSt outBlks h
                      have hszPush : (acc.push blk).size = acc.size + 1 := Array.size_push blk
                      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
                      · intro j hj
                        have hlt : j < (acc.push blk).size := by omega
                        simpa [Array.getElem_push_lt hj] using hacc j hlt
                      · intro k hk
                        cases k with
                        | zero =>
                            have hlt : acc.size < (acc.push blk).size := by omega
                            have heq := hacc acc.size hlt
                            simp only [Array.getElem_push_eq] at heq
                            simpa [heq] using hdec
                        | succ k' =>
                            have hk' : k' < rest.length := by simpa using hk
                            have hidx : acc.size + (k' + 1) = (acc.push blk).size + k' := by omega
                            have hres := hrest k' hk'
                            simpa [hidx] using hres

/-- Every block in a `Token` returned by `Biscuit.parseToken` is decoded directly from the
    corresponding `SignedBlock` bytes of `tok.raw`. -/
theorem parseToken_blocks_decode {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (bytes : ByteArray)
    (tok : Token) (allowSealed : Bool) (limits : DecodeLimits)
    (hparse : Biscuit.parseToken S.toSignatureSuite rootPk bytes allowSealed limits = .ok tok) :
    ∃ (hsz : tok.blocks.size = 1 + tok.raw.blocks.size),
    ∀ k (hk : k ≤ tok.raw.blocks.size),
      decodeBlock (blockAt tok.raw k).block limits = .ok (tok.blocks[k]'(by omega)) := by
  unfold Biscuit.parseToken at hparse
  cases hdec : decodeRawToken bytes limits with
  | error _ => simp [hdec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hparse
  | ok raw =>
      simp only [hdec, pure, Except.pure, bind, Except.bind] at hparse
      cases hver : verifyChain S.toSignatureSuite rootPk raw allowSealed with
      | error _ => simp [hver, throw, throwThe, MonadExceptOf.throw] at hparse
      | ok _ =>
          simp only [hver] at hparse
          cases hloop : parseSignedBlocksLoop limits 0 (raw.authority :: raw.blocks.toList)
              SymbolTable.empty (Array.mkEmpty (1 + raw.blocks.size)) with
          | error _ => rw [hloop] at hparse; cases hparse
          | ok res =>
              rw [hloop] at hparse; cases hparse
              obtain ⟨hsz, _, hblks⟩ := parseSignedBlocksLoop_decode limits
                (raw.authority :: raw.blocks.toList) 0 SymbolTable.empty
                (Array.mkEmpty (1 + raw.blocks.size)) res.1 res.2 hloop
              have hemp : (Array.mkEmpty (1 + raw.blocks.size) : Array Protobuf.Block).size = 0 := by
                simp [Array.mkEmpty]
              refine ⟨by dsimp only; simp only [List.length_cons, Array.length_toList] at hsz; omega,
                fun k hk => ?_⟩
              dsimp only at hk ⊢
              have hkLen : k < (raw.authority :: raw.blocks.toList).length := by simp; omega
              have hsbEq : (raw.authority :: raw.blocks.toList)[k]'hkLen = blockAt raw k := by
                cases k with
                | zero => rfl
                | succ k' =>
                    have hk' : k' < raw.blocks.size := by omega
                    simp [blockAt, Array.getElem?_eq_getElem hk']
              simpa [hemp, hsbEq] using hblks k hkLen

/-! ### 4a. `RemapM` and `addToken` Append-Only `SymbolTable` Monotonicity -/

private def RemapExtends {α : Type} (m : RemapM α) : Prop :=
  ∀ dst a dst', m.run dst = .ok (a, dst') → SymbolTableExtendsFull dst dst'

private theorem remapM_pure_extends {α : Type} (a : α) : RemapExtends (pure a) := by
  intro dst _ dst' h
  simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]; exact SymbolTableExtendsFull.refl _

private theorem remapM_bind_extends {α β : Type} {m : RemapM α} {f : α → RemapM β}
    (hm : RemapExtends m) (hf : ∀ a, RemapExtends (f a)) : RemapExtends (m >>= f) := by
  intro dst b dst'' h
  simp only [bind, StateT.bind, StateT.run, Except.bind] at h
  cases h1 : m dst with
  | error _ => rw [h1] at h; cases h
  | ok p =>
      rw [h1] at h
      exact (hm dst p.1 p.2 h1).trans (hf p.1 p.2 b dst'' h)

private theorem remapM_map_extends {α β : Type} (g : α → β) {m : RemapM α}
    (hm : RemapExtends m) : RemapExtends (g <$> m) := by
  intro dst b dst' h
  simp only [Functor.map, StateT.map, StateT.run, bind, Except.bind, pure, Except.pure] at h
  cases h1 : m dst with
  | error _ => rw [h1] at h; cases h
  | ok p =>
      rw [h1] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hm dst p.1 p.2 h1

private theorem remapM_arrayMapM_extends {α β : Type} (f : α → RemapM β)
    (hf : ∀ a, RemapExtends (f a)) (xs : Array α) : RemapExtends (xs.mapM f) := by
  intro dst out dst' h
  rw [Array.mapM_eq_mapM_toList] at h
  suffices hl : ∀ (l : List α) (st st' : SymbolTable) (bs : List β),
      (l.mapM f).run st = .ok (bs, st') → SymbolTableExtendsFull st st' by
    simp only [Functor.map, StateT.map, StateT.run, bind, Except.bind, pure, Except.pure] at h
    cases h1 : (xs.toList.mapM f) dst with
    | error _ => rw [h1] at h; cases h
    | ok p =>
        rw [h1] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact hl xs.toList dst p.2 p.1 h1
  intro l; induction l with
  | nil => intro st st' bs h0; exact remapM_pure_extends [] st bs st' h0
  | cons x rest ih =>
      intro st st' bs h0
      rw [List.mapM_cons] at h0
      exact remapM_bind_extends (hf x) (fun _ => remapM_bind_extends
        (fun s1 bs1 s2 h2 => ih s1 s2 bs1 h2) (fun _ => remapM_pure_extends _)) st bs st' h0

private theorem remapSym_extends (src : SymbolTable) (idx : UInt64) :
    RemapExtends (remapSym src idx) := by
  intro dst a dst' h
  unfold remapSym at h
  cases hr : src.resolve idx with
  | error _ =>
      simp only [hr, bind, StateT.bind, StateT.run, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      cases h
  | ok s =>
      simp only [hr, bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
        get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
        Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact SymbolTableExtendsFull.intern dst s

private theorem remapVar_extends (src : SymbolTable) (id : UInt32) :
    RemapExtends (remapVar src id) := by
  intro dst a dst' h
  unfold remapVar at h
  cases hr : src.resolve? id.toUInt64 with
  | none =>
      simp only [hr] at h
      split at h
      · simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact SymbolTableExtendsFull.refl _
      · simp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at h
        cases h
  | some s =>
      simp only [hr, bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
        get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
        Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact SymbolTableExtendsFull.intern dst s

private theorem remapPublicKeyIdx_extends (src : SymbolTable) (pkIdx : Int64) :
    RemapExtends (remapPublicKeyIdx src pkIdx) := by
  intro dst a dst' h
  unfold remapPublicKeyIdx at h
  by_cases hneg : pkIdx.toInt < 0
  · simp only [hneg, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      bind, StateT.bind, StateT.run, Except.bind] at h
    cases h
  · simp only [hneg, ↓reduceIte, pure, bind, StateT.run] at h
    cases hr : src.resolvePublicKey pkIdx.toInt.toNat with
    | error _ =>
        simp only [hr, throw, throwThe, MonadExceptOf.throw, StateT.bind] at h
        cases h
    | ok pk =>
        simp only [hr, pure, bind, StateT.pure, Except.pure, StateT.bind, Except.bind,
          get, set, getThe, MonadStateOf.get, MonadStateOf.set,
          StateT.get, StateT.set, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact SymbolTableExtendsFull.internPublicKey dst pk

private theorem remapScope_extends (src : SymbolTable) (s : Scope) :
    RemapExtends (remapScope src s) := by
  cases s with
  | authority => exact remapM_pure_extends _
  | previous => exact remapM_pure_extends _
  | publicKey idx => exact remapM_map_extends _ (remapPublicKeyIdx_extends src idx)

private theorem remapMapKey_extends (src : SymbolTable) (k : MapKey) :
    RemapExtends (remapMapKey src k) := by
  cases k with
  | integer _ => exact remapM_pure_extends _
  | string sym => exact remapM_map_extends _ (remapSym_extends src sym)

mutual
  private theorem remapTerm_extends (src : SymbolTable) :
      ∀ (t : Term), RemapExtends (remapTerm src t)
    | .variable id => by unfold remapTerm; exact remapM_map_extends _ (remapVar_extends src id)
    | .integer _ => by unfold remapTerm; exact remapM_pure_extends _
    | .string sym => by unfold remapTerm; exact remapM_map_extends _ (remapSym_extends src sym)
    | .date _ => by unfold remapTerm; exact remapM_pure_extends _
    | .bytes _ => by unfold remapTerm; exact remapM_pure_extends _
    | .bool _ => by unfold remapTerm; exact remapM_pure_extends _
    | .null => by unfold remapTerm; exact remapM_pure_extends _
    | .set (.mk xs) => by unfold remapTerm; exact remapM_map_extends _ (remapTermList_extends src xs)
    | .array (.mk xs) => by unfold remapTerm; exact remapM_map_extends _ (remapTermList_extends src xs)
    | .map (.mk xs) => by unfold remapTerm; exact remapM_map_extends _ (remapMapEntries_extends src xs)
  termination_by t => sizeOf t

  private theorem remapTermList_extends (src : SymbolTable) :
      ∀ (l : List Term), RemapExtends (remapTermList src l)
    | [] => by unfold remapTermList; exact remapM_pure_extends _
    | x :: xs => by
        unfold remapTermList
        exact remapM_bind_extends (remapTerm_extends src x)
          fun _ => remapM_bind_extends (remapTermList_extends src xs) fun _ => remapM_pure_extends _
  termination_by l => sizeOf l

  private theorem remapMapEntries_extends (src : SymbolTable) :
      ∀ (l : List (MapKey × Term)), RemapExtends (remapMapEntries src l)
    | [] => by unfold remapMapEntries; exact remapM_pure_extends _
    | (k, v) :: xs => by
        unfold remapMapEntries
        exact remapM_bind_extends (remapMapKey_extends src k) fun _ =>
          remapM_bind_extends (remapTerm_extends src v) fun _ =>
            remapM_bind_extends (remapMapEntries_extends src xs) fun _ => remapM_pure_extends _
  termination_by l => sizeOf l
end

private theorem remapPredicate_extends (src : SymbolTable) (p : Predicate) :
    RemapExtends (remapPredicate src p) :=
  remapM_bind_extends (remapSym_extends src p.name) fun _ =>
    remapM_bind_extends (remapTermList_extends src p.terms.toList) fun _ => remapM_pure_extends _

private theorem remapFact_extends (src : SymbolTable) (f : Fact) :
    RemapExtends (remapFact src f) :=
  remapM_bind_extends (remapPredicate_extends src f.predicate) fun _ => remapM_pure_extends _

mutual
  private theorem remapOp_extends (src : SymbolTable) :
      ∀ (op : Op), RemapExtends (remapOp src op)
    | .value t => by unfold remapOp; exact remapM_map_extends _ (remapTerm_extends src t)
    | .unary u => by
        unfold remapOp
        exact remapM_map_extends _ (by
          cases u with
          | ffi sym => exact remapM_map_extends _ (remapSym_extends src sym)
          | _ => exact remapM_pure_extends _)
    | .binary b => by
        unfold remapOp
        exact remapM_map_extends _ (by
          cases b with
          | ffi sym => exact remapM_map_extends _ (remapSym_extends src sym)
          | _ => exact remapM_pure_extends _)
    | .closure ps (.mk os) => by
        unfold remapOp
        exact remapM_bind_extends (remapM_arrayMapM_extends (remapVar src) (remapVar_extends src) ps) fun _ =>
          remapM_bind_extends (remapOpList_extends src os) fun _ => remapM_pure_extends _
  termination_by op => sizeOf op

  private theorem remapOpList_extends (src : SymbolTable) :
      ∀ (l : List Op), RemapExtends (remapOpList src l)
    | [] => by unfold remapOpList; exact remapM_pure_extends _
    | op :: rest => by
        unfold remapOpList
        exact remapM_bind_extends (remapOp_extends src op) fun _ =>
          remapM_bind_extends (remapOpList_extends src rest) fun _ => remapM_pure_extends _
  termination_by l => sizeOf l
end

private theorem remapRule_extends (src : SymbolTable) (r : Rule) :
    RemapExtends (remapRule src r) :=
  remapM_bind_extends (remapPredicate_extends src r.head) fun _ =>
    remapM_bind_extends (remapM_arrayMapM_extends (remapPredicate src) (remapPredicate_extends src) r.body) fun _ =>
      remapM_bind_extends (remapM_arrayMapM_extends (remapExpression src)
        (fun e => remapM_bind_extends (remapOpList_extends src e.ops.toList) fun _ => remapM_pure_extends _) r.expressions) fun _ =>
        remapM_bind_extends (remapM_arrayMapM_extends (remapScope src) (remapScope_extends src) r.scopes) fun _ =>
          remapM_pure_extends _

private theorem remapBlock_extends (src : SymbolTable) (blk : Protobuf.Block)
    (extKey : Option PublicKey) : RemapExtends (remapBlock src blk extKey) :=
  remapM_bind_extends (remapM_arrayMapM_extends (remapFact src) (remapFact_extends src) blk.facts) fun _ =>
    remapM_bind_extends (remapM_arrayMapM_extends (remapRule src) (remapRule_extends src) blk.rules) fun _ =>
      remapM_bind_extends (remapM_arrayMapM_extends (remapCheck src)
        (fun c => remapM_bind_extends (remapM_arrayMapM_extends (remapRule src) (remapRule_extends src) c.queries) fun _ => remapM_pure_extends _)
        blk.checks) fun _ =>
        remapM_bind_extends (remapM_arrayMapM_extends (remapScope src) (remapScope_extends src) blk.scope) fun _ =>
          remapM_pure_extends _

private theorem remapBlock_externalKey (src : SymbolTable) (blk : Protobuf.Block)
    (extKey : Option PublicKey) (dst dst' : SymbolTable) (lb : LoadedBlock)
    (h : (remapBlock src blk extKey).run dst = .ok (lb, dst')) :
    lb.externalKey = extKey := by
  unfold remapBlock at h
  simp only [Bind.bind, StateT.bind, StateT.run, Except.bind, Pure.pure, StateT.pure,
    Except.pure] at h
  cases h1 : (blk.facts.mapM (remapFact src)) dst with
  | error _ => rw [h1] at h; cases h
  | ok r1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : (blk.rules.mapM (remapRule src)) r1.2 with
      | error _ => rw [h2] at h; cases h
      | ok r2 =>
          rw [h2] at h; dsimp only at h
          cases h3 : (blk.checks.mapM (remapCheck src)) r2.2 with
          | error _ => rw [h3] at h; cases h
          | ok r3 =>
              rw [h3] at h; dsimp only at h
              cases h4 : (blk.scope.mapM (remapScope src)) r3.2 with
              | error _ => rw [h4] at h; cases h
              | ok r4 =>
                  rw [h4] at h
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rw [← h.1]

private theorem addTokenBlockStep_extends (i : Nat) (blk : Protobuf.Block)
    (extKey : Option PublicKey) (tokenSt dstSt tokenSt' dstSt' : SymbolTable) (lb : LoadedBlock)
    (h : Authorizer.addTokenBlockStep i blk extKey tokenSt dstSt = .ok (tokenSt', dstSt', lb)) :
    SymbolTableExtendsFull dstSt dstSt' ∧ lb.externalKey = extKey := by
  unfold Authorizer.addTokenBlockStep at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hfb : tokenSt.forBlock extKey.isSome blk.symbols blk.publicKeys with
  | error _ => rw [hfb] at h; cases h
  | ok pair =>
      rw [hfb] at h; simp only [] at h
      cases hv : validateBlockAst i blk with
      | error _ => rw [hv] at h; cases h
      | ok _ =>
          rw [hv] at h; simp only [] at h
          cases hrm : (remapBlock pair.2 blk extKey).run dstSt with
          | error _ => rw [hrm] at h; cases h
          | ok res =>
              rw [hrm] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rw [← h.2.1, ← h.2.2]
              exact ⟨remapBlock_extends pair.2 blk extKey dstSt res.1 res.2 hrm,
                remapBlock_externalKey pair.2 blk extKey dstSt res.2 res.1 hrm⟩

private theorem addTokenBlocksLoop_extends :
    ∀ (blks : List Protobuf.Block) (sbs : List SignedBlock) (i : Nat)
      (tokenSt dstSt : SymbolTable) (acc : Array LoadedBlock)
      (dstSt' : SymbolTable) (out : Array LoadedBlock),
      Authorizer.addTokenBlocksLoop i blks sbs tokenSt dstSt acc = .ok (dstSt', out) →
      SymbolTableExtendsFull dstSt dstSt' ∧ ∃ suffix : Array LoadedBlock, out = acc ++ suffix
  | [], _, _, _, dstSt, acc, dstSt', out, h => by
      simp only [Authorizer.addTokenBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨SymbolTableExtendsFull.refl _, #[], by simp⟩
  | blk :: restBlks, sbs, i, tokenSt, dstSt, acc, dstSt', out, h => by
      have hstep : ∀ (extKey : Option PublicKey) (restSbs : List SignedBlock),
          (do
            let (nextTokenSt, dstSt1, remapped) ← Authorizer.addTokenBlockStep i blk extKey tokenSt dstSt
            Authorizer.addTokenBlocksLoop (i + 1) restBlks restSbs nextTokenSt dstSt1 (acc.push remapped)) = .ok (dstSt', out) →
          SymbolTableExtendsFull dstSt dstSt' ∧ ∃ suffix : Array LoadedBlock, out = acc ++ suffix := by
        intro extKey restSbs hs
        simp only [Bind.bind, Except.bind] at hs
        cases hst : Authorizer.addTokenBlockStep i blk extKey tokenSt dstSt with
        | error _ => rw [hst] at hs; cases hs
        | ok res =>
            rw [hst] at hs; dsimp only at hs
            have hext1 := (addTokenBlockStep_extends i blk extKey tokenSt dstSt res.1 res.2.1 res.2.2 hst).1
            obtain ⟨hext2, suf, hsuf⟩ := addTokenBlocksLoop_extends restBlks restSbs (i + 1)
              res.1 res.2.1 (acc.push res.2.2) dstSt' out hs
            exact ⟨hext1.trans hext2, #[res.2.2] ++ suf, by rw [hsuf]; exact Array.ext' (by simp)⟩
      unfold Authorizer.addTokenBlocksLoop at h
      cases sbs with
      | nil => exact hstep none [] h
      | cons sb more => exact hstep (sb.externalSignature.map (·.publicKey)) more h

private theorem addTokenBlocksLoop_size_and_extKeys :
    ∀ (blks : List Protobuf.Block) (sbs : List SignedBlock) (i : Nat)
      (tokenSt dstSt : SymbolTable) (acc : Array LoadedBlock)
      (dstSt' : SymbolTable) (out : Array LoadedBlock)
      (hlen : blks.length = sbs.length),
      Authorizer.addTokenBlocksLoop i blks sbs tokenSt dstSt acc = .ok (dstSt', out) →
      ∃ (hsz : out.size = acc.size + blks.length),
      (∀ j (hj : j < acc.size), out[j]'(by omega) = acc[j]'hj) ∧
      (∀ k (hk : k < blks.length),
        (out[acc.size + k]'(by omega)).externalKey =
          (sbs[k]'(by omega)).externalSignature.map (·.publicKey))
  | [], sbs, _, _, _, acc, _, out, hlen, h => by
      simp only [Authorizer.addTokenBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨by simp, fun _ _ => rfl, fun k hk => by simp at hk⟩
  | blk :: restBlks, [], _, _, _, _, _, _, hlen, _ => by simp at hlen
  | blk :: restBlks, sb :: restSbs, i, tokenSt, dstSt, acc, dstSt', out, hlen, h => by
      unfold Authorizer.addTokenBlocksLoop at h
      simp only [Bind.bind, Except.bind] at h
      cases hst : Authorizer.addTokenBlockStep i blk (sb.externalSignature.map (·.publicKey)) tokenSt dstSt with
      | error _ => rw [hst] at h; cases h
      | ok res =>
          rw [hst] at h; dsimp only at h
          have hek0 := (addTokenBlockStep_extends i blk (sb.externalSignature.map (·.publicKey))
            tokenSt dstSt res.1 res.2.1 res.2.2 hst).2
          have hlen' : restBlks.length = restSbs.length := by simpa using hlen
          obtain ⟨hsz, hacc, hrest⟩ := addTokenBlocksLoop_size_and_extKeys restBlks restSbs (i + 1)
            res.1 res.2.1 (acc.push res.2.2) dstSt' out hlen' h
          have hszPush : (acc.push res.2.2).size = acc.size + 1 := Array.size_push res.2.2
          refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
          · intro j hj
            have hlt : j < (acc.push res.2.2).size := by omega
            simpa [Array.getElem_push_lt hj] using hacc j hlt
          · intro k hk
            cases k with
            | zero =>
                have hlt : acc.size < (acc.push res.2.2).size := by omega
                have heq := hacc acc.size hlt
                simp only [Array.getElem_push_eq] at heq
                simpa [heq] using hek0
            | succ k' =>
                have hk' : k' < restBlks.length := by simpa using hk
                have hidx : acc.size + (k' + 1) = (acc.push res.2.2).size + k' := by omega
                have hres := hrest k' hk'
                simpa [hidx] using hres

private theorem addTokenBlocksLoop_size_nil :
    ∀ (blks : List Protobuf.Block) (i : Nat)
      (tokenSt dstSt : SymbolTable) (acc : Array LoadedBlock)
      (dstSt' : SymbolTable) (out : Array LoadedBlock),
      Authorizer.addTokenBlocksLoop i blks [] tokenSt dstSt acc = .ok (dstSt', out) →
      out.size = acc.size + blks.length
  | [], _, _, _, acc, _, out, h => by
      simp only [Authorizer.addTokenBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
  | blk :: restBlks, i, tokenSt, dstSt, acc, dstSt', out, h => by
      unfold Authorizer.addTokenBlocksLoop at h
      simp only [Bind.bind, Except.bind] at h
      cases hst : Authorizer.addTokenBlockStep i blk none tokenSt dstSt with
      | error _ => rw [hst] at h; cases h
      | ok res =>
          rw [hst] at h; dsimp only at h
          have hsz := addTokenBlocksLoop_size_nil restBlks (i + 1) res.1 res.2.1
            (acc.push res.2.2) dstSt' out h
          simp only [Array.size_push, List.length_cons] at hsz ⊢; omega

private theorem addTokenBlocksLoop_noExt_prefix_split :
    ∀ (prefixBlks restBlks : List Protobuf.Block) (prefSbs restSbs : List SignedBlock)
      (i : Nat) (tokenSt dstSt : SymbolTable) (acc : Array LoadedBlock)
      (dstStH dstSt' : SymbolTable) (outH out' : Array LoadedBlock),
      prefSbs.length = prefixBlks.length →
      (∀ sb ∈ prefSbs, sb.externalSignature = none) →
      Authorizer.addTokenBlocksLoop i prefixBlks [] tokenSt dstSt acc = .ok (dstStH, outH) →
      Authorizer.addTokenBlocksLoop i (prefixBlks ++ restBlks) (prefSbs ++ restSbs) tokenSt dstSt acc = .ok (dstSt', out') →
      SymbolTableExtendsFull dstStH dstSt' ∧
      (∃ suffix : Array LoadedBlock, out' = outH ++ suffix)
  | [], restBlks, prefSbs, restSbs, i, tokenSt, dstSt, acc, dstStH, dstSt', outH, out', hlen, _, hH, h' => by
      have hpNil : prefSbs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hpNil
      simp only [Authorizer.addTokenBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hH
      rcases hH with ⟨rfl, rfl⟩
      exact addTokenBlocksLoop_extends restBlks restSbs i tokenSt dstSt acc dstSt' out' (by simpa using h')
  | blk :: pbRest, restBlks, [], _, _, _, _, _, _, _, _, _, hlen, _, _, _ => by simp at hlen
  | blk :: pbRest, restBlks, sb :: sbRest, restSbs, i, tokenSt, dstSt, acc, dstStH, dstSt', outH, out', hlen, hnoExt, hH, h' => by
      have hsbNone : sb.externalSignature = none := hnoExt sb (List.mem_cons_self ..)
      unfold Authorizer.addTokenBlocksLoop at hH h'
      simp only [List.cons_append, hsbNone, Option.map_none, Bind.bind, Except.bind] at hH h'
      cases hst : Authorizer.addTokenBlockStep i blk none tokenSt dstSt with
      | error _ => rw [hst] at hH; cases hH
      | ok res =>
          rw [hst] at hH h'; dsimp only at hH h'
          exact addTokenBlocksLoop_noExt_prefix_split pbRest restBlks sbRest restSbs (i + 1)
            res.1 res.2.1 (acc.push res.2.2) dstStH dstSt' outH out'
            (by simpa using hlen) (fun x hx => hnoExt x (List.mem_cons_of_mem _ hx)) hH h'

/-- Loading an honest single-block authority `authBlk` into `auth0`. -/
def loadAuthorityBlock (auth0 : Authorizer) (authBlk : Protobuf.Block) :
    Except AuthError Authorizer := do
  let (_, dstSt', loaded0) ←
    Authorizer.addTokenBlockStep 0 authBlk none SymbolTable.empty auth0.symbols
  pure { auth0 with symbols := dstSt', tokenBlocks := #[loaded0], world := {}, worldConverged := false }

/-- Loading an honest `(L + 1)`-block first-party prefix `prefixBlks` into `auth0`. -/
def loadPrefixBlocks (auth0 : Authorizer) (prefixBlks : List Protobuf.Block) :
    Except AuthError Authorizer := do
  let (dstSt, loaded) ←
    Authorizer.addTokenBlocksLoop 0 prefixBlks [] SymbolTable.empty auth0.symbols
      (Array.mkEmpty prefixBlks.length)
  pure { auth0 with symbols := dstSt, tokenBlocks := loaded, world := {}, worldConverged := false }

/-- Loading a single-block prefix via `loadPrefixBlocks` equals `loadAuthorityBlock`. -/
theorem loadPrefixBlocks_singleton_eq (auth0 : Authorizer) (authBlk : Protobuf.Block) :
    loadPrefixBlocks auth0 [authBlk] = loadAuthorityBlock auth0 authBlk := by
  unfold loadPrefixBlocks loadAuthorityBlock
  simp only [Authorizer.addTokenBlocksLoop, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases Authorizer.addTokenBlockStep 0 authBlk none SymbolTable.empty auth0.symbols with
  | error _ => rfl
  | ok res => dsimp only; simp [Array.mkEmpty]

/-- Any single-block token with `tok.blocks = #[authBlk]` and no authority external signature
    loads identically to `loadAuthorityBlock auth0 authBlk`. -/
theorem addToken_singleton_eq (auth0 : Authorizer) (tok : Token) (authBlk : Protobuf.Block)
    (hblks : tok.blocks = #[authBlk]) (hnoExt : tok.raw.authority.externalSignature = none) :
    auth0.addToken tok = loadAuthorityBlock auth0 authBlk := by
  unfold Authorizer.addToken loadAuthorityBlock
  rw [hblks]
  simp only [Authorizer.addTokenBlocksLoop, hnoExt,
    Option.map_none, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases Authorizer.addTokenBlockStep 0 authBlk none SymbolTable.empty auth0.symbols with
  | error _ => rfl
  | ok res =>
      dsimp only
      simp [Array.mkEmpty]

private theorem addToken_prefix_split (L : Nat) (auth0 authHonest auth' : Authorizer) (tok' : Token)
    (prefixBlks restBlks : List Protobuf.Block)
    (hLen : prefixBlks.length = L + 1)
    (hblks : tok'.blocks.toList = prefixBlks ++ restBlks)
    (hsize : tok'.blocks.size = 1 + tok'.raw.blocks.size)
    (hnoExt : ∀ k ≤ L, (blockAt tok'.raw k).externalSignature = none)
    (hloadHonest : loadPrefixBlocks auth0 prefixBlks = .ok authHonest)
    (hadd : auth0.addToken tok' = .ok auth') :
    SymbolTableExtendsFull authHonest.symbols auth'.symbols ∧
    (∃ attBlocks : Array LoadedBlock, auth'.tokenBlocks = authHonest.tokenBlocks ++ attBlocks) ∧
    authHonest.tokenBlocks.size = L + 1 ∧
    ExtKeysExtendsPrefix L authHonest.blockExternalKeys auth'.blockExternalKeys ∧
    (∀ i (hi : i < auth'.blockExternalKeys.size),
      auth'.blockExternalKeys[i]'hi = (blockAt tok'.raw i).externalSignature.map (·.publicKey)) ∧
    auth'.scopes = authHonest.scopes ∧ auth'.facts = authHonest.facts ∧
    auth'.rules = authHonest.rules ∧ auth'.checks = authHonest.checks ∧
    auth'.policies = authHonest.policies ∧ auth'.world = authHonest.world ∧
    auth'.worldConverged = false ∧ authHonest.worldConverged = false ∧
    auth'.limits = authHonest.limits ∧ auth'.ffi = authHonest.ffi ∧
    authHonest.limits = auth0.limits ∧ authHonest.world = {} ∧ authHonest.ffi = auth0.ffi := by
  unfold loadPrefixBlocks at hloadHonest
  unfold Authorizer.addToken at hadd
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hloadHonest hadd
  cases hloopH : Authorizer.addTokenBlocksLoop 0 prefixBlks [] SymbolTable.empty auth0.symbols
      (Array.mkEmpty prefixBlks.length) with
  | error _ => rw [hloopH] at hloadHonest; cases hloadHonest
  | ok resH =>
      rw [hloopH] at hloadHonest; simp only [Except.ok.injEq] at hloadHonest
      subst hloadHonest
      cases hloop' : Authorizer.addTokenBlocksLoop 0 tok'.blocks.toList
          (tok'.raw.authority :: tok'.raw.blocks.toList) SymbolTable.empty auth0.symbols
          (Array.mkEmpty tok'.blocks.size) with
      | error _ => rw [hloop'] at hadd; cases hadd
      | ok res' =>
          rw [hloop'] at hadd; simp only [Except.ok.injEq] at hadd
          subst hadd
          let sbs := tok'.raw.authority :: tok'.raw.blocks.toList
          have hsbsLen : sbs.length = 1 + tok'.raw.blocks.size := by simp [sbs]; omega
          have hblksLen : tok'.blocks.toList.length = sbs.length := by
            rw [hsbsLen]; exact hsize
          have hprefLe : L + 1 ≤ sbs.length := by
            have : prefixBlks.length ≤ tok'.blocks.toList.length := by
              rw [hblks, List.length_append]; omega
            omega
          let prefSbs := sbs.take (L + 1)
          let restSbs := sbs.drop (L + 1)
          have hsbsSplit : sbs = prefSbs ++ restSbs := (List.take_append_drop (L + 1) sbs).symm
          have hprefSbsLen : prefSbs.length = prefixBlks.length := by
            rw [List.length_take, Nat.min_eq_left hprefLe, hLen]
          have hsbAt : ∀ k (hk : k < sbs.length), sbs[k]'hk = blockAt tok'.raw k := by
            intro k hk
            cases k with
            | zero => rfl
            | succ k' =>
                have hk' : k' < tok'.raw.blocks.size := by simp [sbs] at hk; omega
                simp [sbs, blockAt, Array.getElem?_eq_getElem hk']
          have hprefNoExt : ∀ sb ∈ prefSbs, sb.externalSignature = none := by
            intro sb hsb
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsb
            have hkLt : k < L + 1 := by
              rw [List.length_take, Nat.min_eq_left hprefLe] at hk; exact hk
            have hkSbs : k < sbs.length := by omega
            have hget : prefSbs[k]'hk = sbs[k]'hkSbs := List.getElem_take
            rw [hget, hsbAt k hkSbs]
            exact hnoExt k (by omega)
          have hempEq : (Array.mkEmpty prefixBlks.length : Array LoadedBlock) =
              Array.mkEmpty tok'.blocks.size := by simp [Array.mkEmpty]
          rw [hempEq] at hloopH
          have hloop'' : Authorizer.addTokenBlocksLoop 0 (prefixBlks ++ restBlks) (prefSbs ++ restSbs)
              SymbolTable.empty auth0.symbols (Array.mkEmpty tok'.blocks.size) = .ok res' := by
            rwa [← hblks, ← hsbsSplit]
          obtain ⟨hext, attBlocks, htbEq⟩ := addTokenBlocksLoop_noExt_prefix_split prefixBlks restBlks
            prefSbs restSbs 0 SymbolTable.empty auth0.symbols (Array.mkEmpty tok'.blocks.size)
            resH.1 res'.1 resH.2 res'.2 hprefSbsLen hprefNoExt hloopH hloop''
          have hszH : resH.2.size = L + 1 := by
            have := addTokenBlocksLoop_size_nil prefixBlks 0 SymbolTable.empty auth0.symbols
              (Array.mkEmpty tok'.blocks.size) resH.1 resH.2 hloopH
            simp only [Array.mkEmpty, hLen] at this
            simpa using this
          obtain ⟨hsz', _, hek'⟩ := addTokenBlocksLoop_size_and_extKeys tok'.blocks.toList sbs 0
            SymbolTable.empty auth0.symbols (Array.mkEmpty tok'.blocks.size) res'.1 res'.2 hblksLen hloop'
          have hempSz : (Array.mkEmpty tok'.blocks.size : Array LoadedBlock).size = 0 := by
            simp [Array.mkEmpty]
          have hextKeys : ExtKeysExtendsPrefix L
              (Authorizer.blockExternalKeys { auth0 with symbols := resH.1, tokenBlocks := resH.2, world := {}, worldConverged := false })
              (Authorizer.blockExternalKeys { auth0 with symbols := res'.1, tokenBlocks := res'.2, world := {}, worldConverged := false }) := by
            unfold Authorizer.blockExternalKeys
            refine ⟨by simp [hszH], by simp [htbEq, hszH], fun i h1 h2 => ?_⟩
            simp only [Array.getElem_map, htbEq, Array.size_map] at h1 ⊢
            rw [Array.getElem_append_left h1]
          have hekAll : ∀ i (hi : i < (Authorizer.blockExternalKeys
              { auth0 with symbols := res'.1, tokenBlocks := res'.2, world := {}, worldConverged := false }).size),
              (Authorizer.blockExternalKeys
                { auth0 with symbols := res'.1, tokenBlocks := res'.2, world := {}, worldConverged := false })[i]'hi =
                (blockAt tok'.raw i).externalSignature.map (·.publicKey) := by
            intro i hi
            unfold Authorizer.blockExternalKeys at hi ⊢
            simp only [Array.size_map] at hi
            have hiLen : i < tok'.blocks.toList.length := by rw [hempSz] at hsz'; omega
            have hiSbs : i < sbs.length := by omega
            simp only [Array.getElem_map]
            simpa [hempSz, hsbAt i hiSbs] using hek' i hiLen
          exact ⟨hext, ⟨attBlocks, htbEq⟩, hszH, hextKeys, hekAll,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem addToken_authority_split (auth0 authHonest auth' : Authorizer) (tok' : Token)
    (authBlk : Protobuf.Block) (restBlks : List Protobuf.Block)
    (hblks : tok'.blocks.toList = authBlk :: restBlks)
    (hnoExt : tok'.raw.authority.externalSignature = none)
    (hloadHonest : loadAuthorityBlock auth0 authBlk = .ok authHonest)
    (hadd : auth0.addToken tok' = .ok auth') :
    SymbolTableExtends authHonest.symbols auth'.symbols ∧
    (∃ attBlocks : Array LoadedBlock, auth'.tokenBlocks = authHonest.tokenBlocks ++ attBlocks) ∧
    auth'.scopes = authHonest.scopes ∧ auth'.facts = authHonest.facts ∧
    auth'.rules = authHonest.rules ∧ auth'.checks = authHonest.checks ∧
    auth'.policies = authHonest.policies ∧ auth'.world = authHonest.world ∧
    auth'.worldConverged = false ∧ authHonest.worldConverged = false ∧
    auth'.limits = authHonest.limits ∧ auth'.ffi = authHonest.ffi := by
  unfold loadAuthorityBlock at hloadHonest
  unfold Authorizer.addToken at hadd
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hloadHonest hadd
  cases hstep0 : Authorizer.addTokenBlockStep 0 authBlk none SymbolTable.empty auth0.symbols with
  | error _ => rw [hstep0] at hloadHonest; cases hloadHonest
  | ok res0 =>
      rw [hstep0] at hloadHonest; simp only [Except.ok.injEq] at hloadHonest
      subst hloadHonest
      rw [hblks] at hadd
      unfold Authorizer.addTokenBlocksLoop at hadd
      simp only [hnoExt, Option.map_none, Bind.bind, Except.bind, hstep0] at hadd
      cases hloop : Authorizer.addTokenBlocksLoop 1 restBlks tok'.raw.blocks.toList res0.1 res0.2.1
          ((Array.mkEmpty tok'.blocks.size).push res0.2.2) with
      | error _ => rw [hloop] at hadd; cases hadd
      | ok res =>
          rw [hloop] at hadd; simp only [Except.ok.injEq] at hadd
          subst hadd
          obtain ⟨hext, suf, hsuf⟩ := addTokenBlocksLoop_extends restBlks tok'.raw.blocks.toList 1
            res0.1 res0.2.1 ((Array.mkEmpty tok'.blocks.size).push res0.2.2) res.1 res.2 hloop
          refine ⟨hext.1, ⟨suf, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rw [hsuf]; simp [Array.mkEmpty]

/-! ### 4b. `Authorizer` Multi-Block Split & `authorize` Characterization -/

private theorem initWorld_foldl_attenuation :
    ∀ (attBlocks : List LoadedBlock) (w : World) (k : Nat), k ≥ 1 →
      let res := attBlocks.foldl (init := (w, k)) fun (acc, i) blk => (acc.addFacts (.block i) blk.facts, i + 1)
      trustedSlice authorityTrustedOrigins w.facts = trustedSlice authorityTrustedOrigins res.1.facts ∧
      w.facts.size ≤ res.1.facts.size ∧
      res.1.steps = w.steps ∧ res.1.iterations = w.iterations
  | [], w, _, _ => ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | blk :: rest, w, k, hk => by
      dsimp only [List.foldl_cons]
      have h1 := trustedSlice_addFacts_attenuation w k hk blk.facts
      have h2 := initWorld_foldl_attenuation rest (w.addFacts (.block k) blk.facts) (k + 1) (by omega)
      exact ⟨h1.1.symm.trans h2.1, Nat.le_trans h1.2.1 h2.2.1,
        h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem allScopedRules_foldl_attenuation :
    ∀ (attBlocks : List LoadedBlock) (acc : Array ScopedRule) (k : Nat), k ≥ 1 →
      ∃ extra : Array ScopedRule,
        (attBlocks.foldl (init := (acc, k)) fun (out, i) blk =>
          let blkRules := blk.rules.map fun r => { origin := .block i, rule := r, blockScopes := blk.scopes }
          (out ++ blkRules, i + 1)).1 = acc ++ extra ∧
        ∀ sr ∈ extra.toList, ∃ m ≥ 1, sr.origin = .block m
  | [], acc, _, _ => ⟨#[], by simp, by simp⟩
  | blk :: rest, acc, k, hk => by
      dsimp only [List.foldl_cons]
      let blkRules : Array ScopedRule :=
        blk.rules.map fun r => { origin := .block k, rule := r, blockScopes := blk.scopes }
      obtain ⟨extra, heq, hmem⟩ := allScopedRules_foldl_attenuation rest (acc ++ blkRules) (k + 1) (by omega)
      refine ⟨blkRules ++ extra, by rw [heq]; exact Array.ext' (by simp), fun sr hsr => ?_⟩
      rw [Array.toList_append, List.mem_append] at hsr
      rcases hsr with h1 | h2
      · simp only [blkRules, Array.toList_map, List.mem_map] at h1
        rcases h1 with ⟨r, _, rfl⟩; exact ⟨k, hk, rfl⟩
      · exact hmem sr h2

private theorem allScopedChecks_foldl_append :
    ∀ (attBlocks : List LoadedBlock) (acc : Array ScopedCheck) (k : Nat),
      ∃ extra : Array ScopedCheck,
        (attBlocks.foldl (init := (acc, k)) fun (out, i) blk =>
          let blkChecks := blk.checks.mapIdx fun j c =>
            { origin := .block i, checkIndex := j, check := c, blockScopes := blk.scopes }
          (out ++ blkChecks, i + 1)).1 = acc ++ extra
  | [], acc, _ => ⟨#[], by simp⟩
  | blk :: rest, acc, k => by
      dsimp only [List.foldl_cons]
      let blkChecks : Array ScopedCheck := blk.checks.mapIdx fun j c =>
        { origin := .block k, checkIndex := j, check := c, blockScopes := blk.scopes }
      obtain ⟨extra, heq⟩ := allScopedChecks_foldl_append rest (acc ++ blkChecks) (k + 1)
      exact ⟨blkChecks ++ extra, by rw [heq]; exact Array.ext' (by simp)⟩

/-- Exact characterization of `Authorizer.authorize = .allow idx` via `AuthorizesScoped`
    for an un-converged `Authorizer` (e.g., freshly returned by `addToken`). -/
theorem authorize_allow_iff (auth : Authorizer) (idx : Nat) (hnc : auth.worldConverged = false) :
    auth.authorize = .allow idx ↔
      AuthorizesScoped auth.initWorld auth.allScopedRules auth.allScopedChecks
        auth.policies auth.symbols auth.scopes auth.blockExternalKeys auth.limits auth.ffi idx := by
  constructor
  · intro h
    unfold Authorizer.authorize Authorizer.evaluate at h
    simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h
    cases hrun : auth.initWorld.runRules auth.allScopedRules auth.symbols auth.blockExternalKeys
        auth.limits auth.ffi with
    | error _ => rw [hrun] at h; cases h
    | ok w1 =>
        rw [hrun] at h; dsimp only at h
        cases hchk : w1.evalChecks auth.allScopedChecks auth.symbols auth.blockExternalKeys
            auth.limits auth.ffi with
        | error _ => rw [hchk] at h; cases h
        | ok res =>
            rcases res with ⟨w2, failedIds⟩
            rw [hchk] at h; dsimp only at h
            cases hpol : w2.evalPolicies auth.policies auth.symbols auth.scopes auth.blockExternalKeys
                auth.limits auth.ffi with
            | error _ => rw [hpol] at h; cases h
            | ok pres =>
                rcases pres with ⟨w3, outcome⟩
                rw [hpol] at h; dsimp only at h
                cases outcome with
                | deny _ => cases h
                | noMatch => cases h
                | allow idx' =>
                    dsimp only at h
                    split at h
                    · rename_i hemp
                      have hfl : failedIds = #[] := by
                        cases failedIds with
                        | mk l => cases l with | nil => rfl | cons _ _ => simp at hemp
                      subst hfl
                      cases h
                      exact ⟨w1, w2, w3, hrun, hchk, hpol⟩
                    · cases h
  · rintro ⟨w1, w2, w3, hrun, hchk, hpol⟩
    unfold Authorizer.authorize Authorizer.evaluate
    simp [hnc, hrun, hchk, hpol]

/-! ### 4c. Authority-Scope & Symbol-Closure Predicates on `Authorizer` -/

/-- All rules, checks, policies, and scopes in `auth` (authorizer + block 0) use only `.authority`
    (or default empty) scopes. -/
def AuthorizerAuthorityScoped (auth : Authorizer) : Prop :=
  AllAuthorityScopes auth.scopes ∧
  (∀ r ∈ auth.rules.toList, AllAuthorityScopes r.scopes) ∧
  (∀ c ∈ auth.checks.toList, ∀ q ∈ c.queries.toList, AllAuthorityScopes q.scopes) ∧
  (∀ p ∈ auth.policies.toList, ∀ q ∈ p.queries.toList, AllAuthorityScopes q.scopes) ∧
  (∀ blk ∈ auth.tokenBlocks.toList,
    AllAuthorityScopes blk.scopes ∧
    (∀ r ∈ blk.rules.toList, AllAuthorityScopes r.scopes) ∧
    (∀ c ∈ blk.checks.toList, ∀ q ∈ c.queries.toList, AllAuthorityScopes q.scopes))

/-- All facts, rules, checks, policies, and base world facts in `auth` resolve their symbols in `auth.symbols`. -/
def AuthorizerSymsResolved (auth : Authorizer) : Prop :=
  WorldSymsOk auth.symbols auth.world ∧
  (∀ f ∈ auth.facts.toList, FactSymsOk auth.symbols f) ∧
  (∀ r ∈ auth.rules.toList, RuleSymsOk auth.symbols r) ∧
  (∀ c ∈ auth.checks.toList, CheckSymsOk auth.symbols c) ∧
  (∀ p ∈ auth.policies.toList, PolicySymsOk auth.symbols p) ∧
  (∀ blk ∈ auth.tokenBlocks.toList,
    (∀ f ∈ blk.facts.toList, FactSymsOk auth.symbols f) ∧
    (∀ r ∈ blk.rules.toList, RuleSymsOk auth.symbols r) ∧
    (∀ c ∈ blk.checks.toList, CheckSymsOk auth.symbols c))

private theorem addFacts_worldSymsOk (st : SymbolTable) (w : World) (orig : Origin) (facts : Array Fact)
    (hw : WorldSymsOk st w) (hf : ∀ f ∈ facts.toList, FactSymsOk st f) :
    WorldSymsOk st (w.addFacts orig facts) := by
  unfold World.addFacts
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List Fact) (acc : World),
      WorldSymsOk st acc → (∀ f ∈ l, FactSymsOk st f) →
      WorldSymsOk st (l.foldl (init := acc) fun a f => a.addFact orig f) from
    h facts.toList w hw hf
  intro l; induction l with
  | nil => intro acc ha _; exact ha
  | cons f rest ih =>
      intro acc ha hl
      simp only [List.foldl_cons]
      refine ih (acc.addFact orig f) ?_ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      intro tf htf
      unfold World.addFact World.addTaggedFact at htf
      dsimp only at htf
      split at htf
      · exact ha tf htf
      · rw [Array.toList_push, List.mem_append] at htf
        rcases htf with h1 | h2
        · exact ha tf h1
        · simp only [List.mem_singleton] at h2; rw [h2]
          exact canonicalizeFact_symsOk st f (hl f (List.mem_cons_self ..))

/-- Deterministic composition lemma: if any token `tok'` parsed from raw wire bytes has the same
    block-0 signed payload as the honest v1 authority block `authData` (which decodes to `authBlk`,
    with a valid-length honest `nextPkHonest`), and `auth0` allows `tok'` with `idx`, then
    `authHonest` (loaded with just `authBlk`) ALREADY allows with `idx`. -/
theorem parseToken_same_authority_implies_honest_allow {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk nextPkHonest : PublicKey)
    (authData : ByteArray) (authBlk : Protobuf.Block)
    (auth0 authHonest : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (bytes' : ByteArray) (tok' : Token) (auth' : Authorizer) (idx : Nat)
    (hdecAuth : decodeBlock authData decodeLimits = .ok authBlk)
    (hnextPk : nextPkHonest.bytes.size = nextPkHonest.algorithm.publicKeySize)
    (hloadHonest : loadAuthorityBlock auth0 authBlk = .ok authHonest)
    (hcap : StepCapOk auth0.limits.maxSteps 0)
    (hscoped : AuthorizerAuthorityScoped authHonest)
    (hsyms : AuthorizerSymsResolved authHonest)
    (hffi : FfiSymsOk authHonest.symbols auth0.ffi)
    (hparse : Biscuit.parseToken S.toSignatureSuite rootPk bytes' allowSealed decodeLimits = .ok tok')
    (hmsg0 : blockPayloadAt tok'.raw 0 = .ok (blockPayloadV1 authData nextPkHonest none none))
    (hadd : auth0.addToken tok' = .ok auth')
    (hallow : auth'.authorize = .allow idx) :
    authHonest.authorize = .allow idx := by
  have ⟨_, hvalid, _⟩ := parseToken_verify_sound S rootPk bytes' tok' allowSealed decodeLimits hparse
  have hnoExt : tok'.raw.authority.externalSignature = none := hvalid.1.2
  obtain ⟨blk0, restBlks, hdec0, hblksList⟩ :=
    parseToken_authority_block S rootPk bytes' tok' allowSealed decodeLimits hparse
  -- Step 1 (CodecSoundness + PayloadInjectivity): extract `tok'.raw.authority.block = authData`
  have hdataEq : tok'.raw.authority.block = authData := by
    unfold blockPayloadAt blockAt prevSigAt at hmsg0
    dsimp only at hmsg0
    rw [hnoExt] at hmsg0; simp only [Option.map_none] at hmsg0
    unfold Payload.blockPayload at hmsg0
    cases hv : tok'.raw.authority.version.toNat with
    | zero =>
        have hv0 : tok'.raw.authority.version = 0 :=
          UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hv)
        simp only [hv0, Option.isNone_none, Option.isSome_none, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hmsg0
        exact absurd hmsg0 (blockPayloadV0_ne_blockPayloadV1 _ _ _ _ _ _
          (decodeBlock_first_byte_ne_zero _ _ _ hdec0))
    | succ k =>
        cases k with
        | zero =>
            have hv1 : tok'.raw.authority.version = 1 :=
              UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hv)
            simp only [hv1, Option.isNone_none, Option.isSome_none, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hmsg0
            exact (blockPayloadV1_auth_injective hvalid.authority_nextKey_size hnextPk hmsg0).1
        | succ m =>
            simp only [Option.isNone_none, Option.isSome_none, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte] at hmsg0
            split at hmsg0
            · rename_i h0; rw [h0] at hv; simp at hv
            · rename_i h1; rw [h1] at hv; simp at hv
            · cases hmsg0
  have hblk0Eq : blk0 = authBlk := by
    rw [hdataEq] at hdec0; rw [hdecAuth] at hdec0; exact Except.ok.inj hdec0.symm
  subst hblk0Eq
  -- Step 2 (`addToken_authority_split`): relate `auth'` to `authHonest`
  obtain ⟨hext, ⟨attBlocks, htbEq⟩, hscopesEq, hfactsEq, hrulesEq, hchecksEq, hpolsEq, hworldEq, hnc', hncH, hlimEq, hffiEq⟩ :=
    addToken_authority_split auth0 authHonest auth' tok' blk0 restBlks hblksList hnoExt hloadHonest hadd
  -- Extract the single loaded authority block of `authHonest`
  obtain ⟨loaded0, hhonestTb, hhonestLim, hhonestWorld, hhonestFfi⟩ :
      ∃ loaded0, authHonest.tokenBlocks = #[loaded0] ∧
        authHonest.limits = auth0.limits ∧ authHonest.world = {} ∧ authHonest.ffi = auth0.ffi := by
    unfold loadAuthorityBlock at hloadHonest
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hloadHonest
    cases hst : Authorizer.addTokenBlockStep 0 blk0 none SymbolTable.empty auth0.symbols with
    | error _ => rw [hst] at hloadHonest; cases hloadHonest
    | ok res =>
        rw [hst] at hloadHonest; simp only [Except.ok.injEq] at hloadHonest; subst hloadHonest
        exact ⟨res.2.2, rfl, rfl, rfl, rfl⟩
  -- Step 3: Split `initWorld`, `allScopedRules`, and `allScopedChecks` between block 0 and attenuation blocks
  have hworldSplit :
      trustedSlice authorityTrustedOrigins authHonest.initWorld.facts =
        trustedSlice authorityTrustedOrigins auth'.initWorld.facts ∧
      authHonest.initWorld.facts.size ≤ auth'.initWorld.facts.size ∧
      auth'.initWorld.steps = authHonest.initWorld.steps ∧
      auth'.initWorld.iterations = authHonest.initWorld.iterations := by
    unfold Authorizer.initWorld
    simp only [htbEq, hhonestTb, hworldEq, hfactsEq, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact initWorld_foldl_attenuation attBlocks.toList
      ((authHonest.world.addFacts .authorizer authHonest.facts).addFacts (.block 0) loaded0.facts) 1 (Nat.le_refl 1)
  obtain ⟨rulesB, hrulesSplit, hrulesBOrig⟩ :
      ∃ rulesB, auth'.allScopedRules = authHonest.allScopedRules ++ rulesB ∧
        ∀ sr ∈ rulesB.toList, ∃ k ≥ 1, sr.origin = .block k := by
    unfold Authorizer.allScopedRules
    simp only [htbEq, hhonestTb, hrulesEq, hscopesEq, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact allScopedRules_foldl_attenuation attBlocks.toList _ 1 (Nat.le_refl 1)
  obtain ⟨checksB, hchecksSplit⟩ :
      ∃ checksB, auth'.allScopedChecks = authHonest.allScopedChecks ++ checksB := by
    unfold Authorizer.allScopedChecks
    simp only [htbEq, hhonestTb, hchecksEq, hscopesEq, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact allScopedChecks_foldl_append attBlocks.toList _ 1
  -- Step 4: Scope & symbol-closure properties of `authHonest`'s components
  obtain ⟨hScAuth, hScRules, hScChecks, hScPols, hScBlks⟩ := hscoped
  obtain ⟨hSyWorld, hSyFacts, hSyRules, hSyChecks, hSyPols, hSyBlks⟩ := hsyms
  have hScBlk0 := hScBlks loaded0 (by simp [hhonestTb])
  have hSyBlk0 := hSyBlks loaded0 (by simp [hhonestTb])
  have hHonestRulesProp : ∀ sr ∈ authHonest.allScopedRules.toList,
      (sr.origin = .authorizer ∨ sr.origin = .block 0) ∧
      AllAuthorityScopes sr.rule.scopes ∧ AllAuthorityScopes sr.blockScopes ∧
      RuleSymsOk authHonest.symbols sr.rule := by
    intro sr hsr
    unfold Authorizer.allScopedRules at hsr
    simp only [hhonestTb, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil,
      Array.toList_append, List.mem_append, Array.toList_map, List.mem_map] at hsr
    rcases hsr with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact ⟨.inl rfl, hScRules r hr, hScAuth, hSyRules r hr⟩
    · exact ⟨.inr rfl, hScBlk0.2.1 r hr, hScBlk0.1, hSyBlk0.2.1 r hr⟩
  have hHonestChecksProp : ∀ sc ∈ authHonest.allScopedChecks.toList,
      (sc.origin = .authorizer ∨ sc.origin = .block 0) ∧
      AllAuthorityScopes sc.blockScopes ∧
      (∀ q ∈ sc.check.queries.toList, AllAuthorityScopes q.scopes) ∧
      CheckSymsOk authHonest.symbols sc.check := by
    intro sc hsc
    unfold Authorizer.allScopedChecks at hsc
    simp only [hhonestTb, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil,
      Array.toList_append, List.mem_append] at hsc
    rcases hsc with h1 | h2
    · rw [Array.mem_toList_iff, Array.mem_iff_getElem] at h1
      obtain ⟨j, hj, rfl⟩ := h1
      simp only [Array.size_mapIdx] at hj
      simp only [Array.getElem_mapIdx]
      have hcm : authHonest.checks[j] ∈ authHonest.checks.toList :=
        Array.mem_toList_iff.mpr (Array.getElem_mem hj)
      exact ⟨.inl trivial, hScAuth, hScChecks _ hcm, hSyChecks _ hcm⟩
    · rw [Array.mem_toList_iff, Array.mem_iff_getElem] at h2
      obtain ⟨j, hj, rfl⟩ := h2
      simp only [Array.size_mapIdx] at hj
      simp only [Array.getElem_mapIdx]
      have hcm : loaded0.checks[j] ∈ loaded0.checks.toList :=
        Array.mem_toList_iff.mpr (Array.getElem_mem hj)
      exact ⟨.inr trivial, hScBlk0.1, hScBlk0.2.2 _ hcm, hSyBlk0.2.2 _ hcm⟩
  have hHonestInitSyms : WorldSymsOk authHonest.symbols authHonest.initWorld := by
    unfold Authorizer.initWorld
    simp only [hhonestTb, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil]
    exact addFacts_worldSymsOk authHonest.symbols _ (.block 0) loaded0.facts
      (addFacts_worldSymsOk authHonest.symbols authHonest.world .authorizer authHonest.facts hSyWorld hSyFacts)
      hSyBlk0.1
  have hCapInit : StepCapOk authHonest.limits.maxSteps authHonest.initWorld.steps := by
    have hstEq : authHonest.initWorld.steps = 0 := by
      unfold Authorizer.initWorld
      simp only [hhonestTb, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil]
      rw [addFacts_preserves_steps, addFacts_preserves_steps, hhonestWorld]
    rw [hstEq, hhonestLim]; exact hcap
  -- Step 5 (`Monotonicity.attenuation_monotonicity_multi`): strip all attenuation blocks `1..m`
  have hAuth' : AuthorizesScoped auth'.initWorld auth'.allScopedRules auth'.allScopedChecks
      auth'.policies auth'.symbols auth'.scopes auth'.blockExternalKeys auth'.limits auth'.ffi idx :=
    (authorize_allow_iff auth' idx hnc').mp hallow
  rw [hrulesSplit, hchecksSplit, hpolsEq, hscopesEq, hlimEq, hffiEq] at hAuth'
  have hAuthStripped : AuthorizesScoped authHonest.initWorld authHonest.allScopedRules
      authHonest.allScopedChecks authHonest.policies auth'.symbols authHonest.scopes
      auth'.blockExternalKeys authHonest.limits authHonest.ffi idx :=
    attenuation_monotonicity_multi authHonest.initWorld auth'.initWorld
      authHonest.allScopedRules rulesB authHonest.allScopedChecks checksB
      authHonest.policies auth'.symbols authHonest.scopes auth'.blockExternalKeys
      authHonest.limits authHonest.ffi idx hCapInit
      hworldSplit.1 hworldSplit.2.1 hworldSplit.2.2.1 hworldSplit.2.2.2
      (fun sr hsr =>
        let ⟨ho, hrs, hbs, _⟩ := hHonestRulesProp sr hsr
        ⟨ho, resolveTrustedOrigins_of_allAuthorityScopes sr.origin sr.rule.scopes sr.blockScopes
          auth'.symbols.publicKeys auth'.blockExternalKeys ho hrs hbs⟩)
      (fun sc hsc q hq =>
        let ⟨ho, hbs, hqs, _⟩ := hHonestChecksProp sc hsc
        resolveTrustedOrigins_of_allAuthorityScopes sc.origin q.scopes sc.blockScopes
          auth'.symbols.publicKeys auth'.blockExternalKeys ho (hqs q hq) hbs)
      (fun pol hpol q hq =>
        resolveTrustedOrigins_of_allAuthorityScopes .authorizer q.scopes authHonest.scopes
          auth'.symbols.publicKeys auth'.blockExternalKeys (.inl rfl) (hScPols pol hpol q hq) hScAuth)
      hrulesBOrig hAuth'
  -- Step 6 (`SymbolInvariance.authorizesScoped_symbolTable_eq`): restore `authHonest.symbols` & `authHonest.blockExternalKeys`
  have hAuthHonest : AuthorizesScoped authHonest.initWorld authHonest.allScopedRules
      authHonest.allScopedChecks authHonest.policies authHonest.symbols authHonest.scopes
      authHonest.blockExternalKeys authHonest.limits authHonest.ffi idx :=
    authorizesScoped_symbolTable_eq hext authHonest.initWorld authHonest.allScopedRules
      authHonest.allScopedChecks authHonest.policies authHonest.scopes
      authHonest.blockExternalKeys auth'.blockExternalKeys authHonest.limits authHonest.ffi idx
      hHonestInitSyms hScAuth hHonestRulesProp hHonestChecksProp
      (fun pol hpol => ⟨hScPols pol hpol, hSyPols pol hpol⟩)
      (hhonestFfi ▸ hffi) hAuthStripped
  exact (authorize_allow_iff authHonest idx hncH).mpr hAuthHonest

/-! ### 4d. End-to-End Raw-Byte Authorization Unforgeability Experiment & Theorem -/

/-- Winning predicate for raw-byte authorization escalation: `bytes'` parses via `Biscuit.parseToken`
    under `rootPk`, loads into `auth0` via `Authorizer.addToken`, and produces `.allow idx`. -/
noncomputable def rawBytesAuthEscalationWin (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (auth0 : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (rootPkBytes : ByteArray) (bytes' : ByteArray) : Bool :=
  decide (∃ (tok' : Token) (auth' : Authorizer) (idx : Nat),
    Biscuit.parseToken S.toSignatureSuite ⟨alg, rootPkBytes⟩ bytes' allowSealed decodeLimits = .ok tok' ∧
    auth0.addToken tok' = .ok auth' ∧
    auth'.authorize = .allow idx)

/-- End-to-end raw-byte authorization unforgeability experiment:
    1. Sample root and ephemeral keypairs `(pk₀, sk₀), (pk₁, sk₁)`.
    2. Issue an honest unsealed v1 token containing `authData` (giving the adversary `sk₁` inside
       the serialized wire bytes, so arbitrary legal attenuation, third-party blocks, and sealing
       are available to the adversary).
    3. Adversary outputs arbitrary raw wire bytes `bytes'`.
    4. Adversary wins iff `parseToken → addToken → authorize` returns `.allow idx`. -/
noncomputable def rawBytesAuthEscalationExperiment (S : DeterministicSuite unifSpec)
    (alg : Algorithm) (authData : ByteArray) (auth0 : Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (adv : RawBytesChainForgeAdversary) : ProbComp Bool := do
  let keys ← sampleKeyVec 2 (S.algOf alg).keygen
  let (honestTok, _) ← buildChainPrefix S alg 0 (fun _ => authData) keys 0 (Nat.le_refl 0)
  let bytes' ← adv.main (keys ⟨0, by omega⟩).1 (encodeRawToken honestTok)
  pure (rawBytesAuthEscalationWin S alg auth0 allowSealed decodeLimits (keys ⟨0, by omega⟩).1 bytes')

/-- Advantage of an adversary in the end-to-end raw-byte authorization unforgeability experiment. -/
noncomputable def rawBytesAuthEscalationAdvantage (S : DeterministicSuite unifSpec)
    (alg : Algorithm) (authData : ByteArray) (auth0 : Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (adv : RawBytesChainForgeAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist
    (rawBytesAuthEscalationExperiment S alg authData auth0 allowSealed decodeLimits adv) {true}

/-- **End-to-End Authorization Unforgeability**:
    Given an honest v1 authority block `authData` (decoding to `authBlk`)
    that `auth0` denies (`∀ idx, authHonest.authorize ≠ .allow idx`), NO adversary handed the
    serialized wire bytes of the unsealed honest token (including its ephemeral attenuation key
    `sk₁`) can produce raw wire bytes that pass `Biscuit.parseToken → Authorizer.addToken →
    Authorizer.authorize = .allow idx`, except with advantage bounded directly by the `VCVio`
    EUF-CMA advantage of `chainReduction` against `S.algOf alg`.

    Every proof pillar is non-trivially composed along a single chain of implications:
    `parseToken` → `CodecSoundness` (`decodeBlock_first_byte_ne_zero`)
    → `PayloadInjectivity` (`blockPayloadV0_ne_blockPayloadV1`, `blockPayloadV1_auth_injective`)
    → `Monotonicity` (`attenuation_monotonicity_multi`)
    → `SymbolInvariance` (`authorizesScoped_symbolTable_eq`)
    → `ChainSecurity` (`biscuit_raw_bytes_unforgeable`, tight 1× EUF-CMA bound). -/
theorem biscuit_end_to_end_authorization_unforgeable
    (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (authData : ByteArray) (authBlk : Protobuf.Block)
    (auth0 authHonest : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (hdecAuth : decodeBlock authData decodeLimits = .ok authBlk)
    (hloadHonest : loadAuthorityBlock auth0 authBlk = .ok authHonest)
    (hcap : StepCapOk auth0.limits.maxSteps 0)
    (hscoped : AuthorizerAuthorityScoped authHonest)
    (hsyms : AuthorizerSymsResolved authHonest)
    (hffi : FfiSymsOk authHonest.symbols auth0.ffi)
    (hdeny : ∀ idx, authHonest.authorize ≠ .allow idx)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : RawBytesChainForgeAdversary) :
    rawBytesAuthEscalationAdvantage S alg authData auth0 allowSealed decodeLimits adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (chainReduction S alg 0 (fun _ => authData) (liftRawChainForgeAdv decodeLimits adv)) := by
  let joint : ProbComp (((Fin 2 → ByteArray × ByteArray) ×
      (Fin 1 → ByteArray × Signature)) × ByteArray) := do
    let keys ← sampleKeyVec 2 (S.algOf alg).keygen
    let (honestTok, pairs) ← buildChainPrefix S alg 0 (fun _ => authData) keys 0 (Nat.le_refl 0)
    let bytes' ← adv.main (keys ⟨0, by omega⟩).1 (encodeRawToken honestTok)
    pure ((keys, pairs), bytes')
  have hle : rawBytesAuthEscalationAdvantage S alg authData auth0 allowSealed decodeLimits adv ≤
      rawBytesChainForgeAdvantage S alg 0 (fun _ => authData) decodeLimits adv := by
    rw [rawBytesAuthEscalationAdvantage, rawBytesChainForgeAdvantage,
      ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist,
      show rawBytesAuthEscalationExperiment S alg authData auth0 allowSealed decodeLimits adv =
        (joint >>= fun p => pure (rawBytesAuthEscalationWin S alg auth0 allowSealed decodeLimits
          (p.1.1 ⟨0, by omega⟩).1 p.2)) by
        simp [rawBytesAuthEscalationExperiment, joint],
      show rawBytesChainForgeExperiment S alg 0 (fun _ => authData) decodeLimits adv =
        (joint >>= fun p => pure (rawBytesChainForgeWin S alg 0 decodeLimits p.1.1 p.1.2 p.2)) by
        simp [rawBytesChainForgeExperiment, joint]]
    refine evalDist_bind_pure_bool_le joint _ _ ?_
    rintro ⟨⟨keys, pairs⟩, bytes'⟩ hsupp hwin
    rw [rawBytesAuthEscalationWin, decide_eq_true_eq] at hwin
    obtain ⟨tok', auth', idx, hparse, hadd, hallow⟩ := hwin
    let rootPk : PublicKey := ⟨alg, (keys ⟨0, by omega⟩).1⟩
    obtain ⟨hdecRaw, hvalid, _⟩ :=
      parseToken_verify_sound S rootPk bytes' tok' allowSealed decodeLimits hparse
    have hvalidTrue : ChainValid S rootPk tok'.raw true :=
      ⟨⟨Or.inl rfl, hvalid.1.2⟩, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2⟩
    have hverTrue : verifyChain S.toSignatureSuite rootPk tok'.raw true = .ok () :=
      (verifyChain_ok_iff S rootPk tok'.raw true).mpr hvalidTrue
    obtain ⟨msg0, hmsg0, _⟩ := hvalid.2.1 0 (Nat.zero_le _)
    have ⟨hkeysSupp, hpair0⟩ : keys ∈ support (sampleKeyVec 2 (S.algOf alg).keygen) ∧
        (pairs ⟨0, by omega⟩).1 =
          blockPayloadV1 authData ⟨alg, (keys ⟨1, by omega⟩).1⟩ none none := by
      unfold joint at hsupp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨keys', hk', ⟨tok0, pairs0⟩, hbc, bytes0, _, heq⟩
      cases heq
      simp only [buildChainPrefix, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbc
      rcases hbc with ⟨sig0, _, heq2⟩
      cases heq2; exact ⟨hk', rfl⟩
    by_cases hne : msg0 ≠ (pairs ⟨0, by omega⟩).1
    · -- Case A: Forged authority payload differs from honest payload → block-0 EUF-CMA forgery
      dsimp only [rawBytesChainForgeWin]
      rw [hdecRaw, decide_eq_true_eq]
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [chainForgeAt, decide_eq_true_eq]
      exact ⟨hverTrue, Or.inl ⟨Nat.zero_le _, rfl, msg0, hmsg0, hne⟩⟩
    · -- Case B: Same authority payload → deterministic pipeline implies `authHonest` allows → contradiction
      have hnextPk : (⟨alg, (keys ⟨1, by omega⟩).1⟩ : PublicKey).bytes.size =
          (⟨alg, (keys ⟨1, by omega⟩).1⟩ : PublicKey).algorithm.publicKeySize := by
        simp only [sampleKeyVec, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hkeysSupp
        rcases hkeysSupp with ⟨k0, _, g1, ⟨k1, hk1, g2, _, hg1⟩, heq⟩
        subst heq; subst hg1
        exact S.keygen_pk_size alg hk1
      have hmsgEq : blockPayloadAt tok'.raw 0 =
          .ok (blockPayloadV1 authData ⟨alg, (keys ⟨1, by omega⟩).1⟩ none none) := by
        rw [hmsg0, not_ne_iff.mp hne, hpair0]
      exact absurd
        (parseToken_same_authority_implies_honest_allow S rootPk ⟨alg, (keys ⟨1, by omega⟩).1⟩
          authData authBlk auth0 authHonest allowSealed decodeLimits bytes' tok' auth' idx
          hdecAuth hnextPk hloadHonest hcap hscoped hsyms hffi hparse hmsgEq hadd hallow)
        (hdeny idx)
  have hchain := biscuit_raw_bytes_unforgeable S alg 0 (fun _ => authData) decodeLimits hSignFromSk adv
  simp only [Nat.cast_zero, zero_add, one_mul] at hchain
  exact hle.trans hchain

end ComposedEndToEnd

/-! ## 5. Multi-Block Prefix Attenuation, Scope Predicates, & Third-Party Pipeline -/

section PrefixAndThirdParty

open scoped Classical

private theorem foldl_index_snd {α β : Type} (step : α × Nat → β → α × Nat)
    (hstep : ∀ p b, (step p b).2 = p.2 + 1) :
    ∀ (l : List β) (p : α × Nat), (l.foldl step p).2 = p.2 + l.length
  | [], _ => by simp
  | b :: rest, p => by
      simp only [List.foldl_cons, List.length_cons]
      have h := foldl_index_snd step hstep rest (step p b)
      rw [hstep p b] at h
      omega

private theorem initWorld_foldl_prefix_attenuation (L : Nat) :
    ∀ (attBlocks : List LoadedBlock) (w : World) (k : Nat), k ≥ L + 1 →
      let res := attBlocks.foldl (init := (w, k)) fun (acc, i) blk =>
        (acc.addFacts (.block i) blk.facts, i + 1)
      prefixSlice L w.facts = prefixSlice L res.1.facts ∧
      w.facts.size ≤ res.1.facts.size ∧
      res.1.steps = w.steps ∧ res.1.iterations = w.iterations
  | [], w, _, _ => ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | blk :: rest, w, k, hk => by
      dsimp only [List.foldl_cons]
      have h1 := prefixSlice_addFacts_attenuation L w k hk blk.facts
      have h2 := initWorld_foldl_prefix_attenuation L rest
        (w.addFacts (.block k) blk.facts) (k + 1) (by omega)
      exact ⟨h1.1.symm.trans h2.1, Nat.le_trans h1.2.1 h2.2.1,
        h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem allScopedRules_foldl_prefix_attenuation (L : Nat) :
    ∀ (attBlocks : List LoadedBlock) (acc : Array ScopedRule) (k : Nat), k ≥ L + 1 →
      ∃ extra : Array ScopedRule,
        (attBlocks.foldl (init := (acc, k)) fun (out, i) blk =>
          let blkRules := blk.rules.map fun r =>
            { origin := .block i, rule := r, blockScopes := blk.scopes }
          (out ++ blkRules, i + 1)).1 = acc ++ extra ∧
        ∀ sr ∈ extra.toList, ∃ m ≥ L + 1, sr.origin = .block m
  | [], acc, _, _ => ⟨#[], by simp, by simp⟩
  | blk :: rest, acc, k, hk => by
      dsimp only [List.foldl_cons]
      let blkRules : Array ScopedRule :=
        blk.rules.map fun r => { origin := .block k, rule := r, blockScopes := blk.scopes }
      obtain ⟨extra, heq, hmem⟩ :=
        allScopedRules_foldl_prefix_attenuation L rest (acc ++ blkRules) (k + 1) (by omega)
      refine ⟨blkRules ++ extra, by rw [heq]; exact Array.ext' (by simp), fun sr hsr => ?_⟩
      rw [Array.toList_append, List.mem_append] at hsr
      rcases hsr with h1 | h2
      · simp only [blkRules, Array.toList_map, List.mem_map] at h1
        rcases h1 with ⟨r, _, rfl⟩; exact ⟨k, hk, rfl⟩
      · exact hmem sr h2

private theorem initWorld_foldl_symsOk (st : SymbolTable) :
    ∀ (blks : List LoadedBlock) (w : World) (k : Nat),
      WorldSymsOk st w →
      (∀ blk ∈ blks, ∀ f ∈ blk.facts.toList, FactSymsOk st f) →
      WorldSymsOk st (blks.foldl (init := (w, k)) fun (acc, i) blk =>
        (acc.addFacts (.block i) blk.facts, i + 1)).1
  | [], w, _, hw, _ => hw
  | blk :: rest, w, k, hw, hblks => by
      dsimp only [List.foldl_cons]
      exact initWorld_foldl_symsOk st rest (w.addFacts (.block k) blk.facts) (k + 1)
        (addFacts_worldSymsOk st w (.block k) blk.facts hw (hblks blk (List.mem_cons_self ..)))
        (fun b hb => hblks b (List.mem_cons_of_mem _ hb))

private theorem initWorld_foldl_steps :
    ∀ (blks : List LoadedBlock) (w : World) (k : Nat),
      (blks.foldl (init := (w, k)) fun (acc, i) blk =>
        (acc.addFacts (.block i) blk.facts, i + 1)).1.steps = w.steps
  | [], w, _ => rfl
  | blk :: rest, w, k => by
      dsimp only [List.foldl_cons]
      rw [initWorld_foldl_steps rest _ (k + 1), addFacts_preserves_steps]

private theorem allScopedRules_foldl_mem (L : Nat) :
    ∀ (blks : List LoadedBlock) (acc : Array ScopedRule) (k : Nat),
      k + blks.length ≤ L + 1 →
      ∀ sr ∈ (blks.foldl (init := (acc, k)) fun (out, i) blk =>
        let blkRules := blk.rules.map fun r =>
          { origin := .block i, rule := r, blockScopes := blk.scopes }
        (out ++ blkRules, i + 1)).1.toList,
        sr ∈ acc.toList ∨
        ∃ blk ∈ blks, ∃ r ∈ blk.rules.toList,
          IsPrefixOrigin L sr.origin ∧ sr.rule = r ∧ sr.blockScopes = blk.scopes
  | [], acc, _, _, sr, hsr => .inl hsr
  | blk :: rest, acc, k, hk, sr, hsr => by
      dsimp only [List.foldl_cons] at hsr
      let blkRules : Array ScopedRule :=
        blk.rules.map fun r => { origin := .block k, rule := r, blockScopes := blk.scopes }
      have hk' : (k + 1) + rest.length ≤ L + 1 := by simp only [List.length_cons] at hk; omega
      rcases allScopedRules_foldl_mem L rest (acc ++ blkRules) (k + 1) hk' sr hsr with h1 | h2
      · rw [Array.toList_append, List.mem_append] at h1
        rcases h1 with ha | hb
        · exact .inl ha
        · simp only [blkRules, Array.toList_map, List.mem_map] at hb
          rcases hb with ⟨r, hr, rfl⟩
          exact .inr ⟨blk, List.mem_cons_self .., r, hr,
            .inr ⟨k, by simp only [List.length_cons] at hk; omega, rfl⟩, rfl, rfl⟩
      · rcases h2 with ⟨b, hb, r, hr, horig, hreq, hbs⟩
        exact .inr ⟨b, List.mem_cons_of_mem _ hb, r, hr, horig, hreq, hbs⟩

private theorem allScopedChecks_foldl_mem (L : Nat) :
    ∀ (blks : List LoadedBlock) (acc : Array ScopedCheck) (k : Nat),
      k + blks.length ≤ L + 1 →
      ∀ sc ∈ (blks.foldl (init := (acc, k)) fun (out, i) blk =>
        let blkChecks := blk.checks.mapIdx fun j c =>
          { origin := .block i, checkIndex := j, check := c, blockScopes := blk.scopes }
        (out ++ blkChecks, i + 1)).1.toList,
        sc ∈ acc.toList ∨
        ∃ blk ∈ blks, ∃ c ∈ blk.checks.toList,
          IsPrefixOrigin L sc.origin ∧ sc.check = c ∧ sc.blockScopes = blk.scopes
  | [], acc, _, _, sc, hsc => .inl hsc
  | blk :: rest, acc, k, hk, sc, hsc => by
      dsimp only [List.foldl_cons] at hsc
      let blkChecks : Array ScopedCheck :=
        blk.checks.mapIdx fun j c =>
          { origin := .block k, checkIndex := j, check := c, blockScopes := blk.scopes }
      have hk' : (k + 1) + rest.length ≤ L + 1 := by simp only [List.length_cons] at hk; omega
      rcases allScopedChecks_foldl_mem L rest (acc ++ blkChecks) (k + 1) hk' sc hsc with h1 | h2
      · rw [Array.toList_append, List.mem_append] at h1
        rcases h1 with ha | hb
        · exact .inl ha
        · rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
          obtain ⟨j, hj, rfl⟩ := hb
          simp only [blkChecks, Array.size_mapIdx] at hj
          simp only [blkChecks, Array.getElem_mapIdx]
          have hcm : blk.checks[j] ∈ blk.checks.toList :=
            Array.mem_toList_iff.mpr (Array.getElem_mem hj)
          exact .inr ⟨blk, List.mem_cons_self .., blk.checks[j], hcm,
            .inr ⟨k, by simp only [List.length_cons] at hk; omega, rfl⟩, rfl, rfl⟩
      · rcases h2 with ⟨b, hb, c, hc, horig, hceq, hbs⟩
        exact .inr ⟨b, List.mem_cons_of_mem _ hb, c, hc, horig, hceq, hbs⟩

/-- All symbols AND public-key scope indices in `auth` resolve in `auth.symbols`. -/
def AuthorizerResolved (auth : Authorizer) : Prop :=
  AuthorizerSymsResolved auth ∧
  (∀ s ∈ auth.scopes.toList, ScopePkOk auth.symbols s) ∧
  (∀ r ∈ auth.rules.toList, ∀ s ∈ r.scopes.toList, ScopePkOk auth.symbols s) ∧
  (∀ c ∈ auth.checks.toList, ∀ q ∈ c.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk auth.symbols s) ∧
  (∀ p ∈ auth.policies.toList, ∀ q ∈ p.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk auth.symbols s) ∧
  (∀ blk ∈ auth.tokenBlocks.toList,
    (∀ s ∈ blk.scopes.toList, ScopePkOk auth.symbols s) ∧
    (∀ r ∈ blk.rules.toList, ∀ s ∈ r.scopes.toList, ScopePkOk auth.symbols s) ∧
    (∀ c ∈ blk.checks.toList, ∀ q ∈ c.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk auth.symbols s))

/-- A scope uses no `.publicKey` entry (only `.authority` or `.previous`). -/
def IsNoPublicKeyScope (s : Scope) : Prop :=
  s = .authority ∨ s = .previous

/-- Every scope in `auth` (authorizer + loaded token blocks) is `.authority` or `.previous`,
    permitting arbitrary `trusting authority` and `trusting previous` across prefix blocks. -/
def AuthorizerNoPublicKeyScopes (auth : Authorizer) : Prop :=
  (∀ s ∈ auth.scopes.toList, IsNoPublicKeyScope s) ∧
  (∀ r ∈ auth.rules.toList, ∀ s ∈ r.scopes.toList, IsNoPublicKeyScope s) ∧
  (∀ c ∈ auth.checks.toList, ∀ q ∈ c.queries.toList, ∀ s ∈ q.scopes.toList, IsNoPublicKeyScope s) ∧
  (∀ p ∈ auth.policies.toList, ∀ q ∈ p.queries.toList, ∀ s ∈ q.scopes.toList, IsNoPublicKeyScope s) ∧
  (∀ blk ∈ auth.tokenBlocks.toList,
    (∀ s ∈ blk.scopes.toList, IsNoPublicKeyScope s) ∧
    (∀ r ∈ blk.rules.toList, ∀ s ∈ r.scopes.toList, IsNoPublicKeyScope s) ∧
    (∀ c ∈ blk.checks.toList, ∀ q ∈ c.queries.toList, ∀ s ∈ q.scopes.toList, IsNoPublicKeyScope s))

/-- Every non-negative `.publicKey` scope index resolving in `st` maps to a key in `allowedPks`. -/
def ScopePkIn (st : SymbolTable) (allowedPks : List PublicKey) : Scope → Prop
  | .authority => True
  | .previous  => True
  | .publicKey pkIdx =>
      pkIdx < 0 ∨ ∀ pk, st.resolvePublicKey? pkIdx.toInt.toNat = some pk → pk ∈ allowedPks

/-- Every `.publicKey` scope appearing in `auth` resolves only to public keys in `allowedPks`. -/
def AuthorizerPublicKeyScopesIn (auth : Authorizer) (allowedPks : List PublicKey) : Prop :=
  (∀ s ∈ auth.scopes.toList, ScopePkIn auth.symbols allowedPks s) ∧
  (∀ r ∈ auth.rules.toList, ∀ s ∈ r.scopes.toList, ScopePkIn auth.symbols allowedPks s) ∧
  (∀ c ∈ auth.checks.toList, ∀ q ∈ c.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkIn auth.symbols allowedPks s) ∧
  (∀ p ∈ auth.policies.toList, ∀ q ∈ p.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkIn auth.symbols allowedPks s) ∧
  (∀ blk ∈ auth.tokenBlocks.toList,
    (∀ s ∈ blk.scopes.toList, ScopePkIn auth.symbols allowedPks s) ∧
    (∀ r ∈ blk.rules.toList, ∀ s ∈ r.scopes.toList, ScopePkIn auth.symbols allowedPks s) ∧
    (∀ c ∈ blk.checks.toList, ∀ q ∈ c.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkIn auth.symbols allowedPks s))

private theorem isNoPublicKeyScope_imp_pkIn (st : SymbolTable) (allowedPks : List PublicKey)
    {s : Scope} (h : IsNoPublicKeyScope s) : ScopePkIn st allowedPks s := by
  rcases h with rfl | rfl <;> trivial

/-- Any authorizer with no `.publicKey` scopes satisfies `AuthorizerPublicKeyScopesIn` for any `allowedPks`. -/
theorem authorizerNoPublicKeyScopes_imp_in (auth : Authorizer) (allowedPks : List PublicKey)
    (h : AuthorizerNoPublicKeyScopes auth) : AuthorizerPublicKeyScopesIn auth allowedPks :=
  ⟨fun s hs => isNoPublicKeyScope_imp_pkIn _ _ (h.1 s hs),
   fun r hr s hs => isNoPublicKeyScope_imp_pkIn _ _ (h.2.1 r hr s hs),
   fun c hc q hq s hs => isNoPublicKeyScope_imp_pkIn _ _ (h.2.2.1 c hc q hq s hs),
   fun p hp q hq s hs => isNoPublicKeyScope_imp_pkIn _ _ (h.2.2.2.1 p hp q hq s hs),
   fun blk hb =>
     let hblk := h.2.2.2.2 blk hb
     ⟨fun s hs => isNoPublicKeyScope_imp_pkIn _ _ (hblk.1 s hs),
      fun r hr s hs => isNoPublicKeyScope_imp_pkIn _ _ (hblk.2.1 r hr s hs),
      fun c hc q hq s hs => isNoPublicKeyScope_imp_pkIn _ _ (hblk.2.2 c hc q hq s hs)⟩⟩

/-- No suffix block `m > L` of `raw'` carries a third-party signature under `extPk` whose
    `(blockData, prevSig)` pair was queried to the third-party oracle. -/
def noQueriedSuffixExt (L : Nat) (extPk : PublicKey)
    (tpQueried : List (ByteArray × Signature)) (raw' : RawToken) : Prop :=
  ∀ m, L < m → m ≤ raw'.blocks.size →
    ∀ ext ps, (blockAt raw' m).externalSignature = some ext →
      ext.publicKey = extPk →
      prevSigAt raw' m = some ps →
      ((blockAt raw' m).block, ps) ∉ tpQueried

private theorem scopeNoSuffixMatch_of_pkIn (L : Nat) (st : SymbolTable)
    (allowedPks : List PublicKey) (tok' : Token) (extKeys' : Array (Option PublicKey))
    (hek : ∀ i (hi : i < extKeys'.size),
      extKeys'[i]'hi = (blockAt tok'.raw i).externalSignature.map (·.publicKey))
    (hsz : extKeys'.size = 1 + tok'.raw.blocks.size)
    (hnoMatch : ¬ ∃ m, L < m ∧ m ≤ tok'.raw.blocks.size ∧
      ∃ ext, (blockAt tok'.raw m).externalSignature = some ext ∧ ext.publicKey ∈ allowedPks)
    {s : Scope} (hpkIn : ScopePkIn st allowedPks s) :
    ScopeNoSuffixMatch L st.publicKeys extKeys' s := by
  cases s with
  | authority | previous => trivial
  | publicKey pkIdx =>
      rcases hpkIn with hneg | hin
      · exact .inl hneg
      · right
        intro targetPk hres i hgt hi heq
        have htMem : targetPk ∈ allowedPks := hin targetPk hres
        rw [hek i hi] at heq
        cases hex : (blockAt tok'.raw i).externalSignature with
        | none => rw [hex] at heq; simp at heq
        | some ext =>
            rw [hex] at heq; simp only [Option.map_some, Option.some.injEq] at heq
            exact hnoMatch ⟨i, hgt, by omega, ext, hex, heq ▸ htMem⟩

private theorem prefixBlocks_eq_of_decode_match (L : Nat) (tok' : Token)
    (prefixDatas : Fin (L + 1) → ByteArray) (prefixBlks : List Protobuf.Block)
    (decodeLimits : DecodeLimits)
    (hLen : prefixBlks.length = L + 1)
    (hdecPref : ∀ k : Fin (L + 1),
      decodeBlock (prefixDatas k) decodeLimits = .ok (prefixBlks[k.val]'(by omega)))
    (hsz : tok'.blocks.size = 1 + tok'.raw.blocks.size)
    (hdec : ∀ k (hk : k ≤ tok'.raw.blocks.size),
      decodeBlock (blockAt tok'.raw k).block decodeLimits = .ok (tok'.blocks[k]'(by omega)))
    (hlen : L ≤ tok'.raw.blocks.size)
    (hmatch : ∀ k : Fin (L + 1),
      (blockAt tok'.raw k.val).block = prefixDatas k ∧
      (blockAt tok'.raw k.val).externalSignature = none) :
    ∃ restBlks : List Protobuf.Block, tok'.blocks.toList = prefixBlks ++ restBlks := by
  have htakeLen : (tok'.blocks.toList.take (L + 1)).length = prefixBlks.length := by
    rw [List.length_take, hLen]
    have : tok'.blocks.toList.length = tok'.blocks.size := rfl
    omega
  have htakeEq : tok'.blocks.toList.take (L + 1) = prefixBlks := by
    apply List.ext_getElem htakeLen
    intro i hi1 hi2
    have hiLt : i < L + 1 := by omega
    have hiLe : i ≤ tok'.raw.blocks.size := by omega
    have hd1 := hdec i hiLe
    rw [(hmatch ⟨i, hiLt⟩).1, hdecPref ⟨i, hiLt⟩] at hd1
    have hblkEq := Except.ok.inj hd1.symm
    have hlhs : (tok'.blocks.toList.take (L + 1))[i]'hi1 = tok'.blocks[i]'(by omega) := by
      rw [List.getElem_take]; rfl
    rw [hlhs, hblkEq]
  exact ⟨tok'.blocks.toList.drop (L + 1), by rw [← htakeEq, List.take_append_drop]⟩

/-- **Deterministic Multi-Block Prefix + Third-Party Pipeline Lemma**:
    If `tok'` (parsed from raw wire bytes) matches the `(L + 1)`-block first-party prefix
    `prefixDatas` (with `externalSignature = none` on `0 .. L`) and `auth0` allows `tok'` with
    policy index `idx`, then either `authHonest` (loaded with just `prefixBlks`) already allows
    with `idx`, OR some suffix block `m > L` carries an external signature under a key in
    `allowedPks`. -/
theorem parseToken_same_prefix_implies_honest_allow_or_suffix_extKey
    {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey)
    (L : Nat) (prefixDatas : Fin (L + 1) → ByteArray) (prefixBlks : List Protobuf.Block)
    (allowedPks : List PublicKey)
    (auth0 authHonest : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (bytes' : ByteArray) (tok' : Token) (auth' : Authorizer) (idx : Nat)
    (hLen : prefixBlks.length = L + 1)
    (hdecPref : ∀ k : Fin (L + 1),
      decodeBlock (prefixDatas k) decodeLimits = .ok (prefixBlks[k.val]'(by omega)))
    (hloadHonest : loadPrefixBlocks auth0 prefixBlks = .ok authHonest)
    (hcap : StepCapOk auth0.limits.maxSteps 0)
    (hres : AuthorizerResolved authHonest)
    (hpkIn : AuthorizerPublicKeyScopesIn authHonest allowedPks)
    (hffi : FfiSymsOk authHonest.symbols auth0.ffi)
    (hparse : Biscuit.parseToken S.toSignatureSuite rootPk bytes' allowSealed decodeLimits = .ok tok')
    (hlen : L ≤ tok'.raw.blocks.size)
    (hmatch : ∀ k : Fin (L + 1),
      (blockAt tok'.raw k.val).block = prefixDatas k ∧
      (blockAt tok'.raw k.val).externalSignature = none)
    (hadd : auth0.addToken tok' = .ok auth')
    (hallow : auth'.authorize = .allow idx) :
    authHonest.authorize = .allow idx ∨
    ∃ m, L < m ∧ m ≤ tok'.raw.blocks.size ∧
      ∃ ext, (blockAt tok'.raw m).externalSignature = some ext ∧ ext.publicKey ∈ allowedPks := by
  by_cases hExt : ∃ m, L < m ∧ m ≤ tok'.raw.blocks.size ∧
      ∃ ext, (blockAt tok'.raw m).externalSignature = some ext ∧ ext.publicKey ∈ allowedPks
  · exact .inr hExt
  · left
    obtain ⟨hszTok, hdecTok⟩ :=
      parseToken_blocks_decode S rootPk bytes' tok' allowSealed decodeLimits hparse
    obtain ⟨restBlks, hblksList⟩ :=
      prefixBlocks_eq_of_decode_match L tok' prefixDatas prefixBlks decodeLimits
        hLen hdecPref hszTok hdecTok hlen hmatch
    obtain ⟨hext, ⟨attBlocks, htbEq⟩, hszH, hextKeys, hekAll,
        hscopesEq, hfactsEq, hrulesEq, hchecksEq, hpolsEq, hworldEq,
        hnc', hncH, hlimEq, hffiEq, hlimH, hworldH, hffiH⟩ :=
      addToken_prefix_split L auth0 authHonest auth' tok' prefixBlks restBlks
        hLen hblksList hszTok (fun k hk => (hmatch ⟨k, by omega⟩).2) hloadHonest hadd
    have hekSz : auth'.blockExternalKeys.size = 1 + tok'.raw.blocks.size := by
      unfold Authorizer.blockExternalKeys
      have htbSz : auth'.tokenBlocks.size = tok'.blocks.size := by
        unfold Authorizer.addToken at hadd
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hadd
        cases hl : Authorizer.addTokenBlocksLoop 0 tok'.blocks.toList
            (tok'.raw.authority :: tok'.raw.blocks.toList) SymbolTable.empty auth0.symbols
            (Array.mkEmpty tok'.blocks.size) with
        | error _ => rw [hl] at hadd; cases hadd
        | ok res =>
            rw [hl] at hadd; simp only [Except.ok.injEq] at hadd; subst hadd
            have hs := (addTokenBlocksLoop_size_and_extKeys tok'.blocks.toList
              (tok'.raw.authority :: tok'.raw.blocks.toList) 0 SymbolTable.empty auth0.symbols
              (Array.mkEmpty tok'.blocks.size) res.1 res.2 (by simp; omega) hl).1
            simpa [Array.mkEmpty] using hs
      simp [htbSz, hszTok]
    have hPair : ∀ {s : Scope}, ScopePkOk authHonest.symbols s →
        ScopePkIn authHonest.symbols allowedPks s →
        ScopePkOk authHonest.symbols s ∧
          ScopeNoSuffixMatch L authHonest.symbols.publicKeys auth'.blockExternalKeys s :=
      fun hok hin => ⟨hok, scopeNoSuffixMatch_of_pkIn L authHonest.symbols allowedPks tok'
        auth'.blockExternalKeys hekAll hekSz hExt hin⟩
    have hworldSplit :
        prefixSlice L authHonest.initWorld.facts = prefixSlice L auth'.initWorld.facts ∧
        authHonest.initWorld.facts.size ≤ auth'.initWorld.facts.size ∧
        auth'.initWorld.steps = authHonest.initWorld.steps ∧
        auth'.initWorld.iterations = authHonest.initWorld.iterations := by
      unfold Authorizer.initWorld
      simp only [htbEq, hworldEq, hfactsEq, ← Array.foldl_toList, Array.toList_append, List.foldl_append]
      have hidx : (authHonest.tokenBlocks.toList.foldl
          (init := (authHonest.world.addFacts .authorizer authHonest.facts, 0))
          fun (w, i) blk => (w.addFacts (.block i) blk.facts, i + 1)).2 = L + 1 := by
        rw [foldl_index_snd _ (fun ⟨_, _⟩ _ => rfl)]; simp [hszH]
      rw [show (authHonest.tokenBlocks.toList.foldl
          (init := (authHonest.world.addFacts .authorizer authHonest.facts, 0))
          fun (w, i) blk => (w.addFacts (.block i) blk.facts, i + 1)) =
        ((authHonest.tokenBlocks.toList.foldl
          (init := (authHonest.world.addFacts .authorizer authHonest.facts, 0))
          fun (w, i) blk => (w.addFacts (.block i) blk.facts, i + 1)).1, L + 1) from
        Prod.ext rfl hidx]
      exact initWorld_foldl_prefix_attenuation L attBlocks.toList _ (L + 1) (Nat.le_refl _)
    obtain ⟨rulesB, hrulesSplit, hrulesBOrig⟩ :
        ∃ rulesB, auth'.allScopedRules = authHonest.allScopedRules ++ rulesB ∧
          ∀ sr ∈ rulesB.toList, ∃ k ≥ L + 1, sr.origin = .block k := by
      unfold Authorizer.allScopedRules
      simp only [htbEq, hrulesEq, hscopesEq, ← Array.foldl_toList, Array.toList_append, List.foldl_append]
      let authRules : Array ScopedRule := authHonest.rules.map fun r =>
        { origin := .authorizer, rule := r, blockScopes := authHonest.scopes }
      have hidx : (authHonest.tokenBlocks.toList.foldl (init := (authRules, 0))
          fun (out, i) blk =>
            let blkRules := blk.rules.map fun r =>
              { origin := .block i, rule := r, blockScopes := blk.scopes }
            (out ++ blkRules, i + 1)).2 = L + 1 := by
        rw [foldl_index_snd _ (fun ⟨_, _⟩ _ => rfl)]; simp [hszH]
      rw [show (authHonest.tokenBlocks.toList.foldl (init := (authRules, 0))
          fun (out, i) blk =>
            let blkRules := blk.rules.map fun r =>
              { origin := .block i, rule := r, blockScopes := blk.scopes }
            (out ++ blkRules, i + 1)) =
        ((authHonest.tokenBlocks.toList.foldl (init := (authRules, 0))
          fun (out, i) blk =>
            let blkRules := blk.rules.map fun r =>
              { origin := .block i, rule := r, blockScopes := blk.scopes }
            (out ++ blkRules, i + 1)).1, L + 1) from Prod.ext rfl hidx]
      exact allScopedRules_foldl_prefix_attenuation L attBlocks.toList _ (L + 1) (Nat.le_refl _)
    obtain ⟨checksB, hchecksSplit⟩ :
        ∃ checksB, auth'.allScopedChecks = authHonest.allScopedChecks ++ checksB := by
      unfold Authorizer.allScopedChecks
      simp only [htbEq, hchecksEq, hscopesEq, ← Array.foldl_toList, Array.toList_append, List.foldl_append]
      let authChecks : Array ScopedCheck := authHonest.checks.mapIdx fun j c =>
        { origin := .authorizer, checkIndex := j, check := c, blockScopes := authHonest.scopes }
      have hidx : (authHonest.tokenBlocks.toList.foldl (init := (authChecks, 0))
          fun (out, i) blk =>
            let blkChecks := blk.checks.mapIdx fun j c =>
              { origin := .block i, checkIndex := j, check := c, blockScopes := blk.scopes }
            (out ++ blkChecks, i + 1)).2 = L + 1 := by
        rw [foldl_index_snd _ (fun ⟨_, _⟩ _ => rfl)]; simp [hszH]
      rw [show (authHonest.tokenBlocks.toList.foldl (init := (authChecks, 0))
          fun (out, i) blk =>
            let blkChecks := blk.checks.mapIdx fun j c =>
              { origin := .block i, checkIndex := j, check := c, blockScopes := blk.scopes }
            (out ++ blkChecks, i + 1)) =
        ((authHonest.tokenBlocks.toList.foldl (init := (authChecks, 0))
          fun (out, i) blk =>
            let blkChecks := blk.checks.mapIdx fun j c =>
              { origin := .block i, checkIndex := j, check := c, blockScopes := blk.scopes }
            (out ++ blkChecks, i + 1)).1, L + 1) from Prod.ext rfl hidx]
      exact allScopedChecks_foldl_append attBlocks.toList _ (L + 1)
    obtain ⟨⟨hSyWorld, hSyFacts, hSyRules, hSyChecks, hSyPols, hSyBlks⟩,
        hOkAuth, hOkRules, hOkChecks, hOkPols, hOkBlks⟩ := hres
    obtain ⟨hInAuth, hInRules, hInChecks, hInPols, hInBlks⟩ := hpkIn
    have hAuthScopesPair : ∀ s ∈ authHonest.scopes.toList,
        ScopePkOk authHonest.symbols s ∧
        ScopeNoSuffixMatch L authHonest.symbols.publicKeys auth'.blockExternalKeys s :=
      fun s hs => hPair (hOkAuth s hs) (hInAuth s hs)
    have hHonestRulesProp : ∀ sr ∈ authHonest.allScopedRules.toList,
        IsPrefixOrigin L sr.origin ∧
        (∀ s ∈ sr.rule.scopes.toList, ScopePkOk authHonest.symbols s ∧
          ScopeNoSuffixMatch L authHonest.symbols.publicKeys auth'.blockExternalKeys s) ∧
        (∀ s ∈ sr.blockScopes.toList, ScopePkOk authHonest.symbols s ∧
          ScopeNoSuffixMatch L authHonest.symbols.publicKeys auth'.blockExternalKeys s) ∧
        RuleSymsOk authHonest.symbols sr.rule := by
      intro sr hsr
      unfold Authorizer.allScopedRules at hsr
      simp only [← Array.foldl_toList] at hsr
      rcases allScopedRules_foldl_mem L authHonest.tokenBlocks.toList _ 0
          (by simp [hszH]) sr hsr with h1 | h2
      · simp only [Array.toList_map, List.mem_map] at h1
        rcases h1 with ⟨r, hr, rfl⟩
        exact ⟨.inl rfl, fun s hs => hPair (hOkRules r hr s hs) (hInRules r hr s hs),
          hAuthScopesPair, hSyRules r hr⟩
      · rcases h2 with ⟨blk, hb, r, hr, horig, hreq, hbs⟩
        rw [hreq, hbs]
        exact ⟨horig,
          fun s hs => hPair ((hOkBlks blk hb).2.1 r hr s hs) ((hInBlks blk hb).2.1 r hr s hs),
          fun s hs => hPair ((hOkBlks blk hb).1 s hs) ((hInBlks blk hb).1 s hs),
          (hSyBlks blk hb).2.1 r hr⟩
    have hHonestChecksProp : ∀ sc ∈ authHonest.allScopedChecks.toList,
        IsPrefixOrigin L sc.origin ∧
        (∀ s ∈ sc.blockScopes.toList, ScopePkOk authHonest.symbols s ∧
          ScopeNoSuffixMatch L authHonest.symbols.publicKeys auth'.blockExternalKeys s) ∧
        (∀ q ∈ sc.check.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk authHonest.symbols s ∧
          ScopeNoSuffixMatch L authHonest.symbols.publicKeys auth'.blockExternalKeys s) ∧
        CheckSymsOk authHonest.symbols sc.check := by
      intro sc hsc
      unfold Authorizer.allScopedChecks at hsc
      simp only [← Array.foldl_toList] at hsc
      rcases allScopedChecks_foldl_mem L authHonest.tokenBlocks.toList _ 0
          (by simp [hszH]) sc hsc with h1 | h2
      · rw [Array.mem_toList_iff, Array.mem_iff_getElem] at h1
        obtain ⟨j, hj, rfl⟩ := h1
        simp only [Array.size_mapIdx] at hj
        simp only [Array.getElem_mapIdx]
        have hcm : authHonest.checks[j] ∈ authHonest.checks.toList :=
          Array.mem_toList_iff.mpr (Array.getElem_mem hj)
        exact ⟨.inl rfl, hAuthScopesPair,
          fun q hq s hs => hPair (hOkChecks _ hcm q hq s hs) (hInChecks _ hcm q hq s hs),
          hSyChecks _ hcm⟩
      · rcases h2 with ⟨blk, hb, c, hc, horig, hceq, hbs⟩
        rw [hceq, hbs]
        exact ⟨horig,
          fun s hs => hPair ((hOkBlks blk hb).1 s hs) ((hInBlks blk hb).1 s hs),
          fun q hq s hs => hPair ((hOkBlks blk hb).2.2 c hc q hq s hs) ((hInBlks blk hb).2.2 c hc q hq s hs),
          (hSyBlks blk hb).2.2 c hc⟩
    have hHonestPolsProp : ∀ pol ∈ authHonest.policies.toList,
        (∀ q ∈ pol.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk authHonest.symbols s ∧
          ScopeNoSuffixMatch L authHonest.symbols.publicKeys auth'.blockExternalKeys s) ∧
        PolicySymsOk authHonest.symbols pol :=
      fun pol hpol =>
        ⟨fun q hq s hs => hPair (hOkPols pol hpol q hq s hs) (hInPols pol hpol q hq s hs),
         hSyPols pol hpol⟩
    have hHonestInitSyms : WorldSymsOk authHonest.symbols authHonest.initWorld := by
      unfold Authorizer.initWorld
      rw [← Array.foldl_toList]
      exact initWorld_foldl_symsOk authHonest.symbols authHonest.tokenBlocks.toList _ 0
        (addFacts_worldSymsOk authHonest.symbols authHonest.world .authorizer authHonest.facts hSyWorld hSyFacts)
        (fun blk hb => (hSyBlks blk hb).1)
    have hCapInit : StepCapOk authHonest.limits.maxSteps authHonest.initWorld.steps := by
      have hstEq : authHonest.initWorld.steps = 0 := by
        unfold Authorizer.initWorld
        rw [← Array.foldl_toList, initWorld_foldl_steps, addFacts_preserves_steps, hworldH]
      rw [hstEq, hlimH]; exact hcap
    have hAuth' : AuthorizesScoped auth'.initWorld auth'.allScopedRules auth'.allScopedChecks
        auth'.policies auth'.symbols auth'.scopes auth'.blockExternalKeys auth'.limits auth'.ffi idx :=
      (authorize_allow_iff auth' idx hnc').mp hallow
    rw [hrulesSplit, hchecksSplit, hpolsEq, hscopesEq, hlimEq, hffiEq] at hAuth'
    have hAuthStripped : AuthorizesScoped authHonest.initWorld authHonest.allScopedRules
        authHonest.allScopedChecks authHonest.policies auth'.symbols authHonest.scopes
        auth'.blockExternalKeys authHonest.limits authHonest.ffi idx :=
      attenuation_monotonicity_prefix L authHonest.initWorld auth'.initWorld
        authHonest.allScopedRules rulesB authHonest.allScopedChecks checksB
        authHonest.policies auth'.symbols authHonest.scopes auth'.blockExternalKeys
        authHonest.limits authHonest.ffi idx hCapInit
        hworldSplit.1 hworldSplit.2.1 hworldSplit.2.2.1 hworldSplit.2.2.2
        (fun sr hsr =>
          let ⟨ho, hrs, hbs, _⟩ := hHonestRulesProp sr hsr
          ⟨ho, (resolveTrustedOrigins_prefix_eq L sr.origin sr.rule.scopes sr.blockScopes
            authHonest.blockExternalKeys auth'.blockExternalKeys ho hext hextKeys hrs hbs).2⟩)
        (fun sc hsc q hq =>
          let ⟨ho, hbs, hqs, _⟩ := hHonestChecksProp sc hsc
          (resolveTrustedOrigins_prefix_eq L sc.origin q.scopes sc.blockScopes
            authHonest.blockExternalKeys auth'.blockExternalKeys ho hext hextKeys (hqs q hq) hbs).2)
        (fun pol hpol q hq =>
          (resolveTrustedOrigins_prefix_eq L .authorizer q.scopes authHonest.scopes
            authHonest.blockExternalKeys auth'.blockExternalKeys (.inl rfl) hext hextKeys
            ((hHonestPolsProp pol hpol).1 q hq) hAuthScopesPair).2)
        hrulesBOrig hAuth'
    have hAuthHonest : AuthorizesScoped authHonest.initWorld authHonest.allScopedRules
        authHonest.allScopedChecks authHonest.policies authHonest.symbols authHonest.scopes
        authHonest.blockExternalKeys authHonest.limits authHonest.ffi idx :=
      authorizesScoped_prefix_symbolTable_eq L hext authHonest.initWorld authHonest.allScopedRules
        authHonest.allScopedChecks authHonest.policies authHonest.scopes
        authHonest.blockExternalKeys auth'.blockExternalKeys hextKeys authHonest.limits authHonest.ffi idx
        hHonestInitSyms hAuthScopesPair hHonestRulesProp hHonestChecksProp hHonestPolsProp
        (hffiH ▸ hffi) hAuthStripped
    exact (authorize_allow_iff authHonest idx hncH).mpr hAuthHonest

/-- Corollary of `parseToken_same_prefix_implies_honest_allow_or_suffix_extKey` when `authHonest`
    contains no `.publicKey` scopes (permitting arbitrary `.authority` and `.previous` scopes
    across blocks `0 .. L`). -/
theorem parseToken_same_prefix_implies_honest_allow
    {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey)
    (L : Nat) (prefixDatas : Fin (L + 1) → ByteArray) (prefixBlks : List Protobuf.Block)
    (auth0 authHonest : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (bytes' : ByteArray) (tok' : Token) (auth' : Authorizer) (idx : Nat)
    (hLen : prefixBlks.length = L + 1)
    (hdecPref : ∀ k : Fin (L + 1),
      decodeBlock (prefixDatas k) decodeLimits = .ok (prefixBlks[k.val]'(by omega)))
    (hloadHonest : loadPrefixBlocks auth0 prefixBlks = .ok authHonest)
    (hcap : StepCapOk auth0.limits.maxSteps 0)
    (hres : AuthorizerResolved authHonest)
    (hnoPk : AuthorizerNoPublicKeyScopes authHonest)
    (hffi : FfiSymsOk authHonest.symbols auth0.ffi)
    (hparse : Biscuit.parseToken S.toSignatureSuite rootPk bytes' allowSealed decodeLimits = .ok tok')
    (hlen : L ≤ tok'.raw.blocks.size)
    (hmatch : ∀ k : Fin (L + 1),
      (blockAt tok'.raw k.val).block = prefixDatas k ∧
      (blockAt tok'.raw k.val).externalSignature = none)
    (hadd : auth0.addToken tok' = .ok auth')
    (hallow : auth'.authorize = .allow idx) :
    authHonest.authorize = .allow idx := by
  rcases parseToken_same_prefix_implies_honest_allow_or_suffix_extKey S rootPk L prefixDatas
      prefixBlks [] auth0 authHonest allowSealed decodeLimits bytes' tok' auth' idx hLen hdecPref
      hloadHonest hcap hres (authorizerNoPublicKeyScopes_imp_in authHonest [] hnoPk) hffi hparse
      hlen hmatch hadd hallow with hall | ⟨_, _, _, _, _, hmem⟩
  · exact hall
  · cases hmem

end PrefixAndThirdParty

/-! ## 6. Theorem 1: Multi-Block Prefix End-to-End Authorization Unforgeability -/

section PrefixEndToEnd

open scoped Classical

private theorem verifyChain_allowSealed_true {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (raw : RawToken) (allowSealed : Bool)
    (hver : verifyChain S.toSignatureSuite rootPk raw allowSealed = .ok ()) :
    verifyChain S.toSignatureSuite rootPk raw true = .ok () := by
  have hv := (verifyChain_ok_iff S rootPk raw allowSealed).mp hver
  exact (verifyChain_ok_iff S rootPk raw true).mpr
    ⟨⟨Or.inl rfl, hv.1.2⟩, hv.2.1, hv.2.2.1, hv.2.2.2⟩

/-- End-to-end raw-byte authorization unforgeability experiment for an `(L + 1)`-block honest prefix. -/
noncomputable def rawBytesPrefixAuthEscalationExperiment (S : DeterministicSuite unifSpec)
    (alg : Algorithm) (L : ℕ) (prefixDatas : Fin (L + 1) → ByteArray) (auth0 : Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (adv : RawBytesChainForgeAdversary) : ProbComp Bool := do
  let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
  let (honestTok, _) ← buildChainPrefix S alg L prefixDatas keys L (Nat.le_refl L)
  let bytes' ← adv.main (keys ⟨0, by omega⟩).1 (encodeRawToken honestTok)
  pure (rawBytesAuthEscalationWin S alg auth0 allowSealed decodeLimits (keys ⟨0, by omega⟩).1 bytes')

/-- Advantage of an adversary in the `(L + 1)`-block prefix end-to-end authorization experiment. -/
noncomputable def rawBytesPrefixAuthEscalationAdvantage (S : DeterministicSuite unifSpec)
    (alg : Algorithm) (L : ℕ) (prefixDatas : Fin (L + 1) → ByteArray) (auth0 : Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (adv : RawBytesChainForgeAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist
    (rawBytesPrefixAuthEscalationExperiment S alg L prefixDatas auth0 allowSealed decodeLimits adv) {true}

/-- **Theorem 1 — Multi-Block Prefix End-to-End Authorization Unforgeability**:
    Generalizes `biscuit_end_to_end_authorization_unforgeable` to any `(L + 1)`-block honest
    first-party prefix `prefixDatas`, allowing arbitrary `trusting authority` and `trusting previous`
    scopes across `auth0` and blocks `0 .. L` (no `AuthorizerAuthorityScoped`, no `\0ALGORITHM`
    restriction on block `0`, and no `NoSublist` hypothesis on adversarial blocks or signatures). -/
theorem biscuit_prefix_end_to_end_authorization_unforgeable
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (prefixDatas : Fin (L + 1) → ByteArray) (prefixBlks : List Protobuf.Block)
    (auth0 authHonest : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (hLen : prefixBlks.length = L + 1)
    (hdecPref : ∀ k : Fin (L + 1),
      decodeBlock (prefixDatas k) decodeLimits = .ok (prefixBlks[k.val]'(by omega)))
    (hnoAlg : ∀ k : Fin (L + 1), 1 ≤ k.val →
      NoSublist (tagPrefixList "ALGORITHM") (prefixDatas k).data.toList)
    (hloadHonest : loadPrefixBlocks auth0 prefixBlks = .ok authHonest)
    (hcap : StepCapOk auth0.limits.maxSteps 0)
    (hres : AuthorizerResolved authHonest)
    (hnoPk : AuthorizerNoPublicKeyScopes authHonest)
    (hffi : FfiSymsOk authHonest.symbols auth0.ffi)
    (hdeny : ∀ idx, authHonest.authorize ≠ .allow idx)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : RawBytesChainForgeAdversary) :
    rawBytesPrefixAuthEscalationAdvantage S alg L prefixDatas auth0 allowSealed decodeLimits adv ≤
      (L + 1 : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (chainReduction S alg L prefixDatas (liftRawChainForgeAdv decodeLimits adv)) := by
  let joint : ProbComp (((Fin (L + 2) → ByteArray × ByteArray) ×
      (Fin (L + 1) → ByteArray × Signature)) × ByteArray) := do
    let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
    let (honestTok, pairs) ← buildChainPrefix S alg L prefixDatas keys L (Nat.le_refl L)
    let bytes' ← adv.main (keys ⟨0, by omega⟩).1 (encodeRawToken honestTok)
    pure ((keys, pairs), bytes')
  have hle : rawBytesPrefixAuthEscalationAdvantage S alg L prefixDatas auth0 allowSealed decodeLimits adv ≤
      rawBytesChainForgeAdvantage S alg L prefixDatas decodeLimits adv := by
    rw [rawBytesPrefixAuthEscalationAdvantage, rawBytesChainForgeAdvantage,
      ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist,
      show rawBytesPrefixAuthEscalationExperiment S alg L prefixDatas auth0 allowSealed decodeLimits adv =
        (joint >>= fun p => pure (rawBytesAuthEscalationWin S alg auth0 allowSealed decodeLimits
          (p.1.1 ⟨0, by omega⟩).1 p.2)) by
        simp [rawBytesPrefixAuthEscalationExperiment, joint],
      show rawBytesChainForgeExperiment S alg L prefixDatas decodeLimits adv =
        (joint >>= fun p => pure (rawBytesChainForgeWin S alg L decodeLimits p.1.1 p.1.2 p.2)) by
        simp [rawBytesChainForgeExperiment, joint]]
    refine evalDist_bind_pure_bool_le joint _ _ ?_
    rintro ⟨⟨keys, pairs⟩, bytes'⟩ hsupp hwin
    rw [rawBytesAuthEscalationWin, decide_eq_true_eq] at hwin
    obtain ⟨tok', auth', idx, hparse, hadd, hallow⟩ := hwin
    let rootPk : PublicKey := ⟨alg, (keys ⟨0, by omega⟩).1⟩
    obtain ⟨hdecRaw, hvalid, _⟩ :=
      parseToken_verify_sound S rootPk bytes' tok' allowSealed decodeLimits hparse
    have hverTrue : verifyChain S.toSignatureSuite rootPk tok'.raw true = .ok () :=
      verifyChain_allowSealed_true S rootPk tok'.raw allowSealed
        ((verifyChain_ok_iff S rootPk tok'.raw allowSealed).mpr hvalid)
    obtain ⟨hKeys, honestTok, hChain⟩ :
        keys ∈ support (sampleKeyVec (L + 2) (S.algOf alg).keygen) ∧
        ∃ honestTok, (honestTok, pairs) ∈
          support (buildChainPrefix S alg L prefixDatas keys L (Nat.le_refl L)) := by
      simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨k', hk', ⟨ht, pr⟩, hbc, _, _, heq⟩
      cases heq; exact ⟨hk', ht, hbc⟩
    by_cases hforge : ∃ k : Fin (L + 1), chainForgeAt S alg L keys pairs tok'.raw k = true
    · dsimp only [rawBytesChainForgeWin]
      rw [hdecRaw, decide_eq_true_eq]
      exact hforge
    · have hnoForge : ∀ k : Fin (L + 1), chainForgeAt S alg L keys pairs tok'.raw k = false := by
        intro k
        cases hk : chainForgeAt S alg L keys pairs tok'.raw k with
        | false => rfl
        | true => exact absurd ⟨k, hk⟩ hforge
      obtain ⟨hszTok, hdecTok⟩ :=
        parseToken_blocks_decode S rootPk bytes' tok' allowSealed decodeLimits hparse
      have hproto : ∀ i ≤ tok'.raw.blocks.size,
          (blockAt tok'.raw i).block.size = 0 ∨ (blockAt tok'.raw i).block.get! 0 ≠ 0 :=
        fun i hi => decodeBlock_first_byte_ne_zero _ _ _ (hdecTok i hi)
      have hnoZeroExt : ∀ k : Fin (L + 1), 1 ≤ k.val → k.val ≤ tok'.raw.blocks.size →
          ∀ rest, (blockAt tok'.raw k.val).block.data.toList ≠ (prefixDatas k).data.toList ++ 0 :: rest :=
        fun k _ hkle rest => decodeBlock_not_append_zero (prefixDatas k) (blockAt tok'.raw k.val).block
          decodeLimits decodeLimits _ _ (hdecPref k) (hdecTok k.val hkle) rest
      obtain ⟨hlen, hpref⟩ := chain_no_forge_extracts_prefix S alg L prefixDatas keys pairs honestTok
        hKeys hChain hSignFromSk tok'.raw hverTrue hproto hnoAlg hnoZeroExt hnoForge
      exact absurd
        (parseToken_same_prefix_implies_honest_allow S rootPk L prefixDatas prefixBlks
          auth0 authHonest allowSealed decodeLimits bytes' tok' auth' idx hLen hdecPref
          hloadHonest hcap hres hnoPk hffi hparse hlen (fun k => ⟨(hpref k).1, (hpref k).2.2⟩) hadd hallow)
        (hdeny idx)
  exact hle.trans (biscuit_raw_bytes_unforgeable S alg L prefixDatas decodeLimits hSignFromSk adv)

end PrefixEndToEnd

/-! ## 7. Adaptive Multi-Token & Third-Party End-to-End Theorems over Raw Wire Bytes -/

section AdaptiveUnifiedEndToEnd

open scoped Classical

/-- Adaptive root-token minting oracle returning serialized wire bytes (`Option ByteArray`). -/
abbrev RawRootMintOracleSpec : OracleSpec RootMintReq := RootMintReq →ₒ Option ByteArray

/-- Raw-byte adversary with adaptive access to serialized root-token minting and third-party oracles. -/
structure RawBytesAdaptiveRootAndTpAdversary where
  main (rootPk extPk : ByteArray) :
    OracleComp (unifSpec + (RawRootMintOracleSpec + ThirdPartyOracleSpec)) ByteArray

/-- Adaptive `(L + 1)`-block chain-minting oracle returning serialized wire bytes (`Option ByteArray`). -/
abbrev RawChainMintOracleSpec (L : ℕ) : OracleSpec (Fin (L + 1) → ByteArray) :=
  (Fin (L + 1) → ByteArray) →ₒ Option ByteArray

/-- Raw-byte adversary with adaptive access to serialized `(L + 1)`-block chain-minting and third-party oracles. -/
structure RawBytesAdaptiveChainAndTpAdversary (L : ℕ) where
  main (rootPk extPk : ByteArray) :
    OracleComp (unifSpec + (RawChainMintOracleSpec L + ThirdPartyOracleSpec)) ByteArray

private def liftRawMintImpl (Req : Type) :
    QueryImpl (unifSpec + ((Req →ₒ Option ByteArray) + ThirdPartyOracleSpec))
      (OracleComp (unifSpec + ((Req →ₒ Option RawToken) + ThirdPartyOracleSpec))) :=
  let hUnif : QueryImpl unifSpec
      (OracleComp (unifSpec + ((Req →ₒ Option RawToken) + ThirdPartyOracleSpec))) :=
    ⟨fun n => (unifSpec + ((Req →ₒ Option RawToken) + ThirdPartyOracleSpec)).query (Sum.inl n)⟩
  let hMint : QueryImpl (Req →ₒ Option ByteArray)
      (OracleComp (unifSpec + ((Req →ₒ Option RawToken) + ThirdPartyOracleSpec))) :=
    ⟨fun req => do
      let tok? ← (unifSpec + ((Req →ₒ Option RawToken) + ThirdPartyOracleSpec)).query (Sum.inr (Sum.inl req))
      pure (tok?.map encodeRawToken)⟩
  let hTp : QueryImpl ThirdPartyOracleSpec
      (OracleComp (unifSpec + ((Req →ₒ Option RawToken) + ThirdPartyOracleSpec))) :=
    ⟨fun q => (unifSpec + ((Req →ₒ Option RawToken) + ThirdPartyOracleSpec)).query (Sum.inr (Sum.inr q))⟩
  hUnif + (hMint + hTp)

/-- Lift a raw-byte adaptive root-minting + third-party adversary to `AdaptiveRootAndThirdPartyAdversary`,
    serializing oracle replies via `encodeRawToken` and decoding the final bytes via `decodeRawTokenOrDummy`. -/
def liftRawAdaptiveRootAndTpAdv (limits : DecodeLimits)
    (adv : RawBytesAdaptiveRootAndTpAdversary) : AdaptiveRootAndThirdPartyAdversary where
  main rootPk extPk :=
    (fun bs => decodeRawTokenOrDummy bs limits) <$>
      simulateQ (liftRawMintImpl RootMintReq) (adv.main rootPk extPk)

/-- Lift a raw-byte adaptive `(L + 1)`-block chain-minting + third-party adversary to
    `AdaptiveChainAndThirdPartyAdversary L`, serializing oracle replies via `encodeRawToken`
    and decoding the final bytes via `decodeRawTokenOrDummy`. -/
def liftRawAdaptiveChainAndTpAdv (L : ℕ) (limits : DecodeLimits)
    (adv : RawBytesAdaptiveChainAndTpAdversary L) : AdaptiveChainAndThirdPartyAdversary L where
  main rootPk extPk :=
    (fun bs => decodeRawTokenOrDummy bs limits) <$>
      simulateQ (liftRawMintImpl (Fin (L + 1) → ByteArray)) (adv.main rootPk extPk)

private theorem sampleKeyVec_mem_support_iff (samp : ProbComp (ByteArray × ByteArray)) :
    ∀ (n : ℕ) (keys : Fin n → ByteArray × ByteArray),
      keys ∈ support (sampleKeyVec n samp) ↔ ∀ j : Fin n, keys j ∈ support samp
  | 0, keys => by
      simp only [sampleKeyVec, support_pure, Set.mem_singleton_iff]
      exact ⟨fun _ j => j.elim0, fun _ => funext fun j => j.elim0⟩
  | n + 1, keys => by
      simp only [sampleKeyVec, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, f, hf, rfl⟩ j
        refine Fin.cases ?_ ?_ j
        · simpa using hx
        · intro j'; simpa using (sampleKeyVec_mem_support_iff samp n f).mp hf j'
      · intro h
        refine ⟨keys 0, h 0, fun j => keys j.succ,
          (sampleKeyVec_mem_support_iff samp n _).mpr fun j => h j.succ, ?_⟩
        funext j
        refine Fin.cases rfl (fun _ => rfl) j

private theorem chainKeysOf_mem_sampleKeyVec (samp : ProbComp (ByteArray × ByteArray))
    {L Q : ℕ} {unexp : Fin (1 + Q * L) → ByteArray × ByteArray}
    {tail : Fin Q → ByteArray × ByteArray}
    (hUnexp : unexp ∈ support (sampleKeyVec (1 + Q * L) samp))
    (hTail : tail ∈ support (sampleKeyVec Q samp))
    (q : Fin Q) :
    chainKeysOf unexp tail q ∈ support (sampleKeyVec (L + 2) samp) := by
  have hu := (sampleKeyVec_mem_support_iff samp (1 + Q * L) unexp).mp hUnexp
  have ht := (sampleKeyVec_mem_support_iff samp Q tail).mp hTail
  refine (sampleKeyVec_mem_support_iff samp (L + 2) _).mpr fun j => ?_
  dsimp only [chainKeysOf]
  split
  · exact hu ⟨0, by omega⟩
  · split
    · exact hu _
    · exact ht q

private theorem decodeRawTokenOrDummy_eq_of_parseToken {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (bytes' : ByteArray)
    (tok' : Token) (allowSealed : Bool) (limits : DecodeLimits)
    (hparse : Biscuit.parseToken S.toSignatureSuite rootPk bytes' allowSealed limits = .ok tok') :
    decodeRawTokenOrDummy bytes' limits = tok'.raw := by
  have ⟨hdec, _, _⟩ := parseToken_verify_sound S rootPk bytes' tok' allowSealed limits hparse
  simp [decodeRawTokenOrDummy, hdec]

/-! ### 7a. Theorem 2 & Theorem 2b: Unbounded Adaptive Root Minting (+ Third-Party) -/

/-- Raw-byte winning condition for Model 1 authorization escalation: `bytes'` passes
    `Biscuit.parseToken → Authorizer.addToken → Authorizer.authorize = .allow idx` without
    carrying any legally-queried `extPk` third-party endorsement on a suffix block `m > 0`. -/
noncomputable def rawBytesAdaptiveRootAndTpAuthWin (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm) (auth0 : ByteArray → Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (rootPk extPk : ByteArray) (tpQueried : List (ByteArray × Signature))
    (bytes' : ByteArray) : Bool :=
  decide (∃ (tok' : Token) (auth' : Authorizer) (idx : Nat),
    Biscuit.parseToken S.toSignatureSuite ⟨alg, rootPk⟩ bytes' allowSealed decodeLimits = .ok tok' ∧
    (auth0 extPk).addToken tok' = .ok auth' ∧
    auth'.authorize = .allow idx ∧
    noQueriedSuffixExt 0 ⟨extAlg, extPk⟩ tpQueried tok'.raw)

/-- Advantage in the raw-byte unbounded adaptive root-minting + third-party authorization experiment. -/
noncomputable def rawBytesAdaptiveRootAndTpAuthAdvantage (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm) (auth0 : ByteArray → Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : RawBytesAdaptiveRootAndTpAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (do
    let t ← adaptiveRootMintAndTpTranscriptGen S alg extAlg admissibleMint admissible3P
      (fun r e => simulateQ (liftRawMintImpl RootMintReq) (adv.main r e))
    pure (rawBytesAdaptiveRootAndTpAuthWin S alg extAlg auth0 allowSealed decodeLimits
      t.1 t.2.1 t.2.2.2.1 t.2.2.2.2)) {true}

/-- **Theorem 2 — Adaptive Root Minting + Third-Party End-to-End Unforgeability (tight `1× + 1×`)**:
    Against unbounded adaptive minting of denied authority tokens (returned as serialized wire bytes)
    and a guarded third-party oracle for `⟨extAlg, extPk⟩`, where `auth0 extPk` may freely declare
    `trusting authority` and `trusting {extPk}`, escalating any token to `.allow idx` without a
    legally-queried `extPk` block on its suffix reduces tightly (`1× + 1×`) to EUF-CMA under
    `rootPk` and `extPk`. -/
theorem biscuit_adaptive_root_mint_end_to_end_unforgeable
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (auth0 : ByteArray → Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (hadmMint : ∀ (extPk authData : ByteArray), admissibleMint authData = true →
      ∃ (authBlk : Protobuf.Block) (authHonest : Authorizer),
        decodeBlock authData decodeLimits = .ok authBlk ∧
        loadAuthorityBlock (auth0 extPk) authBlk = .ok authHonest ∧
        AuthorizerResolved authHonest ∧
        AuthorizerPublicKeyScopesIn authHonest [⟨extAlg, extPk⟩] ∧
        FfiSymsOk authHonest.symbols (auth0 extPk).ffi ∧
        ∀ idx, authHonest.authorize ≠ .allow idx)
    (hadm3P : ∀ d ps, admissible3P (d, ps) = true →
      NoSublist (tagPrefixList "PREVSIG") d.data.toList ∧
      ∃ blk, decodeBlock d decodeLimits = .ok blk)
    (hcap : ∀ extPk, StepCapOk (auth0 extPk).limits.maxSteps 0)
    (adv : RawBytesAdaptiveRootAndTpAdversary) :
    rawBytesAdaptiveRootAndTpAuthAdvantage S alg extAlg auth0 allowSealed decodeLimits
        admissibleMint admissible3P adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootMintReduction S alg extAlg admissibleMint admissible3P
          (liftRawAdaptiveRootAndTpAdv decodeLimits adv)) +
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootTpReduction S alg extAlg admissibleMint admissible3P
          (liftRawAdaptiveRootAndTpAdv decodeLimits adv)) := by
  let runRaw := fun r e => simulateQ (liftRawMintImpl RootMintReq) (adv.main r e)
  have hStep :
      rawBytesAdaptiveRootAndTpAuthAdvantage S alg extAlg auth0 allowSealed decodeLimits
          admissibleMint admissible3P adv ≤
        ProbCompRuntime.probComp.evalDist (do
          let t ← adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P
            (liftRawAdaptiveRootAndTpAdv decodeLimits adv)
          pure (adaptiveRootMintAndTpWin S alg extAlg t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) {true} := by
    rw [rawBytesAdaptiveRootAndTpAuthAdvantage,
      show liftRawAdaptiveRootAndTpAdv decodeLimits adv =
        ⟨fun r e => (fun bs => decodeRawTokenOrDummy bs decodeLimits) <$> runRaw r e⟩ from rfl,
      adaptiveRootMintAndTpTranscript_map_gen]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      ProbCompRuntime.probComp_evalDist]
    refine evalDist_bind_pure_bool_le _ _ _ ?_
    rintro ⟨rootPk, extPk, mintedAuth, tpQueried, bytes'⟩ hsupp hwin
    rw [rawBytesAdaptiveRootAndTpAuthWin, decide_eq_true_eq] at hwin
    obtain ⟨tok', auth', idx, hparse, hadd, hallow, hnoQ⟩ := hwin
    have hrawEq := decodeRawTokenOrDummy_eq_of_parseToken S ⟨alg, rootPk⟩ bytes' tok' allowSealed decodeLimits hparse
    rw [hrawEq, adaptiveRootMintAndTpWin, decide_eq_true_eq]
    obtain ⟨hMintAdm, hTpAdm⟩ := adaptiveRootMintAndTpTranscriptGen_support_inv
      S alg extAlg admissibleMint admissible3P runRaw hsupp
    obtain ⟨_, hvalid, _⟩ := parseToken_verify_sound S ⟨alg, rootPk⟩ bytes' tok' allowSealed decodeLimits hparse
    have hverTrue : verifyChain S.toSignatureSuite ⟨alg, rootPk⟩ tok'.raw true = .ok () :=
      verifyChain_allowSealed_true S ⟨alg, rootPk⟩ tok'.raw allowSealed
        ((verifyChain_ok_iff S ⟨alg, rootPk⟩ tok'.raw allowSealed).mpr hvalid)
    obtain ⟨_, hdecTok⟩ := parseToken_blocks_decode S ⟨alg, rootPk⟩ bytes' tok' allowSealed decodeLimits hparse
    by_cases hmem : tok'.raw.authority.block ∈ mintedAuth
    · right
      obtain ⟨authBlk, authHonest, hdecAuth, hloadAuth, hres, hpkIn, hffi, hdeny⟩ :=
        hadmMint extPk tok'.raw.authority.block (hMintAdm _ hmem)
      have hloadPref : loadPrefixBlocks (auth0 extPk) [authBlk] = .ok authHonest := by
        rw [loadPrefixBlocks_singleton_eq]; exact hloadAuth
      rcases parseToken_same_prefix_implies_honest_allow_or_suffix_extKey S ⟨alg, rootPk⟩ 0
          (fun _ => tok'.raw.authority.block) [authBlk] [⟨extAlg, extPk⟩]
          (auth0 extPk) authHonest allowSealed decodeLimits bytes' tok' auth' idx rfl
          (fun _ => by simp; exact hdecAuth)
          hloadPref (hcap extPk) hres hpkIn hffi hparse (Nat.zero_le _)
          (fun k => ⟨by simp [blockAt], by simp [blockAt, hvalid.1.2]⟩)
          hadd hallow with hall | ⟨m, hmPos, hmLe, ext, hext, hpkMem⟩
      · exact absurd hall (hdeny idx)
      · have hpkEq : ext.publicKey = ⟨extAlg, extPk⟩ := by simpa using hpkMem
        have hps : prevSigAt tok'.raw m = some (blockAt tok'.raw (m - 1)).signature := by
          have hsucc : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hsucc]
          exact prevSigAt_succ tok'.raw (m - 1)
        refine ⟨hverTrue, ?_, m, by omega, hmLe, ext, (blockAt tok'.raw (m - 1)).signature,
          hext, hpkEq, hps, hnoQ m hmPos hmLe ext _ hext hpkEq hps⟩
        intro q hq
        obtain ⟨hns, blkQ, hdecQ⟩ := hadm3P q.1 q.2 (hTpAdm q hq)
        exact ⟨hns, fun i _ hile _ _ _ rest =>
          decodeBlock_not_append_zero q.1 (blockAt tok'.raw i).block
            decodeLimits decodeLimits blkQ _ hdecQ (hdecTok i hile) rest⟩
    · left
      exact ⟨hverTrue, decodeBlock_first_byte_ne_zero _ _ _ (hdecTok 0 (Nat.zero_le _)), hmem⟩
  exact hStep.trans (adaptive_root_mint_and_tp_unforgeable S alg extAlg admissibleMint admissible3P
    (liftRawAdaptiveRootAndTpAdv decodeLimits adv))

/-- Advantage in the raw-byte unbounded adaptive root-minting experiment (no `.publicKey` scopes). -/
noncomputable def rawBytesAdaptiveRootNoTpAuthAdvantage (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm) (auth0 : Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : RawBytesAdaptiveRootAndTpAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (do
    let t ← adaptiveRootMintAndTpTranscriptGen S alg extAlg admissibleMint admissible3P
      (fun r e => simulateQ (liftRawMintImpl RootMintReq) (adv.main r e))
    pure (rawBytesAuthEscalationWin S alg auth0 allowSealed decodeLimits t.1 t.2.2.2.2)) {true}

/-- **Theorem 2b — Pure No-3P Adaptive Root Minting End-to-End Unforgeability (tight unbounded `1×`)**:
    When every admitted authority block yields an `AuthorizerNoPublicKeyScopes` authorizer
    (arbitrary `trusting authority` and `trusting previous` scopes), NO adversary can produce raw
    wire bytes passing `Biscuit.parseToken → Authorizer.addToken → Authorizer.authorize = .allow idx`
    (unconditionally, with no `noQueriedSuffixExt` restriction), except with tight `1×` EUF-CMA
    advantage under `rootPk`. -/
theorem biscuit_adaptive_root_mint_no_tp_end_to_end_unforgeable
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (auth0 : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (hadmMint : ∀ authData : ByteArray, admissibleMint authData = true →
      ∃ (authBlk : Protobuf.Block) (authHonest : Authorizer),
        decodeBlock authData decodeLimits = .ok authBlk ∧
        loadAuthorityBlock auth0 authBlk = .ok authHonest ∧
        AuthorizerResolved authHonest ∧
        AuthorizerNoPublicKeyScopes authHonest ∧
        FfiSymsOk authHonest.symbols auth0.ffi ∧
        ∀ idx, authHonest.authorize ≠ .allow idx)
    (hcap : StepCapOk auth0.limits.maxSteps 0)
    (adv : RawBytesAdaptiveRootAndTpAdversary) :
    rawBytesAdaptiveRootNoTpAuthAdvantage S alg extAlg auth0 allowSealed decodeLimits
        admissibleMint admissible3P adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootMintReduction S alg extAlg admissibleMint admissible3P
          (liftRawAdaptiveRootAndTpAdv decodeLimits adv)) := by
  let runRaw := fun r e => simulateQ (liftRawMintImpl RootMintReq) (adv.main r e)
  let winTok : ByteArray → ByteArray → List ByteArray → List (ByteArray × Signature) → RawToken → Bool :=
    fun r _ m _ tk => decide (adaptiveRootForgeEvent S alg r m tk)
  have hStep :
      rawBytesAdaptiveRootNoTpAuthAdvantage S alg extAlg auth0 allowSealed decodeLimits
          admissibleMint admissible3P adv ≤
        ProbCompRuntime.probComp.evalDist (do
          let t ← adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P
            (liftRawAdaptiveRootAndTpAdv decodeLimits adv)
          pure (winTok t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) {true} := by
    rw [rawBytesAdaptiveRootNoTpAuthAdvantage,
      show liftRawAdaptiveRootAndTpAdv decodeLimits adv =
        ⟨fun r e => (fun bs => decodeRawTokenOrDummy bs decodeLimits) <$> runRaw r e⟩ from rfl,
      adaptiveRootMintAndTpTranscript_map_gen]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      ProbCompRuntime.probComp_evalDist]
    refine evalDist_bind_pure_bool_le _ _ _ ?_
    rintro ⟨rootPk, extPk, mintedAuth, tpQueried, bytes'⟩ hsupp hwin
    rw [rawBytesAuthEscalationWin, decide_eq_true_eq] at hwin
    obtain ⟨tok', auth', idx, hparse, hadd, hallow⟩ := hwin
    have hrawEq := decodeRawTokenOrDummy_eq_of_parseToken S ⟨alg, rootPk⟩ bytes' tok' allowSealed decodeLimits hparse
    rw [hrawEq]; dsimp only [winTok]; rw [decide_eq_true_eq]
    obtain ⟨hMintAdm, _⟩ := adaptiveRootMintAndTpTranscriptGen_support_inv
      S alg extAlg admissibleMint admissible3P runRaw hsupp
    obtain ⟨_, hvalid, _⟩ := parseToken_verify_sound S ⟨alg, rootPk⟩ bytes' tok' allowSealed decodeLimits hparse
    have hverTrue : verifyChain S.toSignatureSuite ⟨alg, rootPk⟩ tok'.raw true = .ok () :=
      verifyChain_allowSealed_true S ⟨alg, rootPk⟩ tok'.raw allowSealed
        ((verifyChain_ok_iff S ⟨alg, rootPk⟩ tok'.raw allowSealed).mpr hvalid)
    obtain ⟨_, hdecTok⟩ := parseToken_blocks_decode S ⟨alg, rootPk⟩ bytes' tok' allowSealed decodeLimits hparse
    by_cases hmem : tok'.raw.authority.block ∈ mintedAuth
    · obtain ⟨authBlk, authHonest, hdecAuth, hloadAuth, hres, hnoPk, hffi, hdeny⟩ :=
        hadmMint tok'.raw.authority.block (hMintAdm _ hmem)
      have hloadPref : loadPrefixBlocks auth0 [authBlk] = .ok authHonest := by
        rw [loadPrefixBlocks_singleton_eq]; exact hloadAuth
      exact absurd
        (parseToken_same_prefix_implies_honest_allow S ⟨alg, rootPk⟩ 0
          (fun _ => tok'.raw.authority.block) [authBlk] auth0 authHonest allowSealed decodeLimits
          bytes' tok' auth' idx rfl
          (fun _ => by simp; exact hdecAuth)
          hloadPref hcap hres hnoPk hffi hparse (Nat.zero_le _)
          (fun k => ⟨by simp [blockAt], by simp [blockAt, hvalid.1.2]⟩)
          hadd hallow)
        (hdeny idx)
    · exact ⟨hverTrue, decodeBlock_first_byte_ne_zero _ _ _ (hdecTok 0 (Nat.zero_le _)), hmem⟩
  exact hStep.trans (adaptive_root_mint_bound S alg extAlg admissibleMint admissible3P
    (liftRawAdaptiveRootAndTpAdv decodeLimits adv) winTok
    (fun _ _ _ _ _ _ hw => of_decide_eq_true hw))

/-! ### 7b. Theorem 3 & Theorem 3b: `Q`-Query Adaptive `(L + 1)`-Block Chain Minting (+ Third-Party) -/

/-- Raw-byte winning condition for Model 2 authorization escalation: `bytes'` passes
    `Biscuit.parseToken → Authorizer.addToken → Authorizer.authorize = .allow idx` without
    carrying any legally-queried `extPk` third-party endorsement on a suffix block `m > L`. -/
noncomputable def rawBytesUnifiedMultiblockAuthWin (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm) (L : ℕ) (auth0 : ByteArray → Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (rootPk extPk : ByteArray) (tpQueried : List (ByteArray × Signature))
    (bytes' : ByteArray) : Bool :=
  decide (∃ (tok' : Token) (auth' : Authorizer) (idx : Nat),
    Biscuit.parseToken S.toSignatureSuite ⟨alg, rootPk⟩ bytes' allowSealed decodeLimits = .ok tok' ∧
    (auth0 extPk).addToken tok' = .ok auth' ∧
    auth'.authorize = .allow idx ∧
    noQueriedSuffixExt L ⟨extAlg, extPk⟩ tpQueried tok'.raw)

/-- Advantage in the unified raw-byte `Q`-query adaptive `(L + 1)`-block chain-minting +
    third-party authorization experiment. -/
noncomputable def rawBytesUnifiedMultiblockAuthAdvantage (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm) (L Q : ℕ) (auth0 : ByteArray → Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (adv : RawBytesAdaptiveChainAndTpAdversary L) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (do
    let t ← adaptiveChainMintAndTpTranscriptGen S alg extAlg L Q admissibleChain admissible3P
      (fun r e => simulateQ (liftRawMintImpl (Fin (L + 1) → ByteArray)) (adv.main r e))
    pure (rawBytesUnifiedMultiblockAuthWin S alg extAlg L auth0 allowSealed decodeLimits
      (t.1 ⟨0, by omega⟩).1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)) {true}

/-- **Theorem 3 — Master Unified End-to-End Authorization Unforgeability**:
    Simultaneously combines over serialized raw wire bytes
    (`Biscuit.parseToken → Authorizer.addToken → Authorizer.authorize`):
    1. `Q`-query adaptive `(L + 1)`-block chain minting with exposed `.nextSecret` tail keys,
    2. simultaneous guarded third-party signing oracle for `⟨extAlg, extPk⟩`,
    3. arbitrary `trusting authority`, `trusting previous` (across `0 .. L`), and
       `trusting {extPk}` scopes across `auth0 extPk` and blocks `0 .. L`,
    with no `AuthorizerAuthorityScoped`, no `\0ALGORITHM` restriction on block `0`, and no
    `NoSublist` hypothesis on adversarial blocks or signatures. -/
theorem biscuit_unified_multiblock_oracle_end_to_end_unforgeable
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (auth0 : ByteArray → Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (hadmChain : ∀ (extPk : ByteArray) (datas : Fin (L + 1) → ByteArray),
      admissibleChain datas = true →
      ∃ (prefixBlks : List Protobuf.Block) (authHonest : Authorizer)
        (_ : prefixBlks.length = L + 1),
        (∀ k : Fin (L + 1), decodeBlock (datas k) decodeLimits = .ok (prefixBlks[k.val]'(by omega))) ∧
        (∀ k : Fin (L + 1), 1 ≤ k.val →
          NoSublist (tagPrefixList "ALGORITHM") (datas k).data.toList) ∧
        loadPrefixBlocks (auth0 extPk) prefixBlks = .ok authHonest ∧
        AuthorizerResolved authHonest ∧
        AuthorizerPublicKeyScopesIn authHonest [⟨extAlg, extPk⟩] ∧
        FfiSymsOk authHonest.symbols (auth0 extPk).ffi ∧
        ∀ idx, authHonest.authorize ≠ .allow idx)
    (hadm3P : ∀ d ps, admissible3P (d, ps) = true →
      NoSublist (tagPrefixList "PREVSIG") d.data.toList ∧
      ∃ blk, decodeBlock d decodeLimits = .ok blk)
    (hcap : ∀ extPk, StepCapOk (auth0 extPk).limits.maxSteps 0)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : RawBytesAdaptiveChainAndTpAdversary L) :
    rawBytesUnifiedMultiblockAuthAdvantage S alg extAlg L Q auth0 allowSealed decodeLimits
        admissibleChain admissible3P adv ≤
      (1 + Q * L : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveChainReduction S alg extAlg L Q admissibleChain admissible3P
            (liftRawAdaptiveChainAndTpAdv L decodeLimits adv)) +
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveChainTpReduction S alg extAlg L Q admissibleChain admissible3P
          (liftRawAdaptiveChainAndTpAdv L decodeLimits adv)) := by
  let runRaw := fun r e => simulateQ (liftRawMintImpl (Fin (L + 1) → ByteArray)) (adv.main r e)
  have hStep :
      rawBytesUnifiedMultiblockAuthAdvantage S alg extAlg L Q auth0 allowSealed decodeLimits
          admissibleChain admissible3P adv ≤
        ProbCompRuntime.probComp.evalDist (do
          let t ← adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P
            (liftRawAdaptiveChainAndTpAdv L decodeLimits adv)
          pure (adaptiveChainMintAndTpWin S alg extAlg t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)) {true} := by
    rw [rawBytesUnifiedMultiblockAuthAdvantage,
      show liftRawAdaptiveChainAndTpAdv L decodeLimits adv =
        ⟨fun r e => (fun bs => decodeRawTokenOrDummy bs decodeLimits) <$> runRaw r e⟩ from rfl,
      adaptiveChainMintAndTpTranscript_map_gen]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      ProbCompRuntime.probComp_evalDist]
    refine evalDist_bind_pure_bool_le _ _ _ ?_
    rintro ⟨unexp, tail, extPk, minted, tpQueried, bytes'⟩ hsupp hwin
    rw [rawBytesUnifiedMultiblockAuthWin, decide_eq_true_eq] at hwin
    obtain ⟨tok', auth', idx, hparse, hadd, hallow, hnoQ⟩ := hwin
    let rootPk : PublicKey := ⟨alg, (unexp ⟨0, by omega⟩).1⟩
    have hrawEq := decodeRawTokenOrDummy_eq_of_parseToken S rootPk bytes' tok' allowSealed decodeLimits hparse
    rw [hrawEq, adaptiveChainMintAndTpWin, decide_eq_true_eq]
    obtain ⟨hUnexp, hTail, hChainAdm, hChainWit, hTpAdm⟩ :=
      adaptiveChainMintAndTpTranscriptGen_support_inv
        S alg extAlg L Q admissibleChain admissible3P runRaw hsupp
    obtain ⟨_, hvalid, _⟩ := parseToken_verify_sound S rootPk bytes' tok' allowSealed decodeLimits hparse
    have hverTrue : verifyChain S.toSignatureSuite rootPk tok'.raw true = .ok () :=
      verifyChain_allowSealed_true S rootPk tok'.raw allowSealed
        ((verifyChain_ok_iff S rootPk tok'.raw allowSealed).mpr hvalid)
    obtain ⟨_, hdecTok⟩ := parseToken_blocks_decode S rootPk bytes' tok' allowSealed decodeLimits hparse
    obtain ⟨msg0, hmsg0, _⟩ := hvalid.2.1 0 (Nat.zero_le _)
    by_cases hmatch0 : ∃ e ∈ minted, msg0 = (e.pairs ⟨0, by omega⟩).1
    · obtain ⟨e, heM, heMsg0⟩ := hmatch0
      by_cases hatt : ∃ k : Fin L,
          chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok'.raw k.succ = true
      · exact .inl ⟨hverTrue, .inr ⟨e, heM, hatt⟩⟩
      · right
        have hnoForge : ∀ k : Fin (L + 1),
            chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok'.raw k = false := by
          intro k
          refine Fin.cases ?_ ?_ k
          · cases hk0 : chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok'.raw 0 with
            | false => rfl
            | true =>
                rw [chainForgeAt, decide_eq_true_eq] at hk0
                rcases hk0.2 with ⟨_, _, m', hm', hne⟩ | ⟨heqSz, _⟩
                · simp only [Fin.val_zero] at hm'; rw [hmsg0] at hm'; cases hm'; exact absurd heMsg0 hne
                · simp at heqSz
          · intro k'
            cases hk' : chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok'.raw k'.succ with
            | false => rfl
            | true => exact absurd ⟨k', hk'⟩ hatt
        obtain ⟨prefixBlks, authHonest, hLen, hdecPref, hnoAlg, hloadHonest, hres, hpkIn, hffi, hdeny⟩ :=
          hadmChain extPk e.datas (hChainAdm e heM)
        obtain ⟨honTok, hbc⟩ := hChainWit e heM
        have hKeys := chainKeysOf_mem_sampleKeyVec (S.algOf alg).keygen hUnexp hTail e.qIdx
        have hKeys0 : (chainKeysOf unexp tail e.qIdx ⟨0, by omega⟩).1 = (unexp ⟨0, by omega⟩).1 := by
          simp [chainKeysOf]
        have hver' : verifyChain S.toSignatureSuite
            ⟨alg, (chainKeysOf unexp tail e.qIdx ⟨0, by omega⟩).1⟩ tok'.raw true = .ok () := by
          rwa [hKeys0]
        have hproto : ∀ i ≤ tok'.raw.blocks.size,
            (blockAt tok'.raw i).block.size = 0 ∨ (blockAt tok'.raw i).block.get! 0 ≠ 0 :=
          fun i hi => decodeBlock_first_byte_ne_zero _ _ _ (hdecTok i hi)
        have hnoZeroExt : ∀ k : Fin (L + 1), 1 ≤ k.val → k.val ≤ tok'.raw.blocks.size →
            ∀ rest, (blockAt tok'.raw k.val).block.data.toList ≠ (e.datas k).data.toList ++ 0 :: rest :=
          fun k _ hkle rest => decodeBlock_not_append_zero (e.datas k) (blockAt tok'.raw k.val).block
            decodeLimits decodeLimits _ _ (hdecPref k) (hdecTok k.val hkle) rest
        obtain ⟨hlen, hpref⟩ := chain_no_forge_extracts_prefix S alg L e.datas
          (chainKeysOf unexp tail e.qIdx) e.pairs honTok hKeys hbc hSignFromSk tok'.raw
          hver' hproto hnoAlg hnoZeroExt hnoForge
        rcases parseToken_same_prefix_implies_honest_allow_or_suffix_extKey S rootPk L e.datas
            prefixBlks [⟨extAlg, extPk⟩] (auth0 extPk) authHonest allowSealed decodeLimits
            bytes' tok' auth' idx hLen hdecPref hloadHonest (hcap extPk) hres hpkIn hffi hparse
            hlen (fun k => ⟨(hpref k).1, (hpref k).2.2⟩) hadd hallow with hall | ⟨m, hmGt, hmLe, ext, hext, hpkMem⟩
        · exact absurd hall (hdeny idx)
        · have hpkEq : ext.publicKey = ⟨extAlg, extPk⟩ := by simpa using hpkMem
          have hps : prevSigAt tok'.raw m = some (blockAt tok'.raw (m - 1)).signature := by
            have hsucc : m = (m - 1) + 1 := by omega
            conv_lhs => rw [hsucc]
            exact prevSigAt_succ tok'.raw (m - 1)
          refine ⟨hverTrue, ?_, m, by omega, hmLe, ext, (blockAt tok'.raw (m - 1)).signature,
            hext, hpkEq, hps, hnoQ m hmGt hmLe ext _ hext hpkEq hps⟩
          intro q hq
          obtain ⟨hns, blkQ, hdecQ⟩ := hadm3P q.1 q.2 (hTpAdm q hq)
          exact ⟨hns, fun i _ hile _ _ _ rest =>
            decodeBlock_not_append_zero q.1 (blockAt tok'.raw i).block
              decodeLimits decodeLimits blkQ _ hdecQ (hdecTok i hile) rest⟩
    · left
      exact ⟨hverTrue, .inl ⟨msg0, hmsg0, fun e heM heq => hmatch0 ⟨e, heM, heq⟩⟩⟩
  exact hStep.trans (adaptive_multiblock_mint_and_tp_unforgeable S alg extAlg L Q
    admissibleChain admissible3P hSignFromSk (liftRawAdaptiveChainAndTpAdv L decodeLimits adv))

/-- Advantage in the raw-byte `Q`-query adaptive `(L + 1)`-block chain-minting experiment
    (no `.publicKey` scopes). -/
noncomputable def rawBytesAdaptiveMultiblockNoTpAuthAdvantage (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm) (L Q : ℕ) (auth0 : Authorizer)
    (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (adv : RawBytesAdaptiveChainAndTpAdversary L) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (do
    let t ← adaptiveChainMintAndTpTranscriptGen S alg extAlg L Q admissibleChain admissible3P
      (fun r e => simulateQ (liftRawMintImpl (Fin (L + 1) → ByteArray)) (adv.main r e))
    pure (rawBytesAuthEscalationWin S alg auth0 allowSealed decodeLimits
      (t.1 ⟨0, by omega⟩).1 t.2.2.2.2.2)) {true}

/-- **Theorem 3b — Pure No-3P Adaptive Multi-Block Chain End-to-End Unforgeability (`(1 + Q * L)×`)**:
    When every admitted `(L + 1)`-block chain yields an `AuthorizerNoPublicKeyScopes` authorizer
    (arbitrary `trusting authority` and `trusting previous` scopes across `0 .. L`), NO adversary
    can produce raw wire bytes passing `Biscuit.parseToken → Authorizer.addToken → Authorizer.authorize
    = .allow idx` (unconditionally, with no `noQueriedSuffixExt` restriction and no `+ Adv(ext)` term),
    except with advantage bounded by `(1 + Q * L) * Adv_EUF-CMA(adaptiveChainReduction)`. -/
theorem biscuit_adaptive_multiblock_no_tp_end_to_end_unforgeable
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (auth0 : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (hadmChain : ∀ datas : Fin (L + 1) → ByteArray, admissibleChain datas = true →
      ∃ (prefixBlks : List Protobuf.Block) (authHonest : Authorizer)
        (_ : prefixBlks.length = L + 1),
        (∀ k : Fin (L + 1), decodeBlock (datas k) decodeLimits = .ok (prefixBlks[k.val]'(by omega))) ∧
        (∀ k : Fin (L + 1), 1 ≤ k.val →
          NoSublist (tagPrefixList "ALGORITHM") (datas k).data.toList) ∧
        loadPrefixBlocks auth0 prefixBlks = .ok authHonest ∧
        AuthorizerResolved authHonest ∧
        AuthorizerNoPublicKeyScopes authHonest ∧
        FfiSymsOk authHonest.symbols auth0.ffi ∧
        ∀ idx, authHonest.authorize ≠ .allow idx)
    (hcap : StepCapOk auth0.limits.maxSteps 0)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : RawBytesAdaptiveChainAndTpAdversary L) :
    rawBytesAdaptiveMultiblockNoTpAuthAdvantage S alg extAlg L Q auth0 allowSealed decodeLimits
        admissibleChain admissible3P adv ≤
      (1 + Q * L : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveChainReduction S alg extAlg L Q admissibleChain admissible3P
            (liftRawAdaptiveChainAndTpAdv L decodeLimits adv)) := by
  let runRaw := fun r e => simulateQ (liftRawMintImpl (Fin (L + 1) → ByteArray)) (adv.main r e)
  let winTok : (Fin (1 + Q * L) → ByteArray × ByteArray) →
      (Fin Q → ByteArray × ByteArray) → ByteArray →
      List (MintedChainEntry L Q) → List (ByteArray × Signature) → RawToken → Bool :=
    fun u tl _ m _ tk => decide (adaptiveChainForgeEvent S alg u tl m tk)
  have hStep :
      rawBytesAdaptiveMultiblockNoTpAuthAdvantage S alg extAlg L Q auth0 allowSealed decodeLimits
          admissibleChain admissible3P adv ≤
        ProbCompRuntime.probComp.evalDist (do
          let t ← adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P
            (liftRawAdaptiveChainAndTpAdv L decodeLimits adv)
          pure (winTok t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)) {true} := by
    rw [rawBytesAdaptiveMultiblockNoTpAuthAdvantage,
      show liftRawAdaptiveChainAndTpAdv L decodeLimits adv =
        ⟨fun r e => (fun bs => decodeRawTokenOrDummy bs decodeLimits) <$> runRaw r e⟩ from rfl,
      adaptiveChainMintAndTpTranscript_map_gen]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      ProbCompRuntime.probComp_evalDist]
    refine evalDist_bind_pure_bool_le _ _ _ ?_
    rintro ⟨unexp, tail, extPk, minted, tpQueried, bytes'⟩ hsupp hwin
    rw [rawBytesAuthEscalationWin, decide_eq_true_eq] at hwin
    obtain ⟨tok', auth', idx, hparse, hadd, hallow⟩ := hwin
    let rootPk : PublicKey := ⟨alg, (unexp ⟨0, by omega⟩).1⟩
    have hrawEq := decodeRawTokenOrDummy_eq_of_parseToken S rootPk bytes' tok' allowSealed decodeLimits hparse
    rw [hrawEq]; dsimp only [winTok]; rw [decide_eq_true_eq]
    obtain ⟨hUnexp, hTail, hChainAdm, hChainWit, _⟩ :=
      adaptiveChainMintAndTpTranscriptGen_support_inv
        S alg extAlg L Q admissibleChain admissible3P runRaw hsupp
    obtain ⟨_, hvalid, _⟩ := parseToken_verify_sound S rootPk bytes' tok' allowSealed decodeLimits hparse
    have hverTrue : verifyChain S.toSignatureSuite rootPk tok'.raw true = .ok () :=
      verifyChain_allowSealed_true S rootPk tok'.raw allowSealed
        ((verifyChain_ok_iff S rootPk tok'.raw allowSealed).mpr hvalid)
    obtain ⟨_, hdecTok⟩ := parseToken_blocks_decode S rootPk bytes' tok' allowSealed decodeLimits hparse
    obtain ⟨msg0, hmsg0, _⟩ := hvalid.2.1 0 (Nat.zero_le _)
    by_cases hmatch0 : ∃ e ∈ minted, msg0 = (e.pairs ⟨0, by omega⟩).1
    · obtain ⟨e, heM, heMsg0⟩ := hmatch0
      by_cases hatt : ∃ k : Fin L,
          chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok'.raw k.succ = true
      · exact ⟨hverTrue, .inr ⟨e, heM, hatt⟩⟩
      · have hnoForge : ∀ k : Fin (L + 1),
            chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok'.raw k = false := by
          intro k
          refine Fin.cases ?_ ?_ k
          · cases hk0 : chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok'.raw 0 with
            | false => rfl
            | true =>
                rw [chainForgeAt, decide_eq_true_eq] at hk0
                rcases hk0.2 with ⟨_, _, m', hm', hne⟩ | ⟨heqSz, _⟩
                · simp only [Fin.val_zero] at hm'; rw [hmsg0] at hm'; cases hm'; exact absurd heMsg0 hne
                · simp at heqSz
          · intro k'
            cases hk' : chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok'.raw k'.succ with
            | false => rfl
            | true => exact absurd ⟨k', hk'⟩ hatt
        obtain ⟨prefixBlks, authHonest, hLen, hdecPref, hnoAlg, hloadHonest, hres, hnoPk, hffi, hdeny⟩ :=
          hadmChain e.datas (hChainAdm e heM)
        obtain ⟨honTok, hbc⟩ := hChainWit e heM
        have hKeys := chainKeysOf_mem_sampleKeyVec (S.algOf alg).keygen hUnexp hTail e.qIdx
        have hKeys0 : (chainKeysOf unexp tail e.qIdx ⟨0, by omega⟩).1 = (unexp ⟨0, by omega⟩).1 := by
          simp [chainKeysOf]
        have hver' : verifyChain S.toSignatureSuite
            ⟨alg, (chainKeysOf unexp tail e.qIdx ⟨0, by omega⟩).1⟩ tok'.raw true = .ok () := by
          rwa [hKeys0]
        have hproto : ∀ i ≤ tok'.raw.blocks.size,
            (blockAt tok'.raw i).block.size = 0 ∨ (blockAt tok'.raw i).block.get! 0 ≠ 0 :=
          fun i hi => decodeBlock_first_byte_ne_zero _ _ _ (hdecTok i hi)
        have hnoZeroExt : ∀ k : Fin (L + 1), 1 ≤ k.val → k.val ≤ tok'.raw.blocks.size →
            ∀ rest, (blockAt tok'.raw k.val).block.data.toList ≠ (e.datas k).data.toList ++ 0 :: rest :=
          fun k _ hkle rest => decodeBlock_not_append_zero (e.datas k) (blockAt tok'.raw k.val).block
            decodeLimits decodeLimits _ _ (hdecPref k) (hdecTok k.val hkle) rest
        obtain ⟨hlen, hpref⟩ := chain_no_forge_extracts_prefix S alg L e.datas
          (chainKeysOf unexp tail e.qIdx) e.pairs honTok hKeys hbc hSignFromSk tok'.raw
          hver' hproto hnoAlg hnoZeroExt hnoForge
        exact absurd
          (parseToken_same_prefix_implies_honest_allow S rootPk L e.datas prefixBlks auth0
            authHonest allowSealed decodeLimits bytes' tok' auth' idx hLen hdecPref hloadHonest
            hcap hres hnoPk hffi hparse hlen (fun k => ⟨(hpref k).1, (hpref k).2.2⟩) hadd hallow)
          (hdeny idx)
    · exact ⟨hverTrue, .inl ⟨msg0, hmsg0, fun e heM heq => hmatch0 ⟨e, heM, heq⟩⟩⟩
  exact hStep.trans (adaptive_multiblock_mint_bound S alg extAlg L Q admissibleChain admissible3P
    hSignFromSk (liftRawAdaptiveChainAndTpAdv L decodeLimits adv) winTok
    (fun _ _ _ _ _ _ _ hw => of_decide_eq_true hw))

end AdaptiveUnifiedEndToEnd

end BiscuitProofs
