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
   (`CodecSoundness`), v0/v1 payload domain separation & one-sided injectivity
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
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = pk →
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

/-! ### 4a. `RemapM` and `addToken` Append-Only `SymbolTable` Monotonicity -/

private def RemapExtends {α : Type} (m : RemapM α) : Prop :=
  ∀ dst a dst', m.run dst = .ok (a, dst') → SymbolTableExtends dst dst'

private theorem remapM_pure_extends {α : Type} (a : α) : RemapExtends (pure a) := by
  intro dst _ dst' h
  simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]; exact SymbolTableExtends.refl _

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
      (l.mapM f).run st = .ok (bs, st') → SymbolTableExtends st st' by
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
      rw [← h.2]; exact SymbolTableExtends.intern dst s

private theorem remapVar_extends (src : SymbolTable) (id : UInt32) :
    RemapExtends (remapVar src id) := by
  intro dst a dst' h
  unfold remapVar at h
  cases hr : src.resolve? id.toUInt64 with
  | none =>
      simp only [hr] at h
      split at h
      · simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact SymbolTableExtends.refl _
      · simp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at h
        cases h
  | some s =>
      simp only [hr, bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
        get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
        Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact SymbolTableExtends.intern dst s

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
        rw [← h.2]
        intro idx s hres
        unfold SymbolTable.internPublicKey
        cases dst.indexOfPublicKey? pk with
        | some _ => exact hres
        | none => exact hres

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

private theorem addTokenBlockStep_extends (i : Nat) (blk : Protobuf.Block)
    (extKey : Option PublicKey) (tokenSt dstSt tokenSt' dstSt' : SymbolTable) (lb : LoadedBlock)
    (h : Authorizer.addTokenBlockStep i blk extKey tokenSt dstSt = .ok (tokenSt', dstSt', lb)) :
    SymbolTableExtends dstSt dstSt' := by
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
              rw [← h.2.1]
              exact remapBlock_extends pair.2 blk extKey dstSt res.1 res.2 hrm

private theorem addTokenBlocksLoop_extends :
    ∀ (blks : List Protobuf.Block) (sbs : List SignedBlock) (i : Nat)
      (tokenSt dstSt : SymbolTable) (acc : Array LoadedBlock)
      (dstSt' : SymbolTable) (out : Array LoadedBlock),
      Authorizer.addTokenBlocksLoop i blks sbs tokenSt dstSt acc = .ok (dstSt', out) →
      SymbolTableExtends dstSt dstSt' ∧ ∃ suffix : Array LoadedBlock, out = acc ++ suffix
  | [], _, _, _, dstSt, acc, dstSt', out, h => by
      simp only [Authorizer.addTokenBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨SymbolTableExtends.refl _, #[], by simp⟩
  | blk :: restBlks, sbs, i, tokenSt, dstSt, acc, dstSt', out, h => by
      unfold Authorizer.addTokenBlocksLoop at h
      cases sbs with
      | nil =>
          simp only [Bind.bind, Except.bind] at h
          cases hst : Authorizer.addTokenBlockStep i blk none tokenSt dstSt with
          | error _ => rw [hst] at h; cases h
          | ok res =>
              rw [hst] at h; dsimp only at h
              have hext1 := addTokenBlockStep_extends i blk none tokenSt dstSt res.1 res.2.1 res.2.2 hst
              obtain ⟨hext2, suf, hsuf⟩ := addTokenBlocksLoop_extends restBlks [] (i + 1)
                res.1 res.2.1 (acc.push res.2.2) dstSt' out h
              exact ⟨hext1.trans hext2, #[res.2.2] ++ suf, by rw [hsuf]; exact Array.ext' (by simp)⟩
      | cons sb more =>
          simp only [Bind.bind, Except.bind] at h
          cases hst : Authorizer.addTokenBlockStep i blk (sb.externalSignature.map (·.publicKey)) tokenSt dstSt with
          | error _ => rw [hst] at h; cases h
          | ok res =>
              rw [hst] at h; dsimp only at h
              have hext1 := addTokenBlockStep_extends i blk _ tokenSt dstSt res.1 res.2.1 res.2.2 hst
              obtain ⟨hext2, suf, hsuf⟩ := addTokenBlocksLoop_extends restBlks more (i + 1)
                res.1 res.2.1 (acc.push res.2.2) dstSt' out h
              exact ⟨hext1.trans hext2, #[res.2.2] ++ suf, by rw [hsuf]; exact Array.ext' (by simp)⟩

/-- Loading an honest single-block authority `authBlk` into `auth0`. -/
def loadAuthorityBlock (auth0 : Authorizer) (authBlk : Protobuf.Block) :
    Except AuthError Authorizer := do
  let (_, dstSt', loaded0) ←
    Authorizer.addTokenBlockStep 0 authBlk none SymbolTable.empty auth0.symbols
  pure { auth0 with symbols := dstSt', tokenBlocks := #[loaded0], world := {}, worldConverged := false }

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
          refine ⟨hext, ⟨suf, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    block-0 signed payload as the honest v1 authority block `authData` (which decodes to `authBlk`
    and is `\0ALGORITHM`-free), and `auth0` allows `tok'` with `idx`, then `authHonest` (loaded
    with just `authBlk`) ALREADY allows with `idx`. -/
theorem parseToken_same_authority_implies_honest_allow {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk nextPkHonest : PublicKey)
    (authData : ByteArray) (authBlk : Protobuf.Block)
    (auth0 authHonest : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (bytes' : ByteArray) (tok' : Token) (auth' : Authorizer) (idx : Nat)
    (hdecAuth : decodeBlock authData decodeLimits = .ok authBlk)
    (hnoAlg : NoSublist (tagPrefixList "ALGORITHM") authData.data.toList)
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
            exact blockPayloadV1_injective_blockData hnoAlg
              (decodeBlock_not_append_zero authData tok'.raw.authority.block decodeLimits decodeLimits authBlk blk0 hdecAuth hdec0)
              hmsg0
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
      have haddSteps : ∀ (w : World) (orig : Origin) (fs : Array Fact), (w.addFacts orig fs).steps = w.steps := by
        intro w orig fs; unfold World.addFacts; rw [← Array.foldl_toList]
        suffices ∀ (l : List Fact) (a : World), (l.foldl (init := a) fun x f => x.addFact orig f).steps = a.steps from
          this fs.toList w
        intro l; induction l with
        | nil => intro a; rfl
        | cons f rest ih =>
            intro a; simp only [List.foldl_cons]
            have hf : (a.addFact orig f).steps = a.steps := by
              unfold World.addFact World.addTaggedFact; dsimp only; split <;> rfl
            exact (ih _).trans hf
      rw [haddSteps, haddSteps, hhonestWorld]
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
    Given an honest v1 authority block `authData` (decoding to `authBlk` without `\0ALGORITHM`)
    that `auth0` denies (`∀ idx, authHonest.authorize ≠ .allow idx`), NO adversary handed the
    serialized wire bytes of the unsealed honest token (including its ephemeral attenuation key
    `sk₁`) can produce raw wire bytes that pass `Biscuit.parseToken → Authorizer.addToken →
    Authorizer.authorize = .allow idx`, except with advantage bounded directly by the `VCVio`
    EUF-CMA advantage of `chainReduction` against `S.algOf alg`.

    Every proof pillar is non-trivially composed along a single chain of implications:
    `parseToken` → `CodecSoundness` (`decodeBlock_first_byte_ne_zero`, `decodeBlock_not_append_zero`)
    → `PayloadInjectivity` (`blockPayloadV0_ne_blockPayloadV1`, `blockPayloadV1_injective_blockData`)
    → `Monotonicity` (`attenuation_monotonicity_multi`)
    → `SymbolInvariance` (`authorizesScoped_symbolTable_eq`)
    → `ChainSecurity` (`biscuit_raw_bytes_unforgeable`, tight 1× EUF-CMA bound). -/
theorem biscuit_end_to_end_authorization_unforgeable
    (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (authData : ByteArray) (authBlk : Protobuf.Block)
    (auth0 authHonest : Authorizer) (allowSealed : Bool) (decodeLimits : DecodeLimits)
    (hdecAuth : decodeBlock authData decodeLimits = .ok authBlk)
    (hnoAlg : NoSublist (tagPrefixList "ALGORITHM") authData.data.toList)
    (hloadHonest : loadAuthorityBlock auth0 authBlk = .ok authHonest)
    (hcap : StepCapOk auth0.limits.maxSteps 0)
    (hscoped : AuthorizerAuthorityScoped authHonest)
    (hsyms : AuthorizerSymsResolved authHonest)
    (hffi : FfiSymsOk authHonest.symbols auth0.ffi)
    (hdeny : ∀ idx, authHonest.authorize ≠ .allow idx)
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
    have hpair0 : (pairs ⟨0, by omega⟩).1 =
        blockPayloadV1 authData ⟨alg, (keys ⟨1, by omega⟩).1⟩ none none := by
      unfold joint at hsupp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨keys', _, ⟨tok0, pairs0⟩, hbc, bytes0, _, heq⟩
      cases heq
      simp only [buildChainPrefix, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbc
      rcases hbc with ⟨sig0, _, heq2⟩
      cases heq2; rfl
    by_cases hne : msg0 ≠ (pairs ⟨0, by omega⟩).1
    · -- Case A: Forged authority payload differs from honest payload → block-0 EUF-CMA forgery
      dsimp only [rawBytesChainForgeWin]
      rw [hdecRaw, decide_eq_true_eq]
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [chainForgeAt, decide_eq_true_eq]
      exact ⟨hverTrue, Or.inl ⟨Nat.zero_le _, rfl, msg0, hmsg0, hne⟩⟩
    · -- Case B: Same authority payload → deterministic pipeline implies `authHonest` allows → contradiction
      have hmsgEq : blockPayloadAt tok'.raw 0 =
          .ok (blockPayloadV1 authData ⟨alg, (keys ⟨1, by omega⟩).1⟩ none none) := by
        rw [hmsg0, not_ne_iff.mp hne, hpair0]
      exact absurd
        (parseToken_same_authority_implies_honest_allow S rootPk ⟨alg, (keys ⟨1, by omega⟩).1⟩
          authData authBlk auth0 authHonest allowSealed decodeLimits bytes' tok' auth' idx
          hdecAuth hnoAlg hloadHonest hcap hscoped hsyms hffi hparse hmsgEq hadd hallow)
        (hdeny idx)
  have hchain := biscuit_raw_bytes_unforgeable S alg 0 (fun _ => authData) decodeLimits adv
  simp only [Nat.cast_zero, zero_add, one_mul] at hchain
  exact hle.trans hchain

end ComposedEndToEnd

end BiscuitProofs
