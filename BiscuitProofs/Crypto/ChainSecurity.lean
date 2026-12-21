import Biscuit.Crypto.Chain
import BiscuitProofs.Crypto.PayloadInjectivity
import VCVio.CryptoFoundations.SignatureAlg
import VCVio.OracleComp.Constructions.UniformFinMeasure

/-! Formal cryptographic security proofs for the Eclipse Biscuit signature chain in `VCVio`. -/

namespace BiscuitProofs.Crypto

open Biscuit.Crypto Biscuit.Crypto.Payload
open OracleComp OracleSpec MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## 1. Bridge between `Biscuit.Crypto.SignatureSuite` and `VCVio.SignatureAlg` -/

/-- Project any algorithm slice of a `Biscuit.Crypto.SignatureSuite` to a `VCVio.SignatureAlg`. -/
def toSignatureAlg {ι : Type} {spec : OracleSpec ι}
    (suite : SignatureSuite (OracleComp spec)) (alg : Algorithm) :
    SignatureAlg (OracleComp spec) ByteArray ByteArray ByteArray ByteArray where
  keygen := do
    match ← suite.keygen alg with
    | .ok kp => pure (kp.publicKey.bytes, kp.secretKey.bytes)
    | .error _ => pure (ByteArray.empty, ByteArray.empty)
  sign _pk sk msg := do
    match ← suite.sign ⟨alg, sk⟩ msg with
    | .ok sig => pure sig
    | .error _ => pure ByteArray.empty
  verify pk msg sig :=
    pure <| match suite.verify ⟨alg, pk⟩ msg sig with
      | .ok b => b
      | .error _ => false

/-- Algorithm-indexed `VCVio.SignatureAlg` family with deterministic verification and
    public-key derivation, instantiating `Biscuit.Crypto.SignatureSuite`. -/
structure DeterministicSuite {ι : Type} (spec : OracleSpec ι) where
  algOf      : Algorithm → SignatureAlg (OracleComp spec) ByteArray ByteArray ByteArray ByteArray
  publicOfSk : Algorithm → ByteArray → ByteArray
  verifyFn   : Algorithm → ByteArray → ByteArray → ByteArray → Bool
  verify_eq  : ∀ alg pk msg σ, (algOf alg).verify pk msg σ = pure (verifyFn alg pk msg σ)
  keygen_pk  : ∀ alg kp, kp ∈ support (algOf alg).keygen → publicOfSk alg kp.2 = kp.1
  sha256     : ByteArray → ByteArray := id

/-- Convert a `DeterministicSuite` into a `Biscuit.Crypto.SignatureSuite`. -/
def DeterministicSuite.toSignatureSuite {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) : SignatureSuite (OracleComp spec) where
  keygen alg := do
    let (pk, sk) ← (S.algOf alg).keygen
    pure (.ok { publicKey := ⟨alg, pk⟩, secretKey := ⟨alg, sk⟩ })
  publicFromSk sk := .ok ⟨sk.algorithm, S.publicOfSk sk.algorithm sk.bytes⟩
  sign sk msg := do
    let sig ← (S.algOf sk.algorithm).sign (S.publicOfSk sk.algorithm sk.bytes) sk.bytes msg
    pure (.ok sig)
  verify pk msg sig := .ok (S.verifyFn pk.algorithm pk.bytes msg sig)
  sha256 := S.sha256

lemma toSignatureAlg_keygen_eq {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (alg : Algorithm) :
    (toSignatureAlg S.toSignatureSuite alg).keygen = (S.algOf alg).keygen := by
  simp [toSignatureAlg, DeterministicSuite.toSignatureSuite]

lemma toSignatureAlg_verify_eq {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (alg : Algorithm) (pk msg σ : ByteArray) :
    (toSignatureAlg S.toSignatureSuite alg).verify pk msg σ = (S.algOf alg).verify pk msg σ := by
  simp [toSignatureAlg, DeterministicSuite.toSignatureSuite, S.verify_eq]

/-- `SameMessageBinding` (e.g., Ed25519 signature uniqueness vs. ECDSA malleability) upgrades
    EUF-CMA to SUF-CMA directly via `VCVio.SignatureAlg`. -/
theorem suf_from_euf_and_sameMessageBinding {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (alg : Algorithm)
    (runtime : ProbCompRuntime (OracleComp spec))
    {ε : ℝ≥0∞} (hbind : (S.algOf alg).SameMessageBinding runtime ε)
    (adv : SignatureAlg.StrongUnforgeableAdversary (S.algOf alg)) :
    SignatureAlg.strongUnforgeableAdvantage runtime adv ≤
      SignatureAlg.unforgeableAdvantage runtime adv.toUnforgeableAdversary + ε :=
  SignatureAlg.strongUnforgeableAdvantage_le_euf_add_of_sameMessageBinding runtime hbind adv

/-! ## 2. `runWithSigningOracle` helpers -/

section SigningOracleHelpers

variable {sigAlg : SignatureAlg ProbComp ByteArray ByteArray ByteArray ByteArray}

def signQuery (msg : ByteArray) :
    OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) ByteArray :=
  (unifSpec + (ByteArray →ₒ ByteArray)).query (Sum.inr msg)

def liftProb {α : Type} (mx : ProbComp α) :
    OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) α :=
  liftM mx

lemma runWithSigningOracle_pure (pk sk : ByteArray) {α : Type} (a : α) :
    sigAlg.runWithSigningOracle pk sk (pure a) = pure (a, []) := by
  simp [SignatureAlg.runWithSigningOracle]

lemma runWithSigningOracle_bind (pk sk : ByteArray) {α β : Type}
    (mx : OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) α)
    (f : α → OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) β) :
    sigAlg.runWithSigningOracle pk sk (mx >>= f) = (do
      let (a, l₁) ← sigAlg.runWithSigningOracle pk sk mx
      let (b, l₂) ← sigAlg.runWithSigningOracle pk sk (f a)
      pure (b, l₁ ++ l₂)) := by
  simp [SignatureAlg.runWithSigningOracle, simulateQ_bind, WriterT.run_bind]

lemma runWithSigningOracle_liftProb (pk sk : ByteArray) {α : Type} (mx : ProbComp α) :
    sigAlg.runWithSigningOracle pk sk (liftProb mx) = (·, []) <$> mx := by
  simp only [SignatureAlg.runWithSigningOracle, liftProb]
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
      simp only [liftM_bind, simulateQ_bind, WriterT.run_bind]
      have hq : (simulateQ (unifSpec.passthrough + sigAlg.signingOracle pk sk)
          (liftM (liftM (OracleSpec.query n) : ProbComp (Fin (n + 1))) :
            OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) (Fin (n + 1)))).run =
          (·, []) <$> (liftM (OracleSpec.query n) : ProbComp (Fin (n + 1))) := by
        change ((QueryImpl.id' unifSpec).liftTarget
          (WriterT (QueryLog (ByteArray →ₒ ByteArray)) ProbComp) n).run = _
        rfl
      rw [hq]
      simp only [map_eq_bind_pure_comp, bind_assoc, ih]
      simp [map_eq_bind_pure_comp]

lemma runWithSigningOracle_signQuery (pk sk msg : ByteArray) :
    sigAlg.runWithSigningOracle pk sk (signQuery msg) = (do
      let σ ← sigAlg.sign pk sk msg
      pure (σ, [⟨msg, σ⟩])) := by
  simp [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle, signQuery,
    simulateQ_query, QueryImpl.withLogging_apply, WriterT.run_bind]

end SigningOracleHelpers

/-! ## 3. Characterization of `Biscuit.Crypto.verifyChain` -/

/-- Block at index `i` in `tok` (`0` = authority, `k + 1` = `tok.blocks[k]`). -/
def blockAt (tok : RawToken) : Nat → SignedBlock
  | 0     => tok.authority
  | k + 1 => tok.blocks[k]?.getD tok.authority

/-- Public key that signs block `i` (`0` = `rootPk`, `1` = `authority.nextKey`, `k + 2` = `blocks[k].nextKey`). -/
def blockKey (rootPk : PublicKey) (tok : RawToken) : Nat → PublicKey
  | 0     => rootPk
  | 1     => tok.authority.nextKey
  | k + 2 => (tok.blocks[k]?.getD tok.authority).nextKey

/-- Previous block signature bound into block `i` (`none` for authority). -/
def prevSigAt (tok : RawToken) : Nat → Option Signature
  | 0     => none
  | 1     => some tok.authority.signature
  | k + 2 => some (tok.blocks[k]?.getD tok.authority).signature

/-- Framed signature payload for block `i`. -/
def blockPayloadAt (tok : RawToken) (i : Nat) : Except CryptoError ByteArray :=
  let blk := blockAt tok i
  Payload.blockPayload blk.version blk.block blk.nextKey (prevSigAt tok i)
    (blk.externalSignature.map (·.signature))

/-- Pure predicate characterizing `verifyChain S.toSignatureSuite rootPk tok allowSealed = .ok ()`. -/
def ChainValid {ι : Type} {spec : OracleSpec ι} (S : DeterministicSuite spec)
    (rootPk : PublicKey) (tok : RawToken) (allowSealed : Bool := true) : Prop :=
  (allowSealed = true ∨ tok.isSealed = false) ∧
  (∀ i ≤ tok.blocks.size,
    ∃ msg, blockPayloadAt tok i = .ok msg ∧
      S.verifyFn (blockKey rootPk tok i).algorithm (blockKey rootPk tok i).bytes
        msg (blockAt tok i).signature = true) ∧
  (∀ i, 1 ≤ i → i ≤ tok.blocks.size → ∀ ext, (blockAt tok i).externalSignature = some ext →
    ∃ ps, prevSigAt tok i = some ps ∧
      S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
        (Payload.externalPayloadV1 (blockAt tok i).block ps) ext.signature = true) ∧
  (match tok.proof with
   | .nextSecret skBytes =>
       (⟨tok.lastBlock.nextKey.algorithm, S.publicOfSk tok.lastBlock.nextKey.algorithm skBytes⟩ : PublicKey) =
         tok.lastBlock.nextKey
   | .finalSignature finalSig =>
       S.verifyFn tok.lastBlock.nextKey.algorithm tok.lastBlock.nextKey.bytes
         (Payload.sealPayload tok.lastBlock.block tok.lastBlock.nextKey tok.lastBlock.signature)
         finalSig = true)

private lemma blockAt_succ_of_lt (tok : RawToken) {k : Nat} (hk : k < tok.blocks.size) :
    blockAt tok (k + 1) = tok.blocks[k] := by
  simp [blockAt, Array.getElem?_eq_getElem hk]

private lemma blockKey_succ (rootPk : PublicKey) (tok : RawToken) (k : Nat) :
    blockKey rootPk tok (k + 1) = (blockAt tok k).nextKey := by
  cases k <;> rfl

private lemma prevSigAt_succ (tok : RawToken) (k : Nat) :
    prevSigAt tok (k + 1) = some (blockAt tok k).signature := by
  cases k <;> rfl

private lemma lastBlock_eq_blockAt (tok : RawToken) :
    tok.lastBlock = blockAt tok tok.blocks.size := by
  unfold RawToken.lastBlock
  cases hsz : tok.blocks.size with
  | zero =>
      simp [Array.back?, hsz, blockAt]
  | succ k =>
      simp [Array.back?, hsz, blockAt]

private lemma byteArray_beq_eq_true_iff (a b : ByteArray) : (a == b) = true ↔ a = b := by
  cases a with | mk d₁ =>
  cases b with | mk d₂ =>
  change (d₁ == d₂) = true ↔ ByteArray.mk d₁ = ByteArray.mk d₂
  simp

private lemma publicKey_beq_eq_true_iff (a b : PublicKey) : (a == b) = true ↔ a = b := by
  cases a with | mk a₁ b₁ =>
  cases b with | mk a₂ b₂ =>
  change ((a₁ == a₂) && (b₁ == b₂)) = true ↔ _
  rw [Bool.and_eq_true, byteArray_beq_eq_true_iff]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : a₁ = a₂ := by
      cases a₁ <;> cases a₂ <;> first | rfl | (exfalso; revert ha; decide)
    rcases ha' with rfl; rcases hb with rfl; rfl
  · intro h; cases h
    exact ⟨by cases a₁ <;> rfl, rfl⟩

/-- Non-dependent per-block verification step used for clean `List.range'` induction. -/
private def verifyBlockStepFn {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (tok : RawToken) (i : Nat)
    (s : PublicKey × Signature × SignedBlock) :
    Except CryptoError (ForInStep (PublicKey × Signature × SignedBlock)) :=
  let curPk := s.1
  let curSig := s.2.1
  let blk := blockAt tok (i + 1)
  let blkIdx := i + 1
  match Payload.blockPayload blk.version blk.block blk.nextKey
      (some curSig) (blk.externalSignature.map (·.signature)) with
  | .error e => .error e
  | .ok payload =>
      match blk.externalSignature with
      | some ext =>
          if S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
              (Payload.externalPayloadV1 blk.block curSig) ext.signature then
            if S.verifyFn curPk.algorithm curPk.bytes payload blk.signature then
              .ok (.yield (blk.nextKey, blk.signature, blk))
            else .error (.invalidSignature blkIdx)
          else .error (.invalidExternalSignature blkIdx)
      | none =>
          if S.verifyFn curPk.algorithm curPk.bytes payload blk.signature then
            .ok (.yield (blk.nextKey, blk.signature, blk))
          else .error (.invalidSignature blkIdx)

private lemma verifyLoop_res_eq {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (tok : RawToken) :
    ∀ (m k : Nat), k + m = tok.blocks.size →
      ∀ (res : PublicKey × Signature × SignedBlock),
      forIn (List.range' k m 1)
        ((blockAt tok k).nextKey, (blockAt tok k).signature, blockAt tok k)
        (verifyBlockStepFn S tok) = .ok res →
      res = (tok.lastBlock.nextKey, tok.lastBlock.signature, tok.lastBlock) := by
  intro m
  induction m with
  | zero =>
      intro k hkm res hr
      have hk : k = tok.blocks.size := by omega
      subst hk
      simp [List.range'] at hr
      rw [lastBlock_eq_blockAt]
      exact hr.symm
  | succ m ih =>
      intro k hkm res hr
      rw [List.range'_succ, List.forIn_cons] at hr
      dsimp only [verifyBlockStepFn] at hr
      cases hp : Payload.blockPayload (blockAt tok (k + 1)).version (blockAt tok (k + 1)).block
          (blockAt tok (k + 1)).nextKey (some (blockAt tok k).signature)
          ((blockAt tok (k + 1)).externalSignature.map (·.signature)) with
      | error e => rw [hp] at hr; cases hr
      | ok payload =>
          rw [hp] at hr
          cases hex : (blockAt tok (k + 1)).externalSignature with
          | none =>
              rw [hex] at hr
              by_cases hv : S.verifyFn (blockAt tok k).nextKey.algorithm (blockAt tok k).nextKey.bytes
                  payload (blockAt tok (k + 1)).signature = true
              · simp only [hv, ↓reduceIte, bind, Except.bind] at hr
                exact ih (k + 1) (by omega) res hr
              · simp only [hv, bind, Except.bind] at hr; cases hr
          | some ext =>
              rw [hex] at hr
              by_cases hev : S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
                  (Payload.externalPayloadV1 (blockAt tok (k + 1)).block (blockAt tok k).signature) ext.signature = true
              · by_cases hv : S.verifyFn (blockAt tok k).nextKey.algorithm (blockAt tok k).nextKey.bytes
                    payload (blockAt tok (k + 1)).signature = true
                · simp only [hev, hv, ↓reduceIte, bind, Except.bind] at hr
                  exact ih (k + 1) (by omega) res hr
                · simp only [hev, hv, ↓reduceIte, bind, Except.bind] at hr; cases hr
              · simp only [hev, bind, Except.bind] at hr; cases hr

private lemma verifyLoop_iff {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : RawToken) :
    ∀ (m k : Nat), k + m = tok.blocks.size →
      ((forIn (List.range' k m 1)
        ((blockAt tok k).nextKey, (blockAt tok k).signature, blockAt tok k)
        (verifyBlockStepFn S tok) =
        .ok (tok.lastBlock.nextKey, tok.lastBlock.signature, tok.lastBlock)) ↔
       ((∀ j, k < j → j ≤ tok.blocks.size →
           ∃ msg, blockPayloadAt tok j = .ok msg ∧
             S.verifyFn (blockKey rootPk tok j).algorithm (blockKey rootPk tok j).bytes
               msg (blockAt tok j).signature = true) ∧
        (∀ j, k < j → j ≤ tok.blocks.size → ∀ ext, (blockAt tok j).externalSignature = some ext →
           ∃ ps, prevSigAt tok j = some ps ∧
             S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
               (Payload.externalPayloadV1 (blockAt tok j).block ps) ext.signature = true))) := by
  intro m
  induction m with
  | zero =>
      intro k hkm
      have hk : k = tok.blocks.size := by omega
      subst hk
      simp [List.range', lastBlock_eq_blockAt]
      exact ⟨fun j hj1 hj2 => absurd hj1 (Nat.not_lt_of_ge hj2),
             fun j hj1 hj2 => absurd hj1 (Nat.not_lt_of_ge hj2)⟩
  | succ m ih =>
      intro k hkm
      have hkm' : (k + 1) + m = tok.blocks.size := by omega
      rw [List.range'_succ, List.forIn_cons]
      dsimp only [verifyBlockStepFn]
      have hkey : blockKey rootPk tok (k + 1) = (blockAt tok k).nextKey := blockKey_succ rootPk tok k
      have hprev : prevSigAt tok (k + 1) = some (blockAt tok k).signature := prevSigAt_succ tok k
      have hpay : blockPayloadAt tok (k + 1) =
          Payload.blockPayload (blockAt tok (k + 1)).version (blockAt tok (k + 1)).block
            (blockAt tok (k + 1)).nextKey (some (blockAt tok k).signature)
            ((blockAt tok (k + 1)).externalSignature.map (·.signature)) := by
        simp [blockPayloadAt, hprev]
      cases hp : Payload.blockPayload (blockAt tok (k + 1)).version (blockAt tok (k + 1)).block
          (blockAt tok (k + 1)).nextKey (some (blockAt tok k).signature)
          ((blockAt tok (k + 1)).externalSignature.map (·.signature)) with
      | error e =>
          simp only [bind, Except.bind]
          constructor
          · intro h; cases h
          · rintro ⟨hB, _⟩
            obtain ⟨msg, hmsg, _⟩ := hB (k + 1) (Nat.lt_succ_self k) (by omega)
            rw [hpay, hp] at hmsg; cases hmsg
      | ok payload =>
          have ihk := ih (k + 1) hkm'
          cases hext : (blockAt tok (k + 1)).externalSignature with
          | none =>
              by_cases hv : S.verifyFn (blockAt tok k).nextKey.algorithm (blockAt tok k).nextKey.bytes
                  payload (blockAt tok (k + 1)).signature = true
              · simp only [hv, ↓reduceIte, bind, Except.bind]
                rw [ihk]
                constructor
                · rintro ⟨hB, hE⟩
                  refine ⟨fun j hj1 hj2 => ?_, fun j hj1 hj2 ext hext' => ?_⟩
                  · by_cases hjk : j = k + 1
                    · subst hjk
                      exact ⟨payload, by rw [hpay, hp], by rw [hkey]; exact hv⟩
                    · exact hB j (by omega) hj2
                  · by_cases hjk : j = k + 1
                    · subst hjk; rw [hext] at hext'; cases hext'
                    · exact hE j (by omega) hj2 ext hext'
                · rintro ⟨hB, hE⟩
                  exact ⟨fun j hj1 hj2 => hB j (by omega) hj2,
                         fun j hj1 hj2 ext hext' => hE j (by omega) hj2 ext hext'⟩
              · simp only [hv, bind, Except.bind]
                constructor
                · intro h; cases h
                · rintro ⟨hB, _⟩
                  obtain ⟨msg, hmsg, hv'⟩ := hB (k + 1) (Nat.lt_succ_self k) (by omega)
                  rw [hpay, hp] at hmsg; cases hmsg
                  rw [hkey] at hv'
                  exact absurd hv' hv
          | some ext =>
              by_cases hev : S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
                  (Payload.externalPayloadV1 (blockAt tok (k + 1)).block (blockAt tok k).signature) ext.signature = true
              · by_cases hv : S.verifyFn (blockAt tok k).nextKey.algorithm (blockAt tok k).nextKey.bytes
                    payload (blockAt tok (k + 1)).signature = true
                · simp only [hev, hv, ↓reduceIte, bind, Except.bind]
                  rw [ihk]
                  constructor
                  · rintro ⟨hB, hE⟩
                    refine ⟨fun j hj1 hj2 => ?_, fun j hj1 hj2 ext' hext' => ?_⟩
                    · by_cases hjk : j = k + 1
                      · subst hjk
                        exact ⟨payload, by rw [hpay, hp], by rw [hkey]; exact hv⟩
                      · exact hB j (by omega) hj2
                    · by_cases hjk : j = k + 1
                      · subst hjk
                        rw [hext] at hext'; cases hext'
                        exact ⟨(blockAt tok k).signature, hprev, hev⟩
                      · exact hE j (by omega) hj2 ext' hext'
                  · rintro ⟨hB, hE⟩
                    exact ⟨fun j hj1 hj2 => hB j (by omega) hj2,
                           fun j hj1 hj2 ext' hext' => hE j (by omega) hj2 ext' hext'⟩
                · simp only [hev, hv, ↓reduceIte, bind, Except.bind]
                  constructor
                  · intro h; cases h
                  · rintro ⟨hB, _⟩
                    obtain ⟨msg, hmsg, hv'⟩ := hB (k + 1) (Nat.lt_succ_self k) (by omega)
                    rw [hpay, hp] at hmsg; cases hmsg
                    rw [hkey] at hv'
                    exact absurd hv' hv
              · simp only [hev, bind, Except.bind]
                constructor
                · intro h; cases h
                · rintro ⟨_, hE⟩
                  obtain ⟨ps, hps, hev'⟩ := hE (k + 1) (Nat.lt_succ_self k) (by omega) ext hext
                  rw [hprev] at hps; cases hps
                  exact absurd hev' hev

private lemma list_forIn'_eq_forIn {α β : Type} {m : Type → Type} [Monad m]
    (l : List α) (init : β)
    (f : (a : α) → a ∈ l → β → m (ForInStep β)) (g : α → β → m (ForInStep β))
    (hfg : ∀ a (ha : a ∈ l) b, f a ha b = g a b) :
    forIn' l init f = forIn l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.forIn'_cons, List.forIn_cons]
      rw [hfg x (List.mem_cons_self ..) init]
      congr 1; funext step
      cases step with
      | done b => rfl
      | yield b => exact ih b _ (fun a ha b => hfg a (List.mem_cons_of_mem x ha) b)

/-- Exact characterization of `Biscuit.Crypto.verifyChain` on any `DeterministicSuite`. -/
theorem verifyChain_ok_iff {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : RawToken) (allowSealed : Bool := true) :
    verifyChain S.toSignatureSuite rootPk tok allowSealed = .ok () ↔
      ChainValid S rootPk tok allowSealed := by
  unfold verifyChain ChainValid
  simp only [DeterministicSuite.toSignatureSuite]
  by_cases hseal : (!allowSealed && tok.isSealed) = true
  · simp only [hseal, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    have h1 : allowSealed = false ∧ tok.isSealed = true := by
      cases allowSealed <;> cases hts : tok.isSealed <;> simp_all
    constructor
    · intro h; cases h
    · rintro ⟨hA, _⟩; cases hA with | inl h => simp [h1.1] at h | inr h => simp [h1.2] at h
  · have hsealOk : allowSealed = true ∨ tok.isSealed = false := by
      cases allowSealed <;> cases hts : tok.isSealed <;> simp_all
    simp only [hseal]
    have hauthPay : blockPayloadAt tok 0 =
        Payload.blockPayload tok.authority.version tok.authority.block tok.authority.nextKey
          none (tok.authority.externalSignature.map (·.signature)) := rfl
    cases hp0 : Payload.blockPayload tok.authority.version tok.authority.block tok.authority.nextKey
        none (tok.authority.externalSignature.map (·.signature)) with
    | error e =>
        simp only [bind, Except.bind]
        constructor
        · intro h; cases h
        · rintro ⟨_, hB, _⟩
          obtain ⟨msg, hmsg, _⟩ := hB 0 (Nat.zero_le _)
          rw [hauthPay, hp0] at hmsg; cases hmsg
    | ok authPayload =>
        by_cases hv0 : S.verifyFn rootPk.algorithm rootPk.bytes authPayload tok.authority.signature = true
        · simp only [bind, Except.bind, hv0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
          have hrange_eq : ([:tok.blocks.size] : Std.Legacy.Range).start = 0 ∧
              ([:tok.blocks.size] : Std.Legacy.Range).size = tok.blocks.size ∧
              ([:tok.blocks.size] : Std.Legacy.Range).step = 1 := by
            simp [Std.Legacy.Range.size]
          simp only [hrange_eq.2.1]
          rw [list_forIn'_eq_forIn _ _ _ (verifyBlockStepFn S tok) (fun i hi s => by
            have hi_lt : i < tok.blocks.size := by rw [List.mem_range'_1] at hi; omega
            dsimp only [verifyBlockStepFn]
            rw [blockAt_succ_of_lt tok hi_lt]
            cases hp : Payload.blockPayload tok.blocks[i].version tok.blocks[i].block
                tok.blocks[i].nextKey (some s.2.1)
                (tok.blocks[i].externalSignature.map (·.signature)) with
            | error e => simp
            | ok payload =>
                cases hex : tok.blocks[i].externalSignature with
                | none =>
                    cases hv : S.verifyFn s.1.algorithm s.1.bytes payload tok.blocks[i].signature <;>
                      simp [hv, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
                | some ext =>
                    cases hev : S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
                        (Payload.externalPayloadV1 tok.blocks[i].block s.2.1) ext.signature <;>
                    cases hv : S.verifyFn s.1.algorithm s.1.bytes payload tok.blocks[i].signature <;>
                      simp [hev, hv, pure, Except.pure, throw, throwThe, MonadExceptOf.throw])]
          have hloop := verifyLoop_iff S rootPk tok tok.blocks.size 0 (Nat.zero_add _)
          simp only [blockAt] at hloop
          constructor
          · intro hok
            cases hfor : forIn (List.range' 0 tok.blocks.size 1)
                (tok.authority.nextKey, tok.authority.signature, tok.authority)
                (verifyBlockStepFn S tok) with
            | error e => simp only [hfor] at hok; cases hok
            | ok st =>
                simp only [hfor] at hok
                have hst := verifyLoop_res_eq S tok tok.blocks.size 0 (Nat.zero_add _) st hfor
                subst hst
                obtain ⟨hB, hE⟩ := hloop.mp hfor
                refine ⟨hsealOk, fun i hi => ?_, fun i hi1 hi2 ext hext => hE i (by omega) hi2 ext hext, ?_⟩
                · cases i with
                  | zero => exact ⟨authPayload, by rw [hauthPay, hp0], hv0⟩
                  | succ k => exact hB (k + 1) (Nat.succ_pos k) hi
                · cases hpr : tok.proof with
                  | nextSecret skBytes =>
                      simp only [hpr, bne, Bool.not_eq_true'] at hok
                      split at hok
                      · cases hok
                      · rename_i hneq
                        have hbeq : ((⟨tok.lastBlock.nextKey.algorithm,
                            S.publicOfSk tok.lastBlock.nextKey.algorithm skBytes⟩ : PublicKey) ==
                            tok.lastBlock.nextKey) = true := by
                          cases h : ((⟨tok.lastBlock.nextKey.algorithm,
                            S.publicOfSk tok.lastBlock.nextKey.algorithm skBytes⟩ : PublicKey) ==
                            tok.lastBlock.nextKey) <;> simp_all
                        exact (publicKey_beq_eq_true_iff _ _).mp hbeq
                  | finalSignature finalSig =>
                      simp only [hpr] at hok
                      split at hok
                      · cases hok
                      · cases h : S.verifyFn tok.lastBlock.nextKey.algorithm tok.lastBlock.nextKey.bytes
                            (Payload.sealPayload tok.lastBlock.block tok.lastBlock.nextKey tok.lastBlock.signature)
                            finalSig <;> simp_all
          · rintro ⟨_, hB, hE, hProof⟩
            have hfor : forIn (List.range' 0 tok.blocks.size 1)
                (tok.authority.nextKey, tok.authority.signature, tok.authority)
                (verifyBlockStepFn S tok) =
                .ok (tok.lastBlock.nextKey, tok.lastBlock.signature, tok.lastBlock) :=
              hloop.mpr ⟨fun j hj1 hj2 => hB j hj2, fun j hj1 hj2 => hE j hj1 hj2⟩
            rw [hfor]
            cases hpr : tok.proof with
            | nextSecret skBytes =>
                rw [hpr] at hProof
                have hbeq : ((⟨tok.lastBlock.nextKey.algorithm,
                    S.publicOfSk tok.lastBlock.nextKey.algorithm skBytes⟩ : PublicKey) ==
                    tok.lastBlock.nextKey) = true := (publicKey_beq_eq_true_iff _ _).mpr hProof
                simp [bne, hbeq]
            | finalSignature finalSig =>
                rw [hpr] at hProof
                simp [hProof]
        · have hv0f : S.verifyFn rootPk.algorithm rootPk.bytes authPayload tok.authority.signature = false :=
            Bool.eq_false_iff.mpr hv0
          simp only [bind, Except.bind, hv0f, Bool.not_false, ↓reduceIte, throw, throwThe,
            MonadExceptOf.throw]
          constructor
          · intro h; cases h
          · rintro ⟨_, hB, _⟩
            obtain ⟨msg, hmsg, hv'⟩ := hB 0 (Nat.zero_le _)
            rw [hauthPay, hp0] at hmsg; cases hmsg
            exact absurd hv' hv0

/-! ## 4. Chain Completeness from `SignatureAlg.PerfectlyComplete` -/

/-- Under `ProbCompRuntime.probComp`, `SignatureAlg.PerfectlyComplete` implies deterministic
    verification succeeds on every `(pk, sk)` and `σ` in the support of `keygen`/`sign`. -/
lemma verifyFn_eq_true_of_perfectlyComplete
    (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (hComp : (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    {pk sk : ByteArray} (hkp : (pk, sk) ∈ support (S.algOf alg).keygen)
    (msg : ByteArray) {σ : ByteArray} (hσ : σ ∈ support ((S.algOf alg).sign pk sk msg)) :
    S.verifyFn alg pk msg σ = true := by
  let comp : ProbComp Bool := do
    let (pk, sk) ← (S.algOf alg).keygen
    let σ ← (S.algOf alg).sign pk sk msg
    pure (S.verifyFn alg pk msg σ)
  have h1 : 𝒟[comp] {true} = 1 := by
    simpa [comp, ProbCompRuntime.probComp_evalDist, S.verify_eq] using hComp msg
  have hpr : Pr{let b ← comp}[b = true] = 1 := by
    simpa [prEvent_eq_evalDist_of_discrete] using h1
  have hall := (OracleComp.prEvent_eq_one_iff comp (· = true)).mp hpr
  have hmem : S.verifyFn alg pk msg σ ∈ support comp := by
    unfold comp
    rw [mem_support_bind_iff]
    refine ⟨(pk, sk), hkp, ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨σ, hσ, by simp⟩
  exact hall _ hmem

/-- Token construction step for inductive completeness. -/
inductive ChainOp where
  | append (blockData : ByteArray) (nextAlg : Algorithm) (sigVersion : UInt32)
  | appendThirdParty (blockData : ByteArray) (extAlg : Algorithm) (nextAlg : Algorithm)

/-- Signature version well-formedness for a `ChainOp` (`0` or `1` for regular blocks). -/
def ChainOp.validVersion : ChainOp → Prop
  | .append _ _ v           => v = 0 ∨ v = 1
  | .appendThirdParty _ _ _ => True

private def applyChainOp (S : DeterministicSuite unifSpec)
    (tok : RawToken) : ChainOp → ProbComp (Except CryptoError RawToken)
  | .append data nextAlg ver =>
      appendBlock S.toSignatureSuite tok data nextAlg ver
  | .appendThirdParty data extAlg nextAlg => do
      let (extPk, extSk) ← (S.algOf extAlg).keygen
      ExceptT.run do
        let req ← ExceptT.mk (pure (createThirdPartyRequest tok))
        let tp ← ExceptT.mk (createThirdPartyBlock S.toSignatureSuite req ⟨extAlg, extSk⟩ data)
        ExceptT.mk (appendThirdPartyBlock S.toSignatureSuite tok tp (some ⟨extAlg, extPk⟩) nextAlg)

private def applyChainOps (S : DeterministicSuite unifSpec)
    (tok : RawToken) : List ChainOp → ProbComp (Except CryptoError RawToken)
  | [] => pure (.ok tok)
  | op :: ops => do
      match ← applyChainOp S tok op with
      | .ok tok' => applyChainOps S tok' ops
      | .error e => pure (.error e)

/-- Build a token in `ProbComp` via the real `createAuthority`, `appendBlock`,
    `createThirdPartyRequest`, `createThirdPartyBlock`, `appendThirdPartyBlock`, and `seal`. -/
def buildToken (S : DeterministicSuite unifSpec) (rootSk : SecretKey)
    (authData : ByteArray) (authNextAlg : Algorithm) (authVer : UInt32)
    (ops : List ChainOp) (doSeal : Bool) : ProbComp (Except CryptoError RawToken) := do
  match ← createAuthority S.toSignatureSuite rootSk authData authNextAlg authVer with
  | .error e => pure (.error e)
  | .ok tok0 =>
      match ← applyChainOps S tok0 ops with
      | .error e => pure (.error e)
      | .ok tok =>
          if doSeal then Biscuit.Crypto.seal S.toSignatureSuite tok else pure (.ok tok)

private def HonestUnsealed (S : DeterministicSuite unifSpec) (rootPk : PublicKey) (tok : RawToken) : Prop :=
  ChainValid S rootPk tok true ∧
  tok.lastBlock.signature.isEmpty = false ∧
  ∃ skLast, tok.proof = .nextSecret skLast ∧
    (tok.lastBlock.nextKey.bytes, skLast) ∈ support (S.algOf tok.lastBlock.nextKey.algorithm).keygen

private lemma appendBlock_def_eq {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : RawToken) (blockData : ByteArray) (nextAlg : Algorithm) (sigVersion : UInt32) :
    appendBlock suite tok blockData nextAlg sigVersion =
      ExceptT.run (do
        let skBytes ← match tok.proof with
          | .nextSecret s     => pure s
          | .finalSignature _ => throw (.backendError "cannot append to a sealed token")
        let last := tok.lastBlock
        let curSk : SecretKey := { algorithm := last.nextKey.algorithm, bytes := skBytes }
        let nextKp ← ExceptT.mk (suite.keygen nextAlg)
        let payload ← ExceptT.mk (pure (Payload.blockPayload sigVersion blockData nextKp.publicKey
          (some last.signature) none))
        let sig ← ExceptT.mk (suite.sign curSk payload)
        pure {
          tok with
          blocks := tok.blocks.push {
            block := blockData, nextKey := nextKp.publicKey, signature := sig,
            externalSignature := none, version := sigVersion
          }
          proof := .nextSecret nextKp.secretKey.bytes
        }) := rfl

private lemma appendThirdPartyBlock_def_eq {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : RawToken) (contents : ThirdPartyBlockContents)
    (expectedExternalPk : Option PublicKey) (nextAlg : Algorithm) :
    appendThirdPartyBlock suite tok contents expectedExternalPk nextAlg =
      ExceptT.run (do
        if tok.isSealed then
          throw (.backendError "cannot append to a sealed token")
        let ext := contents.externalSignature
        if let some expectedPk := expectedExternalPk then
          if ext.publicKey != expectedPk then
            throw .keyPairMismatch
        let extPayload := Payload.externalPayloadV1 contents.payload tok.lastBlock.signature
        let extOk ← ExceptT.mk (pure (suite.verify ext.publicKey extPayload ext.signature))
        if !extOk then
          throw (.invalidExternalSignature (tok.blocks.size + 1))
        ExceptT.mk (ExceptT.run (do
          let skBytes ← match tok.proof with
            | .nextSecret s     => pure s
            | .finalSignature _ => throw (.backendError "cannot append to a sealed token")
          let last := tok.lastBlock
          let curSk : SecretKey := { algorithm := last.nextKey.algorithm, bytes := skBytes }
          let nextKp ← ExceptT.mk (suite.keygen nextAlg)
          let payload ← ExceptT.mk (pure (Payload.blockPayload 1 contents.payload nextKp.publicKey
            (some last.signature) (some ext.signature)))
          let sig ← ExceptT.mk (suite.sign curSk payload)
          pure {
            tok with
            blocks := tok.blocks.push {
              block := contents.payload, nextKey := nextKp.publicKey, signature := sig,
              externalSignature := some ext, version := 1
            }
            proof := .nextSecret nextKp.secretKey.bytes
          }))) := rfl

private lemma push_preserves_chainValid {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) {rootPk : PublicKey} {tok : RawToken}
    (hValid : ChainValid S rootPk tok true)
    (newBlk : SignedBlock) (nextSk : ByteArray)
    (hNewBlock : ∃ msg,
      Payload.blockPayload newBlk.version newBlk.block newBlk.nextKey
        (some tok.lastBlock.signature) (newBlk.externalSignature.map (·.signature)) = .ok msg ∧
      S.verifyFn tok.lastBlock.nextKey.algorithm tok.lastBlock.nextKey.bytes msg newBlk.signature = true)
    (hNewExt : ∀ ext, newBlk.externalSignature = some ext →
      S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
        (Payload.externalPayloadV1 newBlk.block tok.lastBlock.signature) ext.signature = true)
    (hNewSk : (⟨newBlk.nextKey.algorithm, S.publicOfSk newBlk.nextKey.algorithm nextSk⟩ : PublicKey) = newBlk.nextKey) :
    ChainValid S rootPk { tok with blocks := tok.blocks.push newBlk, proof := .nextSecret nextSk } true := by
  obtain ⟨_, hB, hE, _⟩ := hValid
  let tok' : RawToken := { tok with blocks := tok.blocks.push newBlk, proof := .nextSecret nextSk }
  have hblk_old : ∀ i ≤ tok.blocks.size, blockAt tok' i = blockAt tok i := by
    intro i hi; cases i with
    | zero => rfl
    | succ k =>
        have hk : k < tok.blocks.size := by omega
        simp only [tok', blockAt]
        rw [Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
  have hkey_old : ∀ i ≤ tok.blocks.size, blockKey rootPk tok' i = blockKey rootPk tok i := by
    intro i hi; cases i with
    | zero => rfl
    | succ k => rw [blockKey_succ, blockKey_succ, hblk_old k (Nat.le_of_succ_le hi)]
  have hprev_old : ∀ i ≤ tok.blocks.size, prevSigAt tok' i = prevSigAt tok i := by
    intro i hi; cases i with
    | zero => rfl
    | succ k => rw [prevSigAt_succ, prevSigAt_succ, hblk_old k (Nat.le_of_succ_le hi)]
  have hpay_old : ∀ i ≤ tok.blocks.size, blockPayloadAt tok' i = blockPayloadAt tok i := by
    intro i hi; simp [blockPayloadAt, hblk_old i hi, hprev_old i hi]
  have hblk_new : blockAt tok' (tok.blocks.size + 1) = newBlk := by simp [tok', blockAt]
  have hlast_new : tok'.lastBlock = newBlk := by rw [lastBlock_eq_blockAt]; simp [tok', hblk_new]
  refine ⟨Or.inl rfl, fun i hi => ?_, fun i hi1 hi2 ext hext => ?_, ?_⟩
  · simp only [Array.size_push] at hi
    by_cases hlt : i ≤ tok.blocks.size
    · rw [hpay_old i hlt, hkey_old i hlt, hblk_old i hlt]; exact hB i hlt
    · have heq : i = tok.blocks.size + 1 := by omega
      subst heq
      obtain ⟨msg, hmsg, hv⟩ := hNewBlock
      have hprev_new : prevSigAt tok' (tok.blocks.size + 1) = some tok.lastBlock.signature := by
        rw [prevSigAt_succ, hblk_old _ (Nat.le_refl _), ← lastBlock_eq_blockAt]
      rw [blockKey_succ, hblk_old _ (Nat.le_refl _), ← lastBlock_eq_blockAt, hblk_new]
      exact ⟨msg, by dsimp only [blockPayloadAt]; rw [hblk_new, hprev_new]; exact hmsg, hv⟩
  · simp only [Array.size_push] at hi2
    by_cases hlt : i ≤ tok.blocks.size
    · rw [hblk_old i hlt] at hext ⊢; rw [hprev_old i hlt]; exact hE i hi1 hlt ext hext
    · have heq : i = tok.blocks.size + 1 := by omega
      subst heq; rw [hblk_new] at hext ⊢
      refine ⟨tok.lastBlock.signature, ?_, hNewExt ext hext⟩
      rw [prevSigAt_succ, hblk_old _ (Nat.le_refl _), ← lastBlock_eq_blockAt]
  · change (⟨tok'.lastBlock.nextKey.algorithm, S.publicOfSk tok'.lastBlock.nextKey.algorithm nextSk⟩ : PublicKey) =
      tok'.lastBlock.nextKey
    rw [hlast_new]
    exact hNewSk

private lemma createAuthority_honest
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authData : ByteArray) (nextAlg : Algorithm) {authVer : UInt32}
    (hver : authVer = 0 ∨ authVer = 1)
    {res : Except CryptoError RawToken}
    (hres : res ∈ support (createAuthority S.toSignatureSuite ⟨rootAlg, rootSkBytes⟩ authData nextAlg authVer)) :
    ∃ tok, res = .ok tok ∧ HonestUnsealed S ⟨rootAlg, rootPkBytes⟩ tok := by
  unfold createAuthority at hres
  simp only [DeterministicSuite.toSignatureSuite, ExceptT.run_bind, ExceptT.run_pure,
    ExceptT.run_mk, bind_assoc, pure_bind] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨⟨nextPk, nextSk⟩, hnext, hres⟩ := hres
  have hpay : ∃ msg, Payload.blockPayload authVer authData ⟨nextAlg, nextPk⟩ none none = .ok msg := by
    cases hver with | inl h0 => subst h0; exact ⟨_, rfl⟩ | inr h1 => subst h1; exact ⟨_, rfl⟩
  obtain ⟨msg, hmsg⟩ := hpay
  simp only [hmsg] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨sig, hsig, hres⟩ := hres
  simp only [support_pure, Set.mem_singleton_iff] at hres
  subst hres
  have hrootPk : S.publicOfSk rootAlg rootSkBytes = rootPkBytes := S.keygen_pk rootAlg _ hroot
  rw [hrootPk] at hsig
  have hv := verifyFn_eq_true_of_perfectlyComplete S rootAlg (hComp rootAlg) hroot msg hsig
  refine ⟨_, rfl, ⟨Or.inl rfl, fun i hi => ?_, fun i hi1 hi2 => by simp at hi2; omega, ?_⟩,
    hNonEmpty _ _ _ _ _ hsig, nextSk, rfl, hnext⟩
  · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0; exact ⟨msg, hmsg, hv⟩
  · simp [RawToken.lastBlock, S.keygen_pk nextAlg _ hnext]

private lemma applyChainOp_honest
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok : RawToken} (htok : HonestUnsealed S rootPk tok)
    {op : ChainOp} (hop : op.validVersion)
    {res : Except CryptoError RawToken}
    (hres : res ∈ support (applyChainOp S tok op)) :
    ∃ tok', res = .ok tok' ∧ HonestUnsealed S rootPk tok' := by
  obtain ⟨hValid, hneSig, skLast, hproof, hkpLast⟩ := htok
  have hlastPk : S.publicOfSk tok.lastBlock.nextKey.algorithm skLast = tok.lastBlock.nextKey.bytes :=
    S.keygen_pk tok.lastBlock.nextKey.algorithm _ hkpLast
  cases op with
  | append data nextAlg ver =>
      simp only [applyChainOp, appendBlock_def_eq, hproof, DeterministicSuite.toSignatureSuite,
        ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, bind_assoc, pure_bind] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨⟨nextPk, nextSk⟩, hnext, hres⟩ := hres
      have hpay : ∃ msg, Payload.blockPayload ver data ⟨nextAlg, nextPk⟩ (some tok.lastBlock.signature) none = .ok msg := by
        cases hop with | inl h0 => subst h0; exact ⟨_, rfl⟩ | inr h1 => subst h1; exact ⟨_, rfl⟩
      obtain ⟨msg, hmsg⟩ := hpay
      simp only [hmsg] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨sig, hsig, hres⟩ := hres
      simp only [support_pure, Set.mem_singleton_iff] at hres
      subst hres
      rw [hlastPk] at hsig
      have hv := verifyFn_eq_true_of_perfectlyComplete S tok.lastBlock.nextKey.algorithm
        (hComp tok.lastBlock.nextKey.algorithm) hkpLast msg hsig
      let newBlk : SignedBlock := {
        block := data, nextKey := ⟨nextAlg, nextPk⟩, signature := sig, externalSignature := none, version := ver
      }
      have hlast' : ({ tok with blocks := tok.blocks.push newBlk, proof := .nextSecret nextSk } : RawToken).lastBlock = newBlk := by
        rw [lastBlock_eq_blockAt]; simp [blockAt]
      refine ⟨_, rfl, push_preserves_chainValid S hValid newBlk nextSk ⟨msg, hmsg, hv⟩
        (fun _ hc => by cases hc) (by simp [newBlk, S.keygen_pk nextAlg _ hnext]),
        by simpa [hlast', newBlk] using hNonEmpty _ _ _ _ _ hsig,
        nextSk, rfl, by simpa [hlast', newBlk] using hnext⟩
  | appendThirdParty data extAlg nextAlg =>
      have hnotSealed : tok.isSealed = false := by simp [RawToken.isSealed, hproof]
      have hreq : createThirdPartyRequest tok = .ok { previousSignature := tok.lastBlock.signature } := by
        simp [createThirdPartyRequest, hnotSealed]
      simp only [applyChainOp] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨⟨extPk, extSk⟩, hextKp, hres⟩ := hres
      have hextPkEq : S.publicOfSk extAlg extSk = extPk := S.keygen_pk extAlg _ hextKp
      simp only [createThirdPartyBlock, appendThirdPartyBlock_def_eq,
        hreq, hnotSealed, hproof, hneSig, hextPkEq, Bool.false_eq_true, ↓reduceIte,
        DeterministicSuite.toSignatureSuite, ExceptT.run_bind, ExceptT.run_pure,
        ExceptT.run_mk, bind_assoc, pure_bind] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨extSig, hextSig, hres⟩ := hres
      have hextVer := verifyFn_eq_true_of_perfectlyComplete S extAlg (hComp extAlg) hextKp
        (Payload.externalPayloadV1 data tok.lastBlock.signature) hextSig
      have hpkBeq : ((⟨extAlg, extPk⟩ : PublicKey) == ⟨extAlg, extPk⟩) = true :=
        (publicKey_beq_eq_true_iff _ _).mpr rfl
      simp only [bne, hpkBeq, hextVer, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ExceptT.run_bind, ExceptT.run_mk, pure_bind] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨⟨nextPk, nextSk⟩, hnext, hres⟩ := hres
      have hmsg : Payload.blockPayload 1 data ⟨nextAlg, nextPk⟩ (some tok.lastBlock.signature) (some extSig) =
          .ok (Payload.blockPayloadV1 data ⟨nextAlg, nextPk⟩ (some tok.lastBlock.signature) (some extSig)) := rfl
      simp only [hmsg] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨sig, hsig, hres⟩ := hres
      simp only [support_pure, Set.mem_singleton_iff] at hres
      subst hres
      rw [hlastPk] at hsig
      have hv := verifyFn_eq_true_of_perfectlyComplete S tok.lastBlock.nextKey.algorithm
        (hComp tok.lastBlock.nextKey.algorithm) hkpLast _ hsig
      let ext : ExternalSignature := { signature := extSig, publicKey := ⟨extAlg, extPk⟩ }
      let newBlk : SignedBlock := {
        block := data, nextKey := ⟨nextAlg, nextPk⟩, signature := sig, externalSignature := some ext, version := 1
      }
      let tok' : RawToken := { tok with blocks := tok.blocks.push newBlk, proof := .nextSecret nextSk }
      have hlast' : tok'.lastBlock = newBlk := by
        rw [lastBlock_eq_blockAt]; simp [tok', blockAt]
      refine ⟨tok', rfl, push_preserves_chainValid S hValid newBlk nextSk ⟨_, hmsg, hv⟩
        (fun ext' hc => by cases hc; exact hextVer)
        (by simp [newBlk, S.keygen_pk nextAlg _ hnext]),
        by simpa [hlast', newBlk] using hNonEmpty _ _ _ _ _ hsig,
        nextSk, rfl, by simpa [hlast', newBlk] using hnext⟩

private lemma applyChainOps_honest
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {ops : List ChainOp} (hops : ∀ op ∈ ops, op.validVersion) :
    ∀ {tok : RawToken}, HonestUnsealed S rootPk tok →
    ∀ {res : Except CryptoError RawToken}, res ∈ support (applyChainOps S tok ops) →
    ∃ tok', res = .ok tok' ∧ HonestUnsealed S rootPk tok' := by
  induction ops with
  | nil =>
      intro tok htok res hres
      simp only [applyChainOps, support_pure, Set.mem_singleton_iff] at hres
      exact ⟨tok, hres, htok⟩
  | cons op ops ih =>
      intro tok htok res hres
      simp only [applyChainOps, mem_support_bind_iff] at hres
      obtain ⟨r₁, hr₁, hr₂⟩ := hres
      obtain ⟨tok₁, rfl, htok₁⟩ :=
        applyChainOp_honest S hComp hNonEmpty htok (hops op (List.mem_cons_self ..)) hr₁
      exact ih (fun o ho => hops o (List.mem_cons_of_mem op ho)) htok₁ hr₂

private lemma seal_honest
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    {rootPk : PublicKey} {tok : RawToken} (htok : HonestUnsealed S rootPk tok)
    {res : Except CryptoError RawToken}
    (hres : res ∈ support (Biscuit.Crypto.seal S.toSignatureSuite tok)) :
    ∃ tok', res = .ok tok' ∧ ChainValid S rootPk tok' true := by
  obtain ⟨⟨_, hB, hE, _⟩, _, skLast, hproof, hkpLast⟩ := htok
  unfold Biscuit.Crypto.seal at hres
  simp only [hproof, DeterministicSuite.toSignatureSuite, ExceptT.run_bind, ExceptT.run_pure,
    ExceptT.run_mk, bind_assoc, pure_bind] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨finalSig, hsig, hres⟩ := hres
  simp only [support_pure, Set.mem_singleton_iff] at hres
  subst hres
  rw [S.keygen_pk tok.lastBlock.nextKey.algorithm _ hkpLast] at hsig
  have hv := verifyFn_eq_true_of_perfectlyComplete S tok.lastBlock.nextKey.algorithm
    (hComp tok.lastBlock.nextKey.algorithm) hkpLast _ hsig
  exact ⟨_, rfl, Or.inl rfl, hB, hE, hv⟩

/-- **Chain Completeness**: any token built via `createAuthority` + arbitrary `appendBlock` /
    `appendThirdPartyBlock` operations + optional `seal` passes `verifyChain` with probability 1
    given `SignatureAlg.PerfectlyComplete`. -/
theorem chain_completeness
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    (rootAlg authNextAlg : Algorithm) (authData : ByteArray) (authVer : UInt32)
    (hAuthVer : authVer = 0 ∨ authVer = 1)
    (ops : List ChainOp) (hOps : ∀ op ∈ ops, op.validVersion) (doSeal : Bool) :
    ProbCompRuntime.probComp.evalDist (do
      let (rootPk, rootSk) ← (S.algOf rootAlg).keygen
      match ← buildToken S ⟨rootAlg, rootSk⟩ authData authNextAlg authVer ops doSeal with
      | .ok tok => pure (verifyChain S.toSignatureSuite ⟨rootAlg, rootPk⟩ tok |>.isOk)
      | .error _ => pure false) {true} = 1 := by
  let comp : ProbComp Bool := do
    let (rootPk, rootSk) ← (S.algOf rootAlg).keygen
    match ← buildToken S ⟨rootAlg, rootSk⟩ authData authNextAlg authVer ops doSeal with
    | .ok tok => pure (verifyChain S.toSignatureSuite ⟨rootAlg, rootPk⟩ tok |>.isOk)
    | .error _ => pure false
  have hpr : Pr{let b ← comp}[b = true] = 1 := by
    rw [OracleComp.prEvent_eq_one_iff]
    intro b hb
    unfold comp at hb
    rw [mem_support_bind_iff] at hb
    obtain ⟨⟨rootPk, rootSk⟩, hroot, hb⟩ := hb
    rw [mem_support_bind_iff] at hb
    obtain ⟨res, hres, hb⟩ := hb
    unfold buildToken at hres
    rw [mem_support_bind_iff] at hres
    obtain ⟨r0, hr0, hres⟩ := hres
    obtain ⟨tok0, rfl, htok0⟩ :=
      createAuthority_honest S hComp hNonEmpty hroot authData authNextAlg hAuthVer hr0
    rw [mem_support_bind_iff] at hres
    obtain ⟨r1, hr1, hres⟩ := hres
    obtain ⟨tok1, rfl, htok1⟩ := applyChainOps_honest S hComp hNonEmpty hOps htok0 hr1
    cases doSeal with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hres
        subst hres
        simp only [support_pure, Set.mem_singleton_iff] at hb
        subst hb
        rw [(verifyChain_ok_iff S ⟨rootAlg, rootPk⟩ tok1 true).mpr htok1.1]
        rfl
    | true =>
        simp only [↓reduceIte] at hres
        obtain ⟨tok2, rfl, hvalid2⟩ := seal_honest S hComp htok1 hres
        simp only [support_pure, Set.mem_singleton_iff] at hb
        subst hb
        rw [(verifyChain_ok_iff S ⟨rootAlg, rootPk⟩ tok2 true).mpr hvalid2]
        rfl
  rw [prEvent_eq_evalDist_of_discrete] at hpr
  simpa [comp, ProbCompRuntime.probComp_evalDist] using hpr

/-! ## Shared Reduction Helpers -/

section Reductions

open scoped Classical

private lemma evalDist_bind_pure_bool_le {α : Type} (joint : ProbComp α) (f g : α → Bool)
    (himp : ∀ x ∈ support joint, f x = true → g x = true) :
    𝒟[joint >>= fun x => pure (f x)] {true} ≤ 𝒟[joint >>= fun x => pure (g x)] {true} := by
  refine OracleComp.evalDist_bind_apply_mono_of_support joint _ _ (measurableSet_singleton true) ?_
  intro x hx
  cases hfx : f x with
  | false => simp
  | true => simp [himp x hx hfx]

private lemma wasQueried_singleton_eq_false {m₁ m₂ : ByteArray} {σ : ByteArray} (hne : m₁ ≠ m₂) :
    QueryLog.wasQueried ([⟨m₁, σ⟩] : QueryLog (ByteArray →ₒ ByteArray)) m₂ = false := by
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst]
  simp [hne.symm]

/-! ## 5. Seal Immutability (`seal_immutability`) -/

/-- Replace `prefixTok.lastBlock.nextKey` with `⟨alg, pk⟩` and set `proof := .finalSignature finalSig`. -/
def makeSealedPrefix (alg : Algorithm) (prefixTok : RawToken) (pk : ByteArray)
    (finalSig : Signature) : RawToken :=
  match h : prefixTok.blocks.size with
  | 0 =>
      { prefixTok with
        authority := { prefixTok.authority with nextKey := ⟨alg, pk⟩ }
        proof := .finalSignature finalSig }
  | k + 1 =>
      let last := prefixTok.blocks[k]'(by omega)
      { prefixTok with
        blocks := prefixTok.blocks.set k { last with nextKey := ⟨alg, pk⟩ } (by omega)
        proof := .finalSignature finalSig }

/-- Adversary attempting to extend a sealed token without knowing the final ephemeral secret key. -/
structure SealImmutabilityAdversary where
  main (sealedTok : RawToken) : ProbComp RawToken

/-- Winning condition for extending a sealed token with a v1 attenuation block under `pk`. -/
noncomputable def sealImmutabilityWin (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (pk : ByteArray) (tok' : RawToken) : Bool :=
  open Classical in
  decide (verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
    prefixTok.blocks.size < tok'.blocks.size ∧
    blockKey rootPk tok' (prefixTok.blocks.size + 1) = ⟨alg, pk⟩ ∧
    (blockAt tok' (prefixTok.blocks.size + 1)).version = 1)

/-- Seal immutability security experiment. -/
noncomputable def sealImmutabilityExperiment (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (adv : SealImmutabilityAdversary) : ProbComp Bool := do
  let (pk, sk) ← (S.algOf alg).keygen
  let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
  let finalSig ← (S.algOf alg).sign pk sk sealMsg
  let tok' ← adv.main (makeSealedPrefix alg prefixTok pk finalSig)
  pure (sealImmutabilityWin S alg rootPk prefixTok pk tok')

/-- Seal immutability advantage. -/
noncomputable def sealImmutabilityAdvantage (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (adv : SealImmutabilityAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (sealImmutabilityExperiment S alg rootPk prefixTok adv) {true}

/-- Explicit black-box EUF-CMA reduction for seal immutability: queries the signing oracle once on
    the seal payload, feeds the sealed token to `adv`, and extracts the appended v1 block signature. -/
def sealImmutabilityReduction (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (prefixTok : RawToken) (adv : SealImmutabilityAdversary) :
    SignatureAlg.UnforgeableAdversary (S.algOf alg) where
  main pk := do
    let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
    let finalSig ← signQuery sealMsg
    let tok' ← liftProb (adv.main (makeSealedPrefix alg prefixTok pk finalSig))
    let idx := prefixTok.blocks.size + 1
    let msg := match blockPayloadAt tok' idx with
      | .ok m => m
      | .error _ => ByteArray.empty
    pure (msg, (blockAt tok' idx).signature)

/-- **Seal Immutability**: extending a sealed token with a v1 attenuation block reduces directly to
    EUF-CMA under the sealing key `pk_n`, using `sealPayload_ne_blockPayloadV1` for freshness. -/
theorem seal_immutability
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (rootPk : PublicKey)
    (prefixTok : RawToken)
    (hproto : prefixTok.lastBlock.block.size = 0 ∨ prefixTok.lastBlock.block.get! 0 ≠ 0)
    (adv : SealImmutabilityAdversary) :
    sealImmutabilityAdvantage S alg rootPk prefixTok adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (sealImmutabilityReduction S alg prefixTok adv) := by
  let joint : ProbComp (ByteArray × ByteArray × Signature × RawToken) := do
    let (pk, sk) ← (S.algOf alg).keygen
    let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
    let finalSig ← (S.algOf alg).sign pk sk sealMsg
    let tok' ← adv.main (makeSealedPrefix alg prefixTok pk finalSig)
    pure (pk, sealMsg, finalSig, tok')
  let idx := prefixTok.blocks.size + 1
  let f : ByteArray × ByteArray × Signature × RawToken → Bool :=
    fun t => sealImmutabilityWin S alg rootPk prefixTok t.1 t.2.2.2
  let g : ByteArray × ByteArray × Signature × RawToken → Bool := fun t =>
    let msg := match blockPayloadAt t.2.2.2 idx with | .ok m => m | .error _ => ByteArray.empty
    !QueryLog.wasQueried ([⟨t.2.1, t.2.2.1⟩] : QueryLog (ByteArray →ₒ ByteArray)) msg &&
      S.verifyFn alg t.1 msg (blockAt t.2.2.2 idx).signature
  have hExp : sealImmutabilityExperiment S alg rootPk prefixTok adv =
      (joint >>= fun t => pure (f t)) := by
    simp [sealImmutabilityExperiment, joint, f]
  have hRed : SignatureAlg.unforgeableExperiment (sealImmutabilityReduction S alg prefixTok adv) =
      (joint >>= fun t => pure (g t)) := by
    unfold SignatureAlg.unforgeableExperiment sealImmutabilityReduction
    simp only [runWithSigningOracle_bind, runWithSigningOracle_signQuery,
      runWithSigningOracle_liftProb, runWithSigningOracle_pure, S.verify_eq,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.append_nil,
      joint, g, idx]
    convert rfl
  rw [sealImmutabilityAdvantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, hExp, hRed]
  refine evalDist_bind_pure_bool_le joint f g ?_
  rintro ⟨pk, sealMsg, finalSig, tok'⟩ hsupp hf
  have hwin : verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
      prefixTok.blocks.size < tok'.blocks.size ∧
      blockKey rootPk tok' idx = ⟨alg, pk⟩ ∧
      (blockAt tok' idx).version = 1 := by
    simpa [f, sealImmutabilityWin, idx] using hf
  obtain ⟨hver, hlt, hkey, hblkVer⟩ := hwin
  have hvalid := (verifyChain_ok_iff S rootPk tok' true).mp hver
  obtain ⟨msg, hmsg, hvf⟩ := hvalid.2.1 idx (by omega)
  have hsealEq : sealMsg = Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature := by
    unfold joint at hsupp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
    rcases hsupp with ⟨⟨pk', sk'⟩, _, finalSig', _, tok'', _, heq⟩
    cases heq; rfl
  have hmsgEq : msg = Payload.blockPayloadV1 (blockAt tok' idx).block (blockAt tok' idx).nextKey
      (prevSigAt tok' idx) ((blockAt tok' idx).externalSignature.map (·.signature)) := by
    dsimp only [blockPayloadAt] at hmsg
    rw [hblkVer] at hmsg
    have hps : prevSigAt tok' idx = some (blockAt tok' prefixTok.blocks.size).signature :=
      prevSigAt_succ tok' prefixTok.blocks.size
    rw [hps] at hmsg ⊢
    simp only [Payload.blockPayload, Option.isNone_some, Bool.false_and] at hmsg
    exact (Except.ok.inj hmsg).symm
  have hne : sealMsg ≠ msg := by
    rw [hsealEq, hmsgEq]
    exact sealPayload_ne_blockPayloadV1 _ _ _ _ _ _ _ hproto
  have hnotQ : QueryLog.wasQueried ([⟨sealMsg, finalSig⟩] : QueryLog (ByteArray →ₒ ByteArray)) msg = false :=
    wasQueried_singleton_eq_false hne
  rw [hkey] at hvf
  simp [g, hmsg, hnotQ, hvf]

/-! ## 6. Third-Party Non-Transplantability (`third_party_non_transplantable`) -/

/-- Interactive oracle issuing third-party external signatures over `(blockData, prevSig)`. -/
abbrev ThirdPartyOracleSpec : OracleSpec (ByteArray × Signature) := (ByteArray × Signature) →ₒ ByteArray

/-- Adversary with access to a third-party external-signature issuer oracle. -/
structure ThirdPartyAdversary where
  main (extPk : ByteArray) :
    OracleComp (unifSpec + ThirdPartyOracleSpec) (PublicKey × RawToken × Nat)

/-- External issuer oracle: signs `externalPayloadV1 d ps` under `(extPk, extSk)`. -/
def thirdPartyIssuerImpl (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (extPk extSk : ByteArray) : QueryImpl ThirdPartyOracleSpec ProbComp where
  toFun q := (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2)

/-- Translate each third-party query `(d, ps)` into a signing-oracle query `externalPayloadV1 d ps`. -/
def thirdPartyTranslateImpl :
    QueryImpl ThirdPartyOracleSpec (OracleComp (unifSpec + (ByteArray →ₒ ByteArray))) where
  toFun q := signQuery (Payload.externalPayloadV1 q.1 q.2)

private lemma runWithSigningOracle_translateThirdParty
    (S : DeterministicSuite unifSpec) (extAlg : Algorithm) (extPk extSk : ByteArray)
    {α : Type} (oa : OracleComp (unifSpec + ThirdPartyOracleSpec) α) :
    (S.algOf extAlg).runWithSigningOracle extPk extSk
      (simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl) oa) =
    (fun (res : α × QueryLog ThirdPartyOracleSpec) =>
      (res.1, res.2.map fun e => ⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩)) <$>
      OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp [runWithSigningOracle_pure, OracleComp.runWithLoggedOracle]
  | query_bind q k ih =>
      cases q with
      | inl n =>
          have hL : (S.algOf extAlg).runWithSigningOracle extPk extSk
              (simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl)
                (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n)))) =
              (·, []) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := by
            have hstep : simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl)
                (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n))) =
                liftProb (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl
            exact (congrArg ((S.algOf extAlg).runWithSigningOracle extPk extSk) hstep).trans
              (runWithSigningOracle_liftProb extPk extSk _)
          have hR : (simulateQ (unifSpec.passthrough +
              (thirdPartyIssuerImpl S extAlg extPk extSk).withLogging)
              (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n)))).run =
              (·, []) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := by
            change ((QueryImpl.id' unifSpec).liftTarget
              (WriterT (QueryLog ThirdPartyOracleSpec) ProbComp) n).run = _
            rfl
          simp only [simulateQ_bind, runWithSigningOracle_bind, hL,
            OracleComp.runWithLoggedOracle, WriterT.run_bind] at ih ⊢
          rw [hR]
          simp only [ih, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.nil_append]
      | inr req =>
          have hL : (S.algOf extAlg).runWithSigningOracle extPk extSk
              (simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl)
                (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inr req)))) = (do
              let σ ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 req.1 req.2)
              pure (σ, [⟨Payload.externalPayloadV1 req.1 req.2, σ⟩])) := by
            simpa [thirdPartyTranslateImpl, simulateQ_query] using
              runWithSigningOracle_signQuery (sigAlg := S.algOf extAlg) extPk extSk
                (Payload.externalPayloadV1 req.1 req.2)
          have hR : (simulateQ (unifSpec.passthrough +
              (thirdPartyIssuerImpl S extAlg extPk extSk).withLogging)
              (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inr req)))).run = (do
              let σ ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 req.1 req.2)
              pure (σ, [⟨req, σ⟩])) := by
            simp [thirdPartyIssuerImpl, simulateQ_query, QueryImpl.withLogging_apply, WriterT.run_bind]
          simp only [simulateQ_bind, runWithSigningOracle_bind, hL, ih,
            OracleComp.runWithLoggedOracle, WriterT.run_bind]
          rw [hR]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
            List.cons_append, List.nil_append, List.map_cons]

/-- Winning condition for transplanting/forging a third-party block under `extPk` onto a fresh
    `(blockData, prevSig)` lineage (all blockData `\0PREVSIG`-free). -/
noncomputable def thirdPartyTransplantWin (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (extPk : ByteArray) (rootPk : PublicKey) (tok : RawToken) (blkIdx : Nat)
    (log : QueryLog ThirdPartyOracleSpec) : Bool :=
  open Classical in
  decide (verifyChain S.toSignatureSuite rootPk tok true = .ok () ∧
    1 ≤ blkIdx ∧ blkIdx ≤ tok.blocks.size ∧
    (∃ ext, (blockAt tok blkIdx).externalSignature = some ext ∧
      ext.publicKey = ⟨extAlg, extPk⟩) ∧
    NoSublist (tagPrefixList "PREVSIG") (blockAt tok blkIdx).block.data.toList ∧
    (∀ e ∈ log, NoSublist (tagPrefixList "PREVSIG") e.1.1.data.toList) ∧
    (∀ ps, prevSigAt tok blkIdx = some ps → log.wasQueried ((blockAt tok blkIdx).block, ps) = false))

/-- Third-party non-transplantability experiment. -/
noncomputable def thirdPartyTransplantExperiment (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (adv : ThirdPartyAdversary) : ProbComp Bool := do
  let (extPk, extSk) ← (S.algOf extAlg).keygen
  let ((rootPk, tok, blkIdx), log) ←
    OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) (adv.main extPk)
  pure (thirdPartyTransplantWin S extAlg extPk rootPk tok blkIdx log)

/-- Third-party non-transplantability advantage. -/
noncomputable def thirdPartyTransplantAdvantage (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (adv : ThirdPartyAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (thirdPartyTransplantExperiment S extAlg adv) {true}

/-- Explicit black-box EUF-CMA reduction for third-party non-transplantability. -/
def thirdPartyReduction (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (adv : ThirdPartyAdversary) : SignatureAlg.UnforgeableAdversary (S.algOf extAlg) where
  main extPk := do
    let (_, tok, blkIdx) ← simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl) (adv.main extPk)
    let blk := blockAt tok blkIdx
    let msg := match prevSigAt tok blkIdx with
      | some ps => Payload.externalPayloadV1 blk.block ps
      | none    => ByteArray.empty
    let sig := match blk.externalSignature with
      | some ext => ext.signature
      | none     => ByteArray.empty
    pure (msg, sig)

/-- **Third-Party Non-Transplantability**: replaying an `ExternalSignature` onto a token with a
    different `prevSig` (or forging a new third-party block) reduces directly to EUF-CMA under
    `external_pk`, via `\0PREVSIG\0` injectivity (`externalPayloadV1_injective`). -/
theorem third_party_non_transplantable
    (S : DeterministicSuite unifSpec) (extAlg : Algorithm) (adv : ThirdPartyAdversary) :
    thirdPartyTransplantAdvantage S extAlg adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (thirdPartyReduction S extAlg adv) := by
  let joint : ProbComp (ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec) := do
    let (extPk, extSk) ← (S.algOf extAlg).keygen
    let ((rootPk, tok, blkIdx), log) ←
      OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) (adv.main extPk)
    pure (extPk, rootPk, tok, blkIdx, log)
  let f : ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec → Bool :=
    fun t => thirdPartyTransplantWin S extAlg t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  let g : ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec → Bool := fun t =>
    let tok := t.2.2.1
    let blkIdx := t.2.2.2.1
    let blk := blockAt tok blkIdx
    let msg := match prevSigAt tok blkIdx with
      | some ps => Payload.externalPayloadV1 blk.block ps
      | none    => ByteArray.empty
    let sig := match blk.externalSignature with
      | some ext => ext.signature
      | none     => ByteArray.empty
    let mappedLog : QueryLog (ByteArray →ₒ ByteArray) :=
      t.2.2.2.2.map fun e => ⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩
    !QueryLog.wasQueried mappedLog msg && S.verifyFn extAlg t.1 msg sig
  have hExp : thirdPartyTransplantExperiment S extAlg adv = (joint >>= fun t => pure (f t)) := by
    simp [thirdPartyTransplantExperiment, joint, f]
  have hRed : SignatureAlg.unforgeableExperiment (thirdPartyReduction S extAlg adv) =
      (joint >>= fun t => pure (g t)) := by
    unfold SignatureAlg.unforgeableExperiment thirdPartyReduction
    simp only [runWithSigningOracle_bind, runWithSigningOracle_translateThirdParty,
      runWithSigningOracle_pure, S.verify_eq, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, List.append_nil, joint, g]
    convert rfl
  rw [thirdPartyTransplantAdvantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, hExp, hRed]
  refine evalDist_bind_pure_bool_le joint f g ?_
  rintro ⟨extPk, rootPk, tok, blkIdx, log⟩ _ hf
  have hwin : verifyChain S.toSignatureSuite rootPk tok true = .ok () ∧
      1 ≤ blkIdx ∧ blkIdx ≤ tok.blocks.size ∧
      (∃ ext, (blockAt tok blkIdx).externalSignature = some ext ∧ ext.publicKey = ⟨extAlg, extPk⟩) ∧
      NoSublist (tagPrefixList "PREVSIG") (blockAt tok blkIdx).block.data.toList ∧
      (∀ e ∈ log, NoSublist (tagPrefixList "PREVSIG") e.1.1.data.toList) ∧
      (∀ ps, prevSigAt tok blkIdx = some ps → log.wasQueried ((blockAt tok blkIdx).block, ps) = false) := by
    simpa [f, thirdPartyTransplantWin] using hf
  obtain ⟨hver, hge1, hle, ⟨ext, hext, hextPk⟩, hnsBlk, hnsLog, hfresh⟩ := hwin
  have hvalid := (verifyChain_ok_iff S rootPk tok true).mp hver
  obtain ⟨ps, hps, hev⟩ := hvalid.2.2.1 blkIdx hge1 hle ext hext
  rw [hextPk] at hev
  have hnotQ : QueryLog.wasQueried (log.map (fun e => (⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩ :
      (t : (ByteArray →ₒ ByteArray).Domain) × (ByteArray →ₒ ByteArray).Range t)))
      (Payload.externalPayloadV1 (blockAt tok blkIdx).block ps) = false := by
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨pair, hpair, heq_msg⟩ := hmem
    rw [List.mem_map] at hpair
    obtain ⟨e, he_log, rfl⟩ := hpair
    obtain ⟨hd, hp⟩ := externalPayloadV1_injective (hnsLog e he_log) hnsBlk heq_msg
    have hq_false := hfresh ps hps
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst] at hq_false
    have hmem' : ((blockAt tok blkIdx).block, ps) ∈ log.map (·.fst) :=
      List.mem_map.mpr ⟨e, he_log, by cases e with | mk q σ => cases q; simp at hd hp; subst hd; subst hp; rfl⟩
    exact (fun (inst : Decidable (((blockAt tok blkIdx).block, ps) ∈ log.map (·.fst)))
      (h : @decide _ inst = false) => @of_decide_eq_false _ inst h hmem') _ hq_false
  simp [g, hps, hext, hnotQ, hev]

/-! ## 7. Attenuation Non-Stripping (`attenuation_non_stripping`) -/

/-- Replace `prefixTok.lastBlock.nextKey` with `⟨alg, pk⟩` and append block `i = prefixTok.blocks.size + 1`. -/
def makeAttenuatedTok (alg : Algorithm) (prefixTok : RawToken) (pk : ByteArray)
    (attData : ByteArray) (attNextKp : KeyPair) (attExtSig? : Option ExternalSignature)
    (attSig : Signature) : RawToken :=
  let pref := match h : prefixTok.blocks.size with
    | 0 => { prefixTok with authority := { prefixTok.authority with nextKey := ⟨alg, pk⟩ } }
    | k + 1 =>
        let last := prefixTok.blocks[k]'(by omega)
        { prefixTok with blocks := prefixTok.blocks.set k { last with nextKey := ⟨alg, pk⟩ } (by omega) }
  { pref with
    blocks := pref.blocks.push {
      block := attData, nextKey := attNextKp.publicKey, signature := attSig,
      externalSignature := attExtSig?, version := 1
    }
    proof := .nextSecret attNextKp.secretKey.bytes }

/-- Adversary attempting to strip attenuation block `i = prefixTok.blocks.size + 1 ≥ 1`
    (by truncating+sealing, truncating+unsealed, or replacing/splicing block `i`). -/
structure AttenuationStripAdversary where
  main (honestTok : RawToken) : ProbComp RawToken

/-- Winning condition for stripping attenuation block `i = prefixTok.blocks.size + 1 ≥ 1`. -/
noncomputable def attenuationStripWin (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (pk : ByteArray) (honestMsg : ByteArray)
    (tok' : RawToken) : Bool :=
  open Classical in
  let i := prefixTok.blocks.size + 1
  decide (verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
    blockKey rootPk tok' i = ⟨alg, pk⟩ ∧
    ((tok'.blocks.size = prefixTok.blocks.size ∧
      match tok'.proof with
      | .finalSignature _ => tok'.lastBlock.block.size = 0 ∨ tok'.lastBlock.block.get! 0 ≠ 0
      | .nextSecret _     => True) ∨
     (i ≤ tok'.blocks.size ∧ blockPayloadAt tok' i ≠ .ok honestMsg)))

/-- Attenuation non-stripping experiment. -/
noncomputable def attenuationStripExperiment (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (adv : AttenuationStripAdversary) : ProbComp Bool := do
  let (pk, sk) ← (S.algOf alg).keygen
  let (nextPk, nextSk) ← (S.algOf nextAlg).keygen
  let nextKp : KeyPair := { publicKey := ⟨nextAlg, nextPk⟩, secretKey := ⟨nextAlg, nextSk⟩ }
  let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
    (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
  let attSig ← (S.algOf alg).sign pk sk honestMsg
  let tok' ← adv.main (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig)
  pure (attenuationStripWin S alg rootPk prefixTok pk honestMsg tok')

/-- Attenuation non-stripping advantage. -/
noncomputable def attenuationStripAdvantage (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (adv : AttenuationStripAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist
    (attenuationStripExperiment S alg rootPk prefixTok attData nextAlg attExtSig? adv) {true}

/-- Explicit black-box EUF-CMA reduction for attenuation non-stripping under block `i`'s signing key. -/
def attenuationStripReduction (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (adv : AttenuationStripAdversary) :
    SignatureAlg.UnforgeableAdversary (S.algOf alg) where
  main pk := do
    let (nextPk, nextSk) ← liftProb (S.algOf nextAlg).keygen
    let nextKp : KeyPair := { publicKey := ⟨nextAlg, nextPk⟩, secretKey := ⟨nextAlg, nextSk⟩ }
    let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
      (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
    let attSig ← signQuery honestMsg
    let tok' ← liftProb (adv.main (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig))
    let i := prefixTok.blocks.size + 1
    if tok'.blocks.size = prefixTok.blocks.size then
      match tok'.proof with
      | .finalSignature finalSig =>
          pure (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature, finalSig)
      | .nextSecret sk' =>
          let freshMsg := Payload.sealPayload ByteArray.empty ⟨alg, pk⟩ ByteArray.empty
          let σ ← liftProb ((S.algOf alg).sign pk sk' freshMsg)
          pure (freshMsg, σ)
    else
      let msg := match blockPayloadAt tok' i with | .ok m => m | .error _ => ByteArray.empty
      pure (msg, (blockAt tok' i).signature)

/-- **Attenuation Non-Stripping**: dropping or replacing block `i ≥ 1` without its signing secret key
    reduces directly to EUF-CMA under block `i`'s signing key `pk_{i-1}` (`blockKey rootPk tok i`). -/
theorem attenuation_non_stripping
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (rootPk : PublicKey)
    (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : AttenuationStripAdversary) :
    attenuationStripAdvantage S alg rootPk prefixTok attData nextAlg attExtSig? adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (attenuationStripReduction S alg prefixTok attData nextAlg attExtSig? adv) := by
  let extract : ByteArray → RawToken → ProbComp (ByteArray × ByteArray) := fun pk tok' =>
    if tok'.blocks.size = prefixTok.blocks.size then
      match tok'.proof with
      | .finalSignature finalSig =>
          pure (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature, finalSig)
      | .nextSecret sk' => do
          let freshMsg := Payload.sealPayload ByteArray.empty ⟨alg, pk⟩ ByteArray.empty
          let σ ← (S.algOf alg).sign pk sk' freshMsg
          pure (freshMsg, σ)
    else
      let i := prefixTok.blocks.size + 1
      let msg := match blockPayloadAt tok' i with | .ok m => m | .error _ => ByteArray.empty
      pure (msg, (blockAt tok' i).signature)
  let joint : ProbComp (ByteArray × PublicKey × ByteArray × Signature × RawToken × (ByteArray × ByteArray)) := do
    let (pk, sk) ← (S.algOf alg).keygen
    let (nextPk, nextSk) ← (S.algOf nextAlg).keygen
    let nextKp : KeyPair := { publicKey := ⟨nextAlg, nextPk⟩, secretKey := ⟨nextAlg, nextSk⟩ }
    let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
      (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
    let attSig ← (S.algOf alg).sign pk sk honestMsg
    let tok' ← adv.main (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig)
    let forge ← extract pk tok'
    pure (pk, nextKp.publicKey, honestMsg, attSig, tok', forge)
  let f : ByteArray × PublicKey × ByteArray × Signature × RawToken × (ByteArray × ByteArray) → Bool :=
    fun t => attenuationStripWin S alg rootPk prefixTok t.1 t.2.2.1 t.2.2.2.2.1
  let g : ByteArray × PublicKey × ByteArray × Signature × RawToken × (ByteArray × ByteArray) → Bool :=
    fun t =>
      open Classical in
      !QueryLog.wasQueried ([⟨t.2.2.1, t.2.2.2.1⟩] : QueryLog (ByteArray →ₒ ByteArray)) t.2.2.2.2.2.1 &&
        S.verifyFn alg t.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2
  have hExp : 𝒟[attenuationStripExperiment S alg rootPk prefixTok attData nextAlg attExtSig? adv] {true} =
      𝒟[joint >>= fun t => pure (f t)] {true} := by
    have hdist : 𝒟[attenuationStripExperiment S alg rootPk prefixTok attData nextAlg attExtSig? adv] =
        𝒟[joint >>= fun t => pure (f t)] := by
      unfold attenuationStripExperiment joint
      simp only [f, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨nextPk, nextSk⟩ _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun attSig _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun tok' _ => ?_
      let : MeasurableSpace (ByteArray × ByteArray) := ⊤
      rw [evalDist_bind_of_discrete]
      simp [Measure.bind_const]
    exact congrArg (fun μ => μ {true}) hdist
  have hRed : SignatureAlg.unforgeableExperiment
      (attenuationStripReduction S alg prefixTok attData nextAlg attExtSig? adv) =
      (joint >>= fun t => pure (g t)) := by
    unfold SignatureAlg.unforgeableExperiment attenuationStripReduction
    simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
      runWithSigningOracle_signQuery, S.verify_eq,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.nil_append,
      joint, g]
    congr 1; funext ⟨pk, sk⟩
    congr 1; funext ⟨nextPk, nextSk⟩
    congr 1; funext attSig
    congr 1; funext tok'
    by_cases hsz : tok'.blocks.size = prefixTok.blocks.size
    · simp only [extract, hsz, ↓reduceIte]
      cases tok'.proof with
      | finalSignature finalSig =>
          simp only [runWithSigningOracle_pure, pure_bind, List.append_nil]
          convert rfl
      | nextSecret sk' =>
          simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
            runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
            bind_assoc, pure_bind, List.append_nil]
          convert rfl
    · simp only [extract, hsz, ↓reduceIte, runWithSigningOracle_pure, pure_bind, List.append_nil]
      convert rfl
  rw [attenuationStripAdvantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, hExp, hRed]
  refine evalDist_bind_pure_bool_le joint f g ?_
  rintro ⟨pk, nextPk, honestMsg, attSig, tok', ⟨fMsg, fSig⟩⟩ hsupp hf
  have hinfo : honestMsg = Payload.blockPayloadV1 attData nextPk
        (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature)) ∧
      (fMsg, fSig) ∈ support (extract pk tok') := by
    unfold joint at hsupp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
    rcases hsupp with ⟨⟨pk', sk'⟩, _, ⟨npk', nsk'⟩, _, as', _, t'', _, fg', hfg', heq⟩
    cases heq
    exact ⟨rfl, hfg'⟩
  obtain ⟨hMsgDef, hForgeSupp⟩ := hinfo
  let i := prefixTok.blocks.size + 1
  have hwin : verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
      blockKey rootPk tok' i = ⟨alg, pk⟩ ∧
      ((tok'.blocks.size = prefixTok.blocks.size ∧
        match tok'.proof with
        | .finalSignature _ => tok'.lastBlock.block.size = 0 ∨ tok'.lastBlock.block.get! 0 ≠ 0
        | .nextSecret _     => True) ∨
       (i ≤ tok'.blocks.size ∧ blockPayloadAt tok' i ≠ .ok honestMsg)) := by
    simpa [f, attenuationStripWin, i] using hf
  obtain ⟨hver, hkey, hcases⟩ := hwin
  have hvalid := (verifyChain_ok_iff S rootPk tok' true).mp hver
  cases hcases with
  | inl htrunc =>
      obtain ⟨hsz, hprCond⟩ := htrunc
      have hlastKey : tok'.lastBlock.nextKey = ⟨alg, pk⟩ := by
        rw [lastBlock_eq_blockAt, hsz, ← blockKey_succ rootPk tok']
        exact hkey
      cases hpr : tok'.proof with
      | finalSignature finalSig =>
          rw [hpr] at hprCond
          have hsealVer := hvalid.2.2.2
          rw [hpr, hlastKey] at hsealVer
          simp only [extract, hsz, ↓reduceIte, hpr, support_pure, Set.mem_singleton_iff] at hForgeSupp
          cases hForgeSupp
          have hne : honestMsg ≠ Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature := by
            rw [hMsgDef]
            exact (sealPayload_ne_blockPayloadV1 _ _ _ _ _ _ _ hprCond).symm
          have hnotQ := wasQueried_singleton_eq_false (σ := attSig) hne
          rw [hlastKey] at hnotQ ⊢
          simp [g, hnotQ, hsealVer]
      | nextSecret sk' =>
          have hskMatch := hvalid.2.2.2
          rw [hpr, hlastKey] at hskMatch
          have hpkOfSk : S.publicOfSk alg sk' = pk := by
            simpa using congrArg PublicKey.bytes hskMatch
          simp only [extract, hsz, ↓reduceIte, hpr, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hForgeSupp
          obtain ⟨σ, hσ, heq⟩ := hForgeSupp
          cases heq
          have hne : honestMsg ≠ Payload.sealPayload ByteArray.empty ⟨alg, pk⟩ ByteArray.empty := by
            rw [hMsgDef]
            exact (sealPayload_ne_blockPayloadV1 _ _ _ _ _ _ _ (Or.inl rfl)).symm
          have hnotQ := wasQueried_singleton_eq_false (σ := attSig) hne
          have hv := hSignFromSk pk sk' hpkOfSk _ fSig hσ
          simp [g, hnotQ, hv]
  | inr hrepl =>
      obtain ⟨hge, hneOk⟩ := hrepl
      have hszNe : tok'.blocks.size ≠ prefixTok.blocks.size := by omega
      simp only [extract, hszNe, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hForgeSupp
      cases hForgeSupp
      obtain ⟨msg, hmsg, hv⟩ := hvalid.2.1 i hge
      have hne : honestMsg ≠ msg := fun h => hneOk (by rw [hmsg, h])
      have hnotQ := wasQueried_singleton_eq_false (σ := attSig) hne
      rw [hkey] at hv
      dsimp only [i] at hmsg hv
      simp [g, hmsg, hnotQ, hv]

/-! ## 8. Multi-Block Chain Unforgeability (`chain_euf_cma_unforgeable`) -/

/-- Sample `n` independent keypairs as a function `Fin n → ByteArray × ByteArray`. -/
def sampleKeyVec : (n : ℕ) → ProbComp (ByteArray × ByteArray) →
    ProbComp (Fin n → ByteArray × ByteArray)
  | 0,     _    => pure finZeroElim
  | n + 1, samp => do
      let x ← samp
      let f ← sampleKeyVec n samp
      pure (Fin.cons x f)

/-- Replacing any single coordinate of `sampleKeyVec n samp` with an independent draw preserves
    the distribution identically. -/
private lemma evalDist_update_sampleKeyVec (samp : ProbComp (ByteArray × ByteArray)) :
    ∀ (n : ℕ) (i : Fin n) [MeasurableSpace (Fin n → ByteArray × ByteArray)],
      𝒟[do let x ← samp; let f ← sampleKeyVec n samp; pure (Function.update f i x)] =
        𝒟[sampleKeyVec n samp] := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
      intro i _
      refine Fin.cases ?_ ?_ i
      · have hupd : ∀ x x₀ (f : Fin n → ByteArray × ByteArray),
            Function.update (Fin.cons x₀ f : Fin (n + 1) → ByteArray × ByteArray) 0 x =
              (Fin.cons x f : Fin (n + 1) → ByteArray × ByteArray) := by
          intro x x₀ f; funext j; refine Fin.cases ?_ ?_ j <;> simp
        simp only [sampleKeyVec, bind_assoc, pure_bind, hupd]
        refine OracleComp.evalDist_bind_congr_of_support samp _ _ fun x _ => ?_
        let : MeasurableSpace (ByteArray × ByteArray) := ⊤
        rw [evalDist_bind_of_discrete]
        simp [Measure.bind_const]
      · intro j
        have hupd : ∀ x x₀ (f : Fin n → ByteArray × ByteArray),
            Function.update (Fin.cons x₀ f : Fin (n + 1) → ByteArray × ByteArray) j.succ x =
              (Fin.cons x₀ (Function.update f j x) : Fin (n + 1) → ByteArray × ByteArray) := by
          intro x x₀ f; funext k
          refine Fin.cases ?_ ?_ k
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro k'
            by_cases hkj : k' = j
            · subst hkj; simp
            · have hkj' : k'.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
              simp [Function.update_of_ne hkj, Function.update_of_ne hkj']
        simp only [sampleKeyVec, bind_assoc, pure_bind, hupd]
        rw [OracleComp.evalDist_bind_bind_swap_of_uniform samp samp]
        refine OracleComp.evalDist_bind_congr_of_support samp _ _ fun x₀ _ => ?_
        let : MeasurableSpace (Fin n → ByteArray × ByteArray) := ⊤
        have hcomp :
            (do let x ← samp; let f ← sampleKeyVec n samp; pure (Fin.cons x₀ (Function.update f j x))) =
            ((fun g : Fin n → ByteArray × ByteArray => (Fin.cons x₀ g : Fin (n + 1) → ByteArray × ByteArray)) <$>
              (do let x ← samp; let f ← sampleKeyVec n samp; pure (Function.update f j x))) := by
          simp [map_bind]
        have hcomp2 :
            (do let f ← sampleKeyVec n samp; pure (Fin.cons x₀ f)) =
            ((fun g : Fin n → ByteArray × ByteArray => (Fin.cons x₀ g : Fin (n + 1) → ByteArray × ByteArray)) <$>
              sampleKeyVec n samp) := by
          simp [map_eq_bind_pure_comp]
        rw [hcomp, hcomp2, evalDist_map _ Measurable.of_discrete, evalDist_map _ Measurable.of_discrete,
          ih j]

/-- Recursively build blocks `0 .. m` of an honest v1 chain given `keys : Fin (L + 2) → _`,
    returning `(tok, honestPairs : Fin (m + 1) → ByteArray × Signature)` with final tail secret
    `keys (Fin.last (L + 1))`. -/
def buildChainPrefix (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (keys : Fin (L + 2) → ByteArray × ByteArray) :
    (m : ℕ) → (hm : m ≤ L) → ProbComp (RawToken × (Fin (m + 1) → ByteArray × Signature))
  | 0, hm => do
      let nextPk : PublicKey := ⟨alg, (keys ⟨1, by omega⟩).1⟩
      let msg := Payload.blockPayloadV1 (blockDatas ⟨0, by omega⟩) nextPk none none
      let (pk₀, sk₀) := keys ⟨0, by omega⟩
      let sig ← (S.algOf alg).sign pk₀ sk₀ msg
      let tok : RawToken := {
        authority := { block := blockDatas ⟨0, by omega⟩, nextKey := nextPk, signature := sig, version := 1 }
        blocks := #[]
        proof := .nextSecret (keys (Fin.last (L + 1))).2
      }
      pure (tok, fun _ => (msg, sig))
  | m + 1, hm => do
      let (tok, pairs) ← buildChainPrefix S alg L blockDatas keys m (by omega)
      let nextPk : PublicKey := ⟨alg, (keys ⟨m + 2, by omega⟩).1⟩
      let msg := Payload.blockPayloadV1 (blockDatas ⟨m + 1, by omega⟩) nextPk (some tok.lastBlock.signature) none
      let (pk_m, sk_m) := keys ⟨m + 1, by omega⟩
      let sig ← (S.algOf alg).sign pk_m sk_m msg
      let tok' : RawToken := {
        tok with
        blocks := tok.blocks.push {
          block := blockDatas ⟨m + 1, by omega⟩, nextKey := nextPk, signature := sig, version := 1
        }
        proof := .nextSecret (keys (Fin.last (L + 1))).2
      }
      pure (tok', Fin.snoc pairs (msg, sig))

/-- Same honest v1 chain builder, delegating block `g` to the EUF-CMA signing oracle. -/
def buildChainPrefixOracle (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (g : Fin (L + 1))
    (keys : Fin (L + 2) → ByteArray × ByteArray) :
    (m : ℕ) → (hm : m ≤ L) →
    OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) (RawToken × (Fin (m + 1) → ByteArray × Signature))
  | 0, hm => do
      let nextPk : PublicKey := ⟨alg, (keys ⟨1, by omega⟩).1⟩
      let msg := Payload.blockPayloadV1 (blockDatas ⟨0, by omega⟩) nextPk none none
      let sig ← if g.val = 0 then signQuery msg
                else liftProb ((S.algOf alg).sign (keys ⟨0, by omega⟩).1 (keys ⟨0, by omega⟩).2 msg)
      let tok : RawToken := {
        authority := { block := blockDatas ⟨0, by omega⟩, nextKey := nextPk, signature := sig, version := 1 }
        blocks := #[]
        proof := .nextSecret (keys (Fin.last (L + 1))).2
      }
      pure (tok, fun _ => (msg, sig))
  | m + 1, hm => do
      let (tok, pairs) ← buildChainPrefixOracle S alg L blockDatas g keys m (by omega)
      let nextPk : PublicKey := ⟨alg, (keys ⟨m + 2, by omega⟩).1⟩
      let msg := Payload.blockPayloadV1 (blockDatas ⟨m + 1, by omega⟩) nextPk (some tok.lastBlock.signature) none
      let sig ← if g.val = m + 1 then signQuery msg
                else liftProb ((S.algOf alg).sign (keys ⟨m + 1, by omega⟩).1 (keys ⟨m + 1, by omega⟩).2 msg)
      let tok' : RawToken := {
        tok with
        blocks := tok.blocks.push {
          block := blockDatas ⟨m + 1, by omega⟩, nextKey := nextPk, signature := sig, version := 1
        }
        proof := .nextSecret (keys (Fin.last (L + 1))).2
      }
      pure (tok', Fin.snoc pairs (msg, sig))

/-- Running `buildChainPrefixOracle` under `runWithSigningOracle pk* sk*` produces the exact same
    chain as `buildChainPrefix` on `Function.update keys g.castSucc (pk*, sk*)`, logging only
    block `g`'s honest `(msg, sig)` (if `g ≤ m`) or `[]` (if `m < g`). -/
private lemma runWithSigningOracle_buildChainPrefixOracle
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (g : Fin (L + 1))
    (keys : Fin (L + 2) → ByteArray × ByteArray) (pkStar skStar : ByteArray) :
    ∀ (m : ℕ) (hm : m ≤ L),
      let keysReal := Function.update keys g.castSucc (pkStar, skStar)
      let keysSim  := Function.update keys g.castSucc (pkStar, ByteArray.empty)
      (S.algOf alg).runWithSigningOracle pkStar skStar
        (buildChainPrefixOracle S alg L blockDatas g keysSim m hm) =
      (do
        let (tok, pairs) ← buildChainPrefix S alg L blockDatas keysReal m hm
        let log : QueryLog (ByteArray →ₒ ByteArray) :=
          if hgm : g.val ≤ m then [⟨(pairs ⟨g.val, by omega⟩).1, (pairs ⟨g.val, by omega⟩).2⟩] else []
        pure ((tok, pairs), log)) := by
  have hfst : ∀ j : Fin (L + 2),
      (Function.update keys g.castSucc (pkStar, ByteArray.empty) j).1 =
      (Function.update keys g.castSucc (pkStar, skStar) j).1 := by
    intro j
    by_cases hj : j = g.castSucc
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hlast : (Function.update keys g.castSucc (pkStar, ByteArray.empty) (Fin.last (L + 1))).2 =
      (Function.update keys g.castSucc (pkStar, skStar) (Fin.last (L + 1))).2 := by
    have hne : Fin.last (L + 1) ≠ g.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [Function.update_of_ne hne]
  intro m
  induction m with
  | zero =>
      intro hm
      simp only [buildChainPrefixOracle, buildChainPrefix, hfst, hlast]
      by_cases hg0 : g.val = 0
      · have hgEq : (⟨0, by omega⟩ : Fin (L + 2)) = g.castSucc := Fin.ext (by simp [hg0])
        simp only [hg0, ↓reduceIte, runWithSigningOracle_bind,
          runWithSigningOracle_signQuery, runWithSigningOracle_pure, hgEq,
          Function.update_self, bind_assoc, pure_bind, List.append_nil]
        rfl
      · have hgNe : (⟨0, by omega⟩ : Fin (L + 2)) ≠ g.castSucc := by
          intro h; exact hg0 (congrArg Fin.val h).symm
        have hnotLe : ¬ (g.val ≤ 0) := by omega
        simp only [hg0, hnotLe, ↓reduceIte, ↓reduceDIte, runWithSigningOracle_bind,
          runWithSigningOracle_liftProb, runWithSigningOracle_pure,
          Function.update_of_ne hgNe, map_eq_bind_pure_comp, Function.comp_def,
          bind_assoc, pure_bind, List.nil_append]
  | succ m ih =>
      intro hm
      simp only [buildChainPrefixOracle, buildChainPrefix, hfst, hlast,
        runWithSigningOracle_bind, ih (by omega), bind_assoc, pure_bind]
      refine congrArg (fun f => buildChainPrefix S alg L blockDatas _ m (by omega) >>= f) ?_
      funext ⟨tok, pairs⟩
      by_cases hgm : g.val = m + 1
      · have hnotLe : ¬ (g.val ≤ m) := by omega
        have hle : g.val ≤ m + 1 := by omega
        have hgEq : (⟨m + 1, by omega⟩ : Fin (L + 2)) = g.castSucc := Fin.ext (by simp [hgm])
        have hsnoc : ∀ (h : g.val < m + 2) (x : ByteArray × Signature),
            (Fin.snoc pairs x : Fin (m + 2) → ByteArray × Signature) ⟨g.val, h⟩ = x := by
          intro h x; simp [Fin.snoc, hgm]
        simp only [hnotLe, hle, ↓reduceDIte]
        simp only [hgm, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_signQuery,
          runWithSigningOracle_pure, hgEq, Function.update_self, bind_assoc, pure_bind,
          List.nil_append, List.append_nil]
        refine congrArg (fun f => (S.algOf alg).sign _ _ _ >>= f) (funext fun x => ?_)
        congr 1; congr 1; congr 1
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · dsimp only; rw [hsnoc]
        · dsimp only; simp [Fin.snoc]
      · have hgNe : (⟨m + 1, by omega⟩ : Fin (L + 2)) ≠ g.castSucc := by
          intro h; exact hgm (congrArg Fin.val h).symm
        by_cases hle : g.val ≤ m
        · have hle' : g.val ≤ m + 1 := by omega
          have hglt' : g.val < m + 1 := by omega
          have hsnoc : ∀ (h : g.val < m + 2) (x : ByteArray × Signature),
              (Fin.snoc pairs x : Fin (m + 2) → ByteArray × Signature) ⟨g.val, h⟩ = pairs ⟨g.val, hglt'⟩ := by
            intro h x; simp [Fin.snoc, hglt']
          simp only [hgm, hle, hle', ↓reduceIte, ↓reduceDIte, runWithSigningOracle_bind,
            runWithSigningOracle_liftProb, runWithSigningOracle_pure,
            Function.update_of_ne hgNe, map_eq_bind_pure_comp, Function.comp_def,
            bind_assoc, pure_bind, List.append_nil]
          refine congrArg (fun f => (S.algOf alg).sign _ _ _ >>= f) (funext fun x => ?_)
          congr 1; congr 1; congr 1
          exact Sigma.ext (congrArg Prod.fst (hsnoc _ _)).symm (heq_of_eq (congrArg Prod.snd (hsnoc _ _)).symm)
        · have hle' : ¬ (g.val ≤ m + 1) := by omega
          simp only [hgm, hle, hle', ↓reduceIte, ↓reduceDIte, runWithSigningOracle_bind,
            runWithSigningOracle_liftProb, runWithSigningOracle_pure,
            Function.update_of_ne hgNe, map_eq_bind_pure_comp, Function.comp_def,
            bind_assoc, pure_bind, List.nil_append]

/-- Adversary attempting to forge a valid Biscuit chain against an `(L + 1)`-block
    honest v1 token chain (keys `pk_0, ..., pk_L`). -/
structure ChainForgeAdversary where
  main (rootPk : ByteArray) (honestTok : RawToken) : ProbComp RawToken

/-- Forgery event at a specific honest key index `k : Fin (L + 1)`:
    `tok'` verifies under `pk_0`, uses `pk_k` at position `k`, and presents a fresh verified
    block payload (`≠ honestMsg_k`) or a fresh seal signature at position `k` (`sealPayload ≠ honestMsg_k`). -/
noncomputable def chainForgeAt (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (keys : Fin (L + 2) → ByteArray × ByteArray)
    (pairs : Fin (L + 1) → ByteArray × Signature) (tok' : RawToken) (k : Fin (L + 1)) : Bool :=
  let rootPk : PublicKey := ⟨alg, (keys ⟨0, by omega⟩).1⟩
  let pk_k : PublicKey := ⟨alg, (keys k.castSucc).1⟩
  decide (verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
    ((k.val ≤ tok'.blocks.size ∧
      blockKey rootPk tok' k.val = pk_k ∧
      ∃ msg, blockPayloadAt tok' k.val = .ok msg ∧ msg ≠ (pairs k).1) ∨
     (k.val = tok'.blocks.size + 1 ∧
      tok'.lastBlock.nextKey = pk_k ∧
      tok'.isSealed = true ∧
      Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature ≠ (pairs k).1)))

/-- Multi-block chain unforgeability experiment: adversary wins if it forges at ANY index `k : Fin (L + 1)`. -/
noncomputable def chainForgeExperiment (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (adv : ChainForgeAdversary) : ProbComp Bool := do
  let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
  let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keys L (Nat.le_refl L)
  let tok' ← adv.main (keys ⟨0, by omega⟩).1 honestTok
  pure (decide (∃ k : Fin (L + 1), chainForgeAt S alg L keys pairs tok' k = true))

/-- Multi-block chain unforgeability advantage. -/
noncomputable def chainForgeAdvantage (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (adv : ChainForgeAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (chainForgeExperiment S alg L blockDatas adv) {true}

/-- Extract a candidate `(msg, sig)` forgery at guessed index `g : Fin (L + 1)` from `tok'`. -/
def extractChainForgery {L : ℕ} (tok' : RawToken) (g : Fin (L + 1)) : ByteArray × Signature :=
  if g.val ≤ tok'.blocks.size then
    let msg := match blockPayloadAt tok' g.val with | .ok m => m | .error _ => ByteArray.empty
    (msg, (blockAt tok' g.val).signature)
  else
    match tok'.proof with
    | .finalSignature finalSig =>
        (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature, finalSig)
    | .nextSecret _ => (ByteArray.empty, ByteArray.empty)

/-- Explicit black-box EUF-CMA reduction for multi-block chain unforgeability:
    uniformly guesses `g ← $[0..L]`, embeds the challenge public key `pk*` at index `g`
    (using the signing oracle once for block `g`), runs `adv`, and extracts the forgery at `g`. -/
def chainReduction (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (adv : ChainForgeAdversary) :
    SignatureAlg.UnforgeableAdversary (S.algOf alg) where
  main pkStar := do
    let g ← liftProb $[0..L]
    let keys ← liftProb (sampleKeyVec (L + 2) (S.algOf alg).keygen)
    let keysSim := Function.update keys g.castSucc (pkStar, ByteArray.empty)
    let (honestTok, _) ← buildChainPrefixOracle S alg L blockDatas g keysSim L (Nat.le_refl L)
    let tok' ← liftProb (adv.main (keysSim ⟨0, by omega⟩).1 honestTok)
    pure (extractChainForgery tok' g)

/-- **Chain Unforgeability**: for any chain of `L + 1` blocks (authority + `L` attenuations),
    the adversary's chain forgery advantage is bounded by `(L + 1)` times the EUF-CMA advantage
    of the explicit guessing reduction `chainReduction`. -/
theorem chain_euf_cma_unforgeable
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray)
    (adv : ChainForgeAdversary) :
    chainForgeAdvantage S alg L blockDatas adv ≤
      (L + 1 : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (chainReduction S alg L blockDatas adv) := by
  let joint : ProbComp ((Fin (L + 2) → ByteArray × ByteArray) × RawToken ×
      (Fin (L + 1) → ByteArray × Signature) × RawToken) := do
    let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
    let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keys L (Nat.le_refl L)
    let tok' ← adv.main (keys ⟨0, by omega⟩).1 honestTok
    pure (keys, honestTok, pairs, tok')
  let redCheck : Fin (L + 1) →
      (Fin (L + 2) → ByteArray × ByteArray) × RawToken ×
        (Fin (L + 1) → ByteArray × Signature) × RawToken → Bool :=
    fun g t =>
      open Classical in
      let (keys, _, pairs, tok') := t
      let forge := extractChainForgery tok' g
      !QueryLog.wasQueried ([⟨(pairs g).1, (pairs g).2⟩] : QueryLog (ByteArray →ₒ ByteArray)) forge.1 &&
        S.verifyFn alg (keys g.castSucc).1 forge.1 forge.2
  -- Step 1: Express `unforgeableAdvantage (chainReduction)` as the uniform average over `g : Fin (L + 1)`
  have hRedAvg :
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (chainReduction S alg L blockDatas adv) =
        (∑ g : Fin (L + 1), 𝒟[joint >>= fun t => pure (redCheck g t)] {true}) / (L + 1 : ℝ≥0∞) := by
    rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
    unfold SignatureAlg.unforgeableExperiment chainReduction
    simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
      runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      List.nil_append, List.append_nil, S.verify_eq]
    rw [OracleComp.evalDist_bind_bind_swap_of_uniform (S.algOf alg).keygen $[0..L]]
    let : MeasurableSpace (Fin (L + 1)) := ⊤
    rw [evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
      ProbComp.lintegral_evalDist_uniformFin]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have hgle : g.val ≤ L := Nat.le_of_lt_succ g.isLt
    have hfinEq : (⟨g.val, by omega⟩ : Fin (L + 1)) = g := Fin.ext rfl
    have hstep1 :
        𝒟[do
            let (pkStar, skStar) ← (S.algOf alg).keygen
            let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
            let keysSim := Function.update keys g.castSucc (pkStar, ByteArray.empty)
            let ((honestTok, _), log) ← (S.algOf alg).runWithSigningOracle pkStar skStar
              (buildChainPrefixOracle S alg L blockDatas g keysSim L (Nat.le_refl L))
            let tok' ← adv.main (keysSim ⟨0, by omega⟩).1 honestTok
            let forge := extractChainForgery tok' g
            pure (!log.wasQueried forge.1 && S.verifyFn alg pkStar forge.1 forge.2)] =
        𝒟[do
            let keysReal ← (do
              let kp ← (S.algOf alg).keygen
              let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
              pure (Function.update keys g.castSucc kp))
            let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keysReal L (Nat.le_refl L)
            let tok' ← adv.main (keysReal ⟨0, by omega⟩).1 honestTok
            pure (redCheck g (keysReal, honestTok, pairs, tok'))] := by
      simp only [bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨pkStar, skStar⟩ _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun keys _ => ?_
      rw [runWithSigningOracle_buildChainPrefixOracle]
      have h0 : (Function.update keys g.castSucc (pkStar, ByteArray.empty) ⟨0, by omega⟩).1 =
                (Function.update keys g.castSucc (pkStar, skStar) ⟨0, by omega⟩).1 := by
        by_cases h : (⟨0, by omega⟩ : Fin (L + 2)) = g.castSucc
        · rw [h]; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      simp only [hgle, ↓reduceDIte, hfinEq, h0, Function.update_self, bind_assoc, pure_bind, redCheck]
    have hstep2 :
        𝒟[do
            let keysReal ← (do
              let kp ← (S.algOf alg).keygen
              let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
              pure (Function.update keys g.castSucc kp))
            let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keysReal L (Nat.le_refl L)
            let tok' ← adv.main (keysReal ⟨0, by omega⟩).1 honestTok
            pure (redCheck g (keysReal, honestTok, pairs, tok'))] =
        𝒟[joint >>= fun t => pure (redCheck g t)] := by
      have hcont :
          (joint >>= fun t => pure (redCheck g t)) =
          (sampleKeyVec (L + 2) (S.algOf alg).keygen >>= fun keysReal => do
            let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keysReal L (Nat.le_refl L)
            let tok' ← adv.main (keysReal ⟨0, by omega⟩).1 honestTok
            pure (redCheck g (keysReal, honestTok, pairs, tok'))) := by
        simp [joint]
      rw [hcont]
      exact OracleComp.evalDist_bind_congr_left_of_forall
        (fun [MeasurableSpace _] => evalDist_update_sampleKeyVec (S.algOf alg).keygen (L + 2) g.castSucc) _
    have hstep0 :
        (do
            let a ← (S.algOf alg).keygen
            let x ← sampleKeyVec (L + 2) (S.algOf alg).keygen
            let x_1 ← (S.algOf alg).runWithSigningOracle a.1 a.2
              (buildChainPrefixOracle S alg L blockDatas g (Function.update x g.castSucc (a.1, ByteArray.empty)) L (Nat.le_refl L))
            let tok' ← adv.main (Function.update x g.castSucc (a.1, ByteArray.empty) ⟨0, by omega⟩).1 x_1.1.1
            let forge := extractChainForgery tok' g
            pure (!@QueryLog.wasQueried _ _ (Classical.typeDecidableEq _) x_1.2 forge.1 && S.verifyFn alg a.1 forge.1 forge.2)) =
        (do
            let (pkStar, skStar) ← (S.algOf alg).keygen
            let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
            let keysSim := Function.update keys g.castSucc (pkStar, ByteArray.empty)
            let ((honestTok, _), log) ← (S.algOf alg).runWithSigningOracle pkStar skStar
              (buildChainPrefixOracle S alg L blockDatas g keysSim L (Nat.le_refl L))
            let tok' ← adv.main (keysSim ⟨0, by omega⟩).1 honestTok
            let forge := extractChainForgery tok' g
            pure (!log.wasQueried forge.1 && S.verifyFn alg pkStar forge.1 forge.2)) := by
      congr 1; funext ⟨pkStar, skStar⟩
      congr 1; funext keys
      congr 1; funext ⟨⟨honestTok, _⟩, log⟩
      congr 1; funext tok'
      dsimp only
      convert rfl
    exact congrArg (fun μ => μ {true}) ((congrArg (fun c => 𝒟[c]) hstep0).trans (hstep1.trans hstep2))
  -- Step 2: For each `g : Fin (L + 1)`, winning at `g` implies `redCheck g` succeeds
  have hAtLe : ∀ g : Fin (L + 1),
      𝒟[joint >>= fun t => pure (chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 g)] {true} ≤
        𝒟[joint >>= fun t => pure (redCheck g t)] {true} := by
    intro g
    refine evalDist_bind_pure_bool_le joint _ _ ?_
    rintro ⟨keys, honestTok, pairs, tok'⟩ _ hf
    let rootPk : PublicKey := ⟨alg, (keys ⟨0, by omega⟩).1⟩
    let pk_g : PublicKey := ⟨alg, (keys g.castSucc).1⟩
    have hwin : verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
        ((g.val ≤ tok'.blocks.size ∧
          blockKey rootPk tok' g.val = pk_g ∧
          ∃ msg, blockPayloadAt tok' g.val = .ok msg ∧ msg ≠ (pairs g).1) ∨
         (g.val = tok'.blocks.size + 1 ∧
          tok'.lastBlock.nextKey = pk_g ∧
          tok'.isSealed = true ∧
          Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature ≠ (pairs g).1)) := by
      rw [chainForgeAt, decide_eq_true_eq] at hf
      exact hf
    obtain ⟨hver, hcases⟩ := hwin
    have hvalid := (verifyChain_ok_iff S rootPk tok' true).mp hver
    cases hcases with
    | inl hblk =>
        obtain ⟨hle, hkey, msg, hmsg, hne⟩ := hblk
        obtain ⟨msg', hmsg', hv⟩ := hvalid.2.1 g.val hle
        rw [hmsg] at hmsg'; cases hmsg'
        rw [hkey] at hv
        have hnotQ := wasQueried_singleton_eq_false (σ := (pairs g).2) hne.symm
        dsimp only [pk_g] at hv
        simp [redCheck, extractChainForgery, hle, hmsg, hnotQ, hv]
    | inr hseal =>
        obtain ⟨heqSz, hlastKey, hisSealed, hne⟩ := hseal
        have hnotLe : ¬ (g.val ≤ tok'.blocks.size) := by omega
        cases hpr : tok'.proof with
        | nextSecret _ => simp [RawToken.isSealed, hpr] at hisSealed
        | finalSignature finalSig =>
            have hsealVer := hvalid.2.2.2
            rw [hpr, hlastKey] at hsealVer
            have hnotQ := wasQueried_singleton_eq_false (σ := (pairs g).2) hne.symm
            simp only [redCheck, extractChainForgery, hnotLe, ↓reduceIte, hpr, hnotQ]
            rw [hlastKey] at hnotQ ⊢
            dsimp only [pk_g] at hsealVer
            exact hsealVer
  -- Step 3: Finite union bound over `g : Fin (L + 1)`
  have hUnion :
      chainForgeAdvantage S alg L blockDatas adv ≤
        ∑ g : Fin (L + 1), 𝒟[joint >>= fun t => pure (chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 g)] {true} := by
    let : MeasurableSpace ((Fin (L + 2) → ByteArray × ByteArray) × RawToken ×
        (Fin (L + 1) → ByteArray × Signature) × RawToken) := ⊤
    let existsFn : (Fin (L + 2) → ByteArray × ByteArray) × RawToken ×
        (Fin (L + 1) → ByteArray × Signature) × RawToken → Bool := fun t =>
      decide (∃ k : Fin (L + 1), chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 k = true)
    have hExpEq : chainForgeExperiment S alg L blockDatas adv = (joint >>= fun t => pure (existsFn t)) := by
      simp [chainForgeExperiment, joint, existsFn]
    have hMapEq : ∀ (fn : ((Fin (L + 2) → ByteArray × ByteArray) × RawToken ×
        (Fin (L + 1) → ByteArray × Signature) × RawToken) → Bool),
        𝒟[joint >>= fun t => pure (fn t)] {true} = 𝒟[joint] (fn ⁻¹' {true}) := by
      intro fn
      rw [show (joint >>= fun t => pure (fn t)) = fn <$> joint from bind_pure_comp _ _,
        evalDist_map _ Measurable.of_discrete,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
    rw [chainForgeAdvantage, ProbCompRuntime.probComp_evalDist, hExpEq, hMapEq]
    have hsub : existsFn ⁻¹' {true} ⊆
        ⋃ k ∈ (Finset.univ : Finset (Fin (L + 1))),
          (fun t => chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 k) ⁻¹' {true} := by
      intro t ht
      simp only [Set.mem_preimage, Set.mem_singleton_iff, existsFn, decide_eq_true_eq] at ht
      obtain ⟨k, hk⟩ := ht
      exact Set.mem_biUnion (Finset.mem_univ k) (by simpa using hk)
    calc 𝒟[joint] (existsFn ⁻¹' {true})
        ≤ 𝒟[joint] (⋃ k ∈ (Finset.univ : Finset (Fin (L + 1))),
            (fun t => chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 k) ⁻¹' {true}) := measure_mono hsub
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin (L + 1))),
            𝒟[joint] ((fun t => chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 k) ⁻¹' {true}) :=
          measure_biUnion_finset_le _ _
      _ = ∑ k : Fin (L + 1),
            𝒟[joint >>= fun t => pure (chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 k)] {true} := by
          refine Finset.sum_congr rfl fun k _ => (hMapEq _).symm
  -- Step 4: Combine Steps 1–3 and cancel `(L + 1)`
  rw [hRedAvg]
  have hne0 : (L + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have hneTop : (L + 1 : ℝ≥0∞) ≠ ⊤ := by simp
  calc chainForgeAdvantage S alg L blockDatas adv
      ≤ ∑ g : Fin (L + 1), 𝒟[joint >>= fun t => pure (chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 g)] {true} := hUnion
    _ ≤ ∑ g : Fin (L + 1), 𝒟[joint >>= fun t => pure (redCheck g t)] {true} :=
        Finset.sum_le_sum fun g _ => hAtLe g
    _ = (L + 1 : ℝ≥0∞) *
          ((∑ g : Fin (L + 1), 𝒟[joint >>= fun t => pure (redCheck g t)] {true}) / (L + 1 : ℝ≥0∞)) := by
        rw [ENNReal.mul_div_cancel hne0 hneTop]

end Reductions

end BiscuitProofs.Crypto

