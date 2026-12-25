import Biscuit.Crypto.Chain
import BiscuitProofs.Crypto.PayloadInjectivity
import VCVio.CryptoFoundations.SignatureAlg

/-! Signature-suite bridge, `runWithSigningOracle` simp lemmas, shared reduction helpers,
exact `verifyChain` characterization (`verifyChain_ok_iff`), and inductive `chain_completeness`. -/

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
  algOf         : Algorithm → SignatureAlg (OracleComp spec) ByteArray ByteArray ByteArray ByteArray
  publicOfSk    : Algorithm → ByteArray → Option ByteArray
  verifyFn      : Algorithm → ByteArray → ByteArray → ByteArray → Bool
  verify_eq     : ∀ alg pk msg σ, (algOf alg).verify pk msg σ = pure (verifyFn alg pk msg σ)
  keygen_pk     : ∀ alg kp, kp ∈ support (algOf alg).keygen → publicOfSk alg kp.2 = some kp.1
  verify_pk_len : ∀ alg pk msg σ, verifyFn alg pk msg σ = true → pk.size = alg.publicKeySize
  public_pk_len : ∀ alg sk pk, publicOfSk alg sk = some pk → pk.size = alg.publicKeySize
  verify_sig_valid : ∀ alg pk msg σ, verifyFn alg pk msg σ = true → validateSignature alg σ = .ok ()
  sha256        : ByteArray → ByteArray := id

/-- Convert a `DeterministicSuite` into a `Biscuit.Crypto.SignatureSuite`. -/
def DeterministicSuite.toSignatureSuite {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) : SignatureSuite (OracleComp spec) where
  keygen alg := do
    let (pk, sk) ← (S.algOf alg).keygen
    pure (.ok { publicKey := ⟨alg, pk⟩, secretKey := ⟨alg, sk⟩ })
  publicFromSk sk :=
    match S.publicOfSk sk.algorithm sk.bytes with
    | some pk => .ok ⟨sk.algorithm, pk⟩
    | none    => .error (.invalidKeyFormat sk.algorithm "invalid secret key")
  sign sk msg := do
    match S.publicOfSk sk.algorithm sk.bytes with
    | some pk =>
        let sig ← (S.algOf sk.algorithm).sign pk sk.bytes msg
        pure (.ok sig)
    | none => pure (.error (.invalidKeyFormat sk.algorithm "invalid secret key"))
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

/-! ## 2. `LawfulBEq` Instances and Shared Oracle / Probability Helpers -/

instance : LawfulBEq Algorithm where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ByteArray.mk (eq_of_beq (a := _) (b := _) h)
  rfl {a} := by
    cases a
    exact beq_self_eq_true (a := _)

instance : LawfulBEq PublicKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    change (_ == _ && _ == _) = true at h
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  rfl {a} := by
    cases a
    change (_ == _ && _ == _) = true
    simp

section SigningOracleHelpers

variable {sigAlg : SignatureAlg ProbComp ByteArray ByteArray ByteArray ByteArray}

def signQuery (msg : ByteArray) :
    OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) ByteArray :=
  (unifSpec + (ByteArray →ₒ ByteArray)).query (Sum.inr msg)

def liftProb {α : Type} (mx : ProbComp α) :
    OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) α :=
  liftM mx

@[simp]
lemma runWithSigningOracle_pure (pk sk : ByteArray) {α : Type} (a : α) :
    sigAlg.runWithSigningOracle pk sk (pure a) = pure (a, []) := by
  simp [SignatureAlg.runWithSigningOracle]

@[simp]
lemma runWithSigningOracle_bind (pk sk : ByteArray) {α β : Type}
    (mx : OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) α)
    (f : α → OracleComp (unifSpec + (ByteArray →ₒ ByteArray)) β) :
    sigAlg.runWithSigningOracle pk sk (mx >>= f) = (do
      let (a, l₁) ← sigAlg.runWithSigningOracle pk sk mx
      let (b, l₂) ← sigAlg.runWithSigningOracle pk sk (f a)
      pure (b, l₁ ++ l₂)) := by
  simp [SignatureAlg.runWithSigningOracle, simulateQ_bind, WriterT.run_bind]

@[simp]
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

@[simp]
lemma runWithSigningOracle_signQuery (pk sk msg : ByteArray) :
    sigAlg.runWithSigningOracle pk sk (signQuery msg) = (do
      let σ ← sigAlg.sign pk sk msg
      pure (σ, [⟨msg, σ⟩])) := by
  simp [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle, signQuery,
    simulateQ_query, QueryImpl.withLogging_apply, WriterT.run_bind]

end SigningOracleHelpers

lemma evalDist_bind_pure_bool_le {α : Type} (joint : ProbComp α) (f g : α → Bool)
    (himp : ∀ x ∈ support joint, f x = true → g x = true) :
    𝒟[joint >>= fun x => pure (f x)] {true} ≤ 𝒟[joint >>= fun x => pure (g x)] {true} := by
  refine OracleComp.evalDist_bind_apply_mono_of_support joint _ _ (measurableSet_singleton true) ?_
  intro x hx
  cases hfx : f x with
  | false => simp
  | true => simp [himp x hx hfx]

lemma evalDist_or_bool_le_add {α : Type} (joint : ProbComp α) (w e1 e2 : α → Bool)
    (himp : ∀ x ∈ support joint, w x = true → e1 x = true ∨ e2 x = true) :
    𝒟[joint >>= fun x => pure (w x)] {true} ≤
      𝒟[joint >>= fun x => pure (e1 x)] {true} + 𝒟[joint >>= fun x => pure (e2 x)] {true} := by
  let : MeasurableSpace α := ⊤
  have hMapEq : ∀ (fn : α → Bool),
      𝒟[joint >>= fun t => pure (fn t)] {true} = 𝒟[joint] (fn ⁻¹' {true}) := by
    intro fn
    rw [show (joint >>= fun t => pure (fn t)) = fn <$> joint from bind_pure_comp _ _,
      evalDist_map _ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  have h1 : 𝒟[joint >>= fun x => pure (w x)] {true} ≤
      𝒟[joint >>= fun x => pure (e1 x || e2 x)] {true} :=
    evalDist_bind_pure_bool_le joint w (fun x => e1 x || e2 x) fun x hx hwx => by
      simpa [Bool.or_eq_true] using himp x hx hwx
  refine le_trans h1 ?_
  rw [hMapEq (fun x => e1 x || e2 x), hMapEq e1, hMapEq e2]
  have hsub : (fun x => e1 x || e2 x) ⁻¹' {true} ⊆ e1 ⁻¹' {true} ∪ e2 ⁻¹' {true} := by
    intro x hx
    simpa [Set.mem_preimage, Set.mem_singleton_iff, Bool.or_eq_true] using hx
  exact le_trans (measure_mono hsub) (measure_union_le _ _)

lemma evalDist_bind_const {α β : Type} [MeasurableSpace β] (mx : ProbComp α) (my : ProbComp β) :
    𝒟[mx >>= fun _ => my] = 𝒟[my] := by
  let : MeasurableSpace α := ⊤
  rw [evalDist_bind_of_discrete]
  simp [Measure.bind_const]

lemma wasQueried_singleton_eq_false {m₁ m₂ : ByteArray} {σ : ByteArray} (hne : m₁ ≠ m₂) :
    open Classical in
    QueryLog.wasQueried ([⟨m₁, σ⟩] : QueryLog (ByteArray →ₒ ByteArray)) m₂ = false := by
  open Classical in
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst]
  simp [hne.symm]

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
  ((allowSealed = true ∨ tok.isSealed = false) ∧ tok.authority.externalSignature = none) ∧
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
       S.publicOfSk tok.lastBlock.nextKey.algorithm skBytes = some tok.lastBlock.nextKey.bytes
   | .finalSignature finalSig =>
       S.verifyFn tok.lastBlock.nextKey.algorithm tok.lastBlock.nextKey.bytes
         (Payload.sealPayload tok.lastBlock.block tok.lastBlock.nextKey tok.lastBlock.signature)
         finalSig = true)

lemma blockAt_succ_of_lt (tok : RawToken) {k : Nat} (hk : k < tok.blocks.size) :
    blockAt tok (k + 1) = tok.blocks[k] := by
  simp [blockAt, Array.getElem?_eq_getElem hk]

lemma blockKey_succ (rootPk : PublicKey) (tok : RawToken) (k : Nat) :
    blockKey rootPk tok (k + 1) = (blockAt tok k).nextKey := by
  cases k <;> rfl

lemma prevSigAt_succ (tok : RawToken) (k : Nat) :
    prevSigAt tok (k + 1) = some (blockAt tok k).signature := by
  cases k <;> rfl

lemma lastBlock_eq_blockAt (tok : RawToken) :
    tok.lastBlock = blockAt tok tok.blocks.size := by
  unfold RawToken.lastBlock
  cases hsz : tok.blocks.size <;> simp [Array.back?, hsz, blockAt]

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

private def blockStepValid {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : RawToken) (j : Nat) : Prop :=
  (∃ msg, blockPayloadAt tok j = .ok msg ∧
    S.verifyFn (blockKey rootPk tok j).algorithm (blockKey rootPk tok j).bytes
      msg (blockAt tok j).signature = true) ∧
  (∀ ext, (blockAt tok j).externalSignature = some ext →
    ∃ ps, prevSigAt tok j = some ps ∧
      S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
        (Payload.externalPayloadV1 (blockAt tok j).block ps) ext.signature = true)

private lemma verifyBlockStep_ok_iff {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : RawToken) (k : Nat)
    (step : ForInStep (PublicKey × Signature × SignedBlock)) :
    verifyBlockStepFn S tok k
      ((blockAt tok k).nextKey, (blockAt tok k).signature, blockAt tok k) = .ok step ↔
    step = .yield ((blockAt tok (k + 1)).nextKey, (blockAt tok (k + 1)).signature, blockAt tok (k + 1)) ∧
    blockStepValid S rootPk tok (k + 1) := by
  dsimp only [verifyBlockStepFn, blockStepValid]
  have hkey : blockKey rootPk tok (k + 1) = (blockAt tok k).nextKey := blockKey_succ rootPk tok k
  have hprev : prevSigAt tok (k + 1) = some (blockAt tok k).signature := prevSigAt_succ tok k
  have hpay : blockPayloadAt tok (k + 1) =
      Payload.blockPayload (blockAt tok (k + 1)).version (blockAt tok (k + 1)).block
        (blockAt tok (k + 1)).nextKey (some (blockAt tok k).signature)
        ((blockAt tok (k + 1)).externalSignature.map (·.signature)) := by
    simp [blockPayloadAt, hprev]
  rw [hpay, hkey, hprev]
  cases hp : Payload.blockPayload (blockAt tok (k + 1)).version (blockAt tok (k + 1)).block
      (blockAt tok (k + 1)).nextKey (some (blockAt tok k).signature)
      ((blockAt tok (k + 1)).externalSignature.map (·.signature)) with
  | error e =>
      simp
  | ok payload =>
      cases hex : (blockAt tok (k + 1)).externalSignature with
      | none =>
          cases hv : S.verifyFn (blockAt tok k).nextKey.algorithm (blockAt tok k).nextKey.bytes
              payload (blockAt tok (k + 1)).signature <;> simp [hv]
          exact eq_comm
      | some ext =>
          cases hev : S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
              (Payload.externalPayloadV1 (blockAt tok (k + 1)).block (blockAt tok k).signature) ext.signature <;>
          cases hv : S.verifyFn (blockAt tok k).nextKey.algorithm (blockAt tok k).nextKey.bytes
              payload (blockAt tok (k + 1)).signature <;> simp [hev, hv]
          exact eq_comm

private lemma verifyLoop_ok_iff {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : RawToken) :
    ∀ (m k : Nat), k + m = tok.blocks.size →
      ∀ (res : PublicKey × Signature × SignedBlock),
      (forIn (List.range' k m 1)
        ((blockAt tok k).nextKey, (blockAt tok k).signature, blockAt tok k)
        (verifyBlockStepFn S tok) = .ok res) ↔
      (res = (tok.lastBlock.nextKey, tok.lastBlock.signature, tok.lastBlock) ∧
       ∀ j, k < j → j ≤ tok.blocks.size → blockStepValid S rootPk tok j) := by
  intro m
  induction m with
  | zero =>
      intro k hkm res
      have hk : k = tok.blocks.size := by omega
      subst hk
      simp only [List.range', List.forIn_nil, pure, Except.pure, Except.ok.injEq,
        lastBlock_eq_blockAt, eq_comm, iff_self_and]
      intro _ j hj1 hj2; omega
  | succ m ih =>
      intro k hkm res
      rw [List.range'_succ, List.forIn_cons]
      constructor
      · intro hok
        cases hstep : verifyBlockStepFn S tok k
            ((blockAt tok k).nextKey, (blockAt tok k).signature, blockAt tok k) with
        | error e => simp [hstep, bind, Except.bind] at hok
        | ok step =>
            obtain ⟨rfl, hvalid⟩ := (verifyBlockStep_ok_iff S rootPk tok k step).mp hstep
            simp only [hstep, bind, Except.bind] at hok
            obtain ⟨hres, hrest⟩ := (ih (k + 1) (by omega) res).mp hok
            refine ⟨hres, fun j hj1 hj2 => ?_⟩
            by_cases hjk : j = k + 1
            · exact hjk ▸ hvalid
            · exact hrest j (by omega) hj2
      · rintro ⟨hres, hall⟩
        have hstep := (verifyBlockStep_ok_iff S rootPk tok k _).mpr ⟨rfl, hall (k + 1) (by omega) (by omega)⟩
        simp only [hstep, bind, Except.bind]
        exact (ih (k + 1) (by omega) res).mpr ⟨hres, fun j hj1 hj2 => hall j (by omega) hj2⟩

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
    · rintro ⟨⟨hA, _⟩, _⟩; cases hA with | inl h => simp [h1.1] at h | inr h => simp [h1.2] at h
  · have hsealOk : allowSealed = true ∨ tok.isSealed = false := by
      cases allowSealed <;> cases hts : tok.isSealed <;> simp_all
    simp only [hseal]
    cases hext0 : tok.authority.externalSignature with
    | some ext =>
        simp only [Option.isSome_some, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
          bind, Except.bind]
        constructor
        · intro h; cases h
        · rintro ⟨⟨_, hno⟩, _⟩; cases hno
    | none =>
        simp only [Option.isSome_none, Option.map_none, Bool.false_eq_true, ↓reduceIte]
        have hauthPay : blockPayloadAt tok 0 =
            Payload.blockPayload tok.authority.version tok.authority.block tok.authority.nextKey
              none none := by
          simp [blockPayloadAt, blockAt, prevSigAt, hext0]
        cases hp0 : Payload.blockPayload tok.authority.version tok.authority.block tok.authority.nextKey
            none none with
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
              have hrange_sz : ([:tok.blocks.size] : Std.Legacy.Range).size = tok.blocks.size := by
                simp [Std.Legacy.Range.size]
              simp only [hrange_sz]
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
              have hloop := verifyLoop_ok_iff S rootPk tok tok.blocks.size 0 (Nat.zero_add _)
              simp only [blockAt] at hloop
              constructor
              · intro hok
                cases hfor : forIn (List.range' 0 tok.blocks.size 1)
                    (tok.authority.nextKey, tok.authority.signature, tok.authority)
                    (verifyBlockStepFn S tok) with
                | error e => simp only [hfor] at hok; cases hok
                | ok st =>
                    simp only [hfor] at hok
                    obtain ⟨rfl, hall⟩ := (hloop st).mp hfor
                    refine ⟨⟨hsealOk, trivial⟩, fun i hi => ?_, fun i hi1 hi2 ext hext => (hall i (by omega) hi2).2 ext hext, ?_⟩
                    · cases i with
                      | zero => exact ⟨authPayload, by rw [hauthPay, hp0], hv0⟩
                      | succ k => exact (hall (k + 1) (Nat.succ_pos k) hi).1
                    · cases hpr : tok.proof with
                      | nextSecret skBytes =>
                          simp only [hpr] at hok ⊢
                          cases hpub : S.publicOfSk tok.lastBlock.nextKey.algorithm skBytes with
                          | none => simp [hpub] at hok
                          | some derivedPk =>
                              simp only [hpub] at hok
                              split at hok
                              · cases hok
                              · rename_i hneq
                                have heq : (⟨tok.lastBlock.nextKey.algorithm, derivedPk⟩ : PublicKey) =
                                    tok.lastBlock.nextKey := by
                                  simpa [bne_iff_ne] using hneq
                                simpa using congrArg PublicKey.bytes heq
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
                  (hloop _).mpr ⟨rfl, fun j hj1 hj2 => ⟨hB j hj2, hE j hj1 hj2⟩⟩
                rw [hfor]
                cases hpr : tok.proof with
                | nextSecret skBytes =>
                    rw [hpr] at hProof
                    simp [hProof]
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

/-- Every public key produced by `S.algOf alg`'s keygen has wire length `alg.publicKeySize`. -/
lemma DeterministicSuite.keygen_pk_size {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (alg : Algorithm) {pk sk : ByteArray}
    (hkp : (pk, sk) ∈ support (S.algOf alg).keygen) :
    pk.size = alg.publicKeySize :=
  S.public_pk_len alg sk pk (S.keygen_pk alg (pk, sk) hkp)

/-- Any chain satisfying `ChainValid` has a valid-length `authority.nextKey`. -/
lemma ChainValid.authority_nextKey_size {ι : Type} {spec : OracleSpec ι}
    {S : DeterministicSuite spec} {rootPk : PublicKey} {tok : RawToken} {allowSealed : Bool}
    (h : ChainValid S rootPk tok allowSealed) :
    tok.authority.nextKey.bytes.size = tok.authority.nextKey.algorithm.publicKeySize := by
  by_cases hsz : tok.blocks.size = 0
  · have hlast : tok.lastBlock = tok.authority := by
      rw [lastBlock_eq_blockAt, hsz]; rfl
    have hpr := h.2.2.2
    rw [hlast] at hpr
    cases htp : tok.proof with
    | nextSecret skBytes =>
        rw [htp] at hpr; exact S.public_pk_len _ skBytes _ hpr
    | finalSignature finalSig =>
        rw [htp] at hpr; exact S.verify_pk_len _ _ _ _ hpr
  · obtain ⟨msg, _, hv⟩ := h.2.1 1 (by omega)
    exact S.verify_pk_len _ _ msg _ hv

/-- Any chain satisfying `ChainValid` has a valid-length `nextKey` at every block `i ≤ tok.blocks.size`. -/
lemma ChainValid.nextKey_size {ι : Type} {spec : OracleSpec ι}
    {S : DeterministicSuite spec} {rootPk : PublicKey} {tok : RawToken} {allowSealed : Bool}
    (h : ChainValid S rootPk tok allowSealed) {i : Nat} (hi : i ≤ tok.blocks.size) :
    (blockAt tok i).nextKey.bytes.size = (blockAt tok i).nextKey.algorithm.publicKeySize := by
  by_cases heq : i = tok.blocks.size
  · subst heq
    rw [← lastBlock_eq_blockAt]
    have hpr := h.2.2.2
    cases htp : tok.proof with
    | nextSecret skBytes =>
        rw [htp] at hpr; exact S.public_pk_len _ skBytes _ hpr
    | finalSignature finalSig =>
        rw [htp] at hpr; exact S.verify_pk_len _ _ _ _ hpr
  · obtain ⟨msg, _, hv⟩ := h.2.1 (i + 1) (by omega)
    rw [blockKey_succ] at hv
    exact S.verify_pk_len _ _ msg _ hv

/-- Any chain satisfying `ChainValid` has a format-valid signature at every block `i ≤ tok.blocks.size`. -/
lemma ChainValid.signature_valid {ι : Type} {spec : OracleSpec ι}
    {S : DeterministicSuite spec} {rootPk : PublicKey} {tok : RawToken} {allowSealed : Bool}
    (h : ChainValid S rootPk tok allowSealed) {i : Nat} (hi : i ≤ tok.blocks.size) :
    validateSignature (blockKey rootPk tok i).algorithm (blockAt tok i).signature = .ok () := by
  obtain ⟨msg, _, hv⟩ := h.2.1 i hi
  exact S.verify_sig_valid _ _ msg _ hv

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
    (hNewSk : S.publicOfSk newBlk.nextKey.algorithm nextSk = some newBlk.nextKey.bytes) :
    ChainValid S rootPk { tok with blocks := tok.blocks.push newBlk, proof := .nextSecret nextSk } true := by
  obtain ⟨⟨_, hAuthExt⟩, hB, hE, _⟩ := hValid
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
  refine ⟨⟨Or.inl rfl, hAuthExt⟩, fun i hi => ?_, fun i hi1 hi2 ext hext => ?_, ?_⟩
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
  · change S.publicOfSk tok'.lastBlock.nextKey.algorithm nextSk = some tok'.lastBlock.nextKey.bytes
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
  simp only [DeterministicSuite.toSignatureSuite, S.keygen_pk rootAlg _ hroot,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, bind_assoc, pure_bind] at hres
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
  have hv := verifyFn_eq_true_of_perfectlyComplete S rootAlg (hComp rootAlg) hroot msg hsig
  refine ⟨_, rfl, ⟨⟨Or.inl rfl, rfl⟩, fun i hi => ?_, fun i hi1 hi2 => by simp at hi2; omega, ?_⟩,
    hNonEmpty _ _ _ _ _ hsig, nextSk, rfl, hnext⟩
  · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0; exact ⟨msg, hmsg, hv⟩
  · simp [RawToken.lastBlock, S.keygen_pk nextAlg _ hnext]

private lemma appendSignedBlock_honest
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok : RawToken} (htok : HonestUnsealed S rootPk tok)
    (blockData : ByteArray) (extSig : Option ExternalSignature)
    (nextAlg : Algorithm) {sigVer : UInt32}
    (hver : (extSig = none ∧ (sigVer = 0 ∨ sigVer = 1)) ∨ sigVer = 1)
    (hExt : ∀ ext, extSig = some ext →
      S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
        (Payload.externalPayloadV1 blockData tok.lastBlock.signature) ext.signature = true)
    {res : Except CryptoError RawToken}
    (hres : res ∈ support (appendSignedBlock S.toSignatureSuite tok blockData extSig nextAlg sigVer)) :
    ∃ tok', res = .ok tok' ∧ HonestUnsealed S rootPk tok' := by
  obtain ⟨hValid, _, skLast, hproof, hkpLast⟩ := htok
  unfold appendSignedBlock at hres
  simp only [hproof, DeterministicSuite.toSignatureSuite,
    S.keygen_pk tok.lastBlock.nextKey.algorithm _ hkpLast,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, bind_assoc, pure_bind] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨⟨nextPk, nextSk⟩, hnext, hres⟩ := hres
  have hpay : ∃ msg, Payload.blockPayload sigVer blockData ⟨nextAlg, nextPk⟩
      (some tok.lastBlock.signature) (extSig.map (·.signature)) = .ok msg := by
    rcases hver with ⟨rfl, rfl | rfl⟩ | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨Payload.blockPayloadV1 blockData ⟨nextAlg, nextPk⟩
        (some tok.lastBlock.signature) (extSig.map (·.signature)), by simp [Payload.blockPayload]⟩
  obtain ⟨msg, hmsg⟩ := hpay
  simp only [hmsg] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨sig, hsig, hres⟩ := hres
  simp only [support_pure, Set.mem_singleton_iff] at hres
  subst hres
  have hv := verifyFn_eq_true_of_perfectlyComplete S tok.lastBlock.nextKey.algorithm
    (hComp tok.lastBlock.nextKey.algorithm) hkpLast msg hsig
  let newBlk : SignedBlock := {
    block := blockData, nextKey := ⟨nextAlg, nextPk⟩, signature := sig,
    externalSignature := extSig, version := sigVer
  }
  have hlast' : ({ tok with blocks := tok.blocks.push newBlk, proof := .nextSecret nextSk } : RawToken).lastBlock = newBlk := by
    rw [lastBlock_eq_blockAt]; simp [blockAt]
  refine ⟨_, rfl, push_preserves_chainValid S hValid newBlk nextSk ⟨msg, hmsg, hv⟩ hExt
    (by simp [newBlk, S.keygen_pk nextAlg _ hnext]),
    by simpa [hlast', newBlk] using hNonEmpty _ _ _ _ _ hsig,
    nextSk, rfl, by simpa [hlast', newBlk] using hnext⟩

private lemma applyChainOp_honest
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok : RawToken} (htok : HonestUnsealed S rootPk tok)
    {op : ChainOp} (hop : op.validVersion)
    {res : Except CryptoError RawToken}
    (hres : res ∈ support (applyChainOp S tok op)) :
    ∃ tok', res = .ok tok' ∧ HonestUnsealed S rootPk tok' := by
  cases op with
  | append data nextAlg ver =>
      exact appendSignedBlock_honest S hComp hNonEmpty htok data none nextAlg (Or.inl ⟨rfl, hop⟩)
        (fun _ hc => by cases hc) hres
  | appendThirdParty data extAlg nextAlg =>
      have ⟨_, hneSig, skLast, hproof, _⟩ := htok
      have hnotSealed : tok.isSealed = false := by simp [RawToken.isSealed, hproof]
      have hreq : createThirdPartyRequest tok = .ok { previousSignature := tok.lastBlock.signature } := by
        simp [createThirdPartyRequest, hnotSealed]
      simp only [applyChainOp] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨⟨extPk, extSk⟩, hextKp, hres⟩ := hres
      have hextPkEq : S.publicOfSk extAlg extSk = some extPk := S.keygen_pk extAlg _ hextKp
      simp only [createThirdPartyBlock, appendThirdPartyBlock,
        hreq, hnotSealed, hneSig, hextPkEq, Bool.false_eq_true, ↓reduceIte,
        DeterministicSuite.toSignatureSuite, ExceptT.run_bind, ExceptT.run_pure,
        ExceptT.run_mk, bind_assoc, pure_bind] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨extSig, hextSig, hres⟩ := hres
      have hextVer := verifyFn_eq_true_of_perfectlyComplete S extAlg (hComp extAlg) hextKp
        (Payload.externalPayloadV1 data tok.lastBlock.signature) hextSig
      simp only [bne_self_eq_false, hextVer, Bool.false_eq_true, ↓reduceIte] at hres
      exact appendSignedBlock_honest S hComp hNonEmpty htok data
        (some { signature := extSig, publicKey := ⟨extAlg, extPk⟩ }) nextAlg (Or.inr rfl)
        (fun _ hc => by cases hc; exact hextVer) hres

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
  obtain ⟨⟨⟨_, hAuthExt⟩, hB, hE, _⟩, _, skLast, hproof, hkpLast⟩ := htok
  unfold Biscuit.Crypto.seal at hres
  simp only [hproof, DeterministicSuite.toSignatureSuite,
    S.keygen_pk tok.lastBlock.nextKey.algorithm _ hkpLast,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, bind_assoc, pure_bind] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨finalSig, hsig, hres⟩ := hres
  simp only [support_pure, Set.mem_singleton_iff] at hres
  subst hres
  have hv := verifyFn_eq_true_of_perfectlyComplete S tok.lastBlock.nextKey.algorithm
    (hComp tok.lastBlock.nextKey.algorithm) hkpLast _ hsig
  exact ⟨_, rfl, ⟨Or.inl rfl, hAuthExt⟩, hB, hE, hv⟩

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

end BiscuitProofs.Crypto
