import BiscuitProofs.Crypto.VerifySpec
import BiscuitProofs.Crypto.SingleBlockSecurity
import VCVio.OracleComp.Constructions.UniformFinMeasure

/-! Multi-block `VCVio` EUF-CMA chain unforgeability (`chain_euf_cma_unforgeable`)
with `(L + 1)`-loss guessing reduction over an `(L + 1)`-block honest v1 Biscuit chain. -/

namespace BiscuitProofs.Crypto

open Biscuit.Crypto Biscuit.Crypto.Payload
open OracleComp OracleSpec MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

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
        exact evalDist_bind_const samp _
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
            · simp [Function.update_of_ne hkj, Function.update_of_ne (Fin.succ_injective _ |>.ne hkj)]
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
        rw [hcomp, hcomp2, evalDist_map _ Measurable.of_discrete, evalDist_map _ Measurable.of_discrete, ih j]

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

private lemma update_keys_fst_eq {L : ℕ} (keys : Fin (L + 2) → ByteArray × ByteArray)
    (g : Fin (L + 1)) (pkStar sk₁ sk₂ : ByteArray) (j : Fin (L + 2)) :
    (Function.update keys g.castSucc (pkStar, sk₁) j).1 =
    (Function.update keys g.castSucc (pkStar, sk₂) j).1 := by
  by_cases hj : j = g.castSucc
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private lemma update_keys_last_snd_eq {L : ℕ} (keys : Fin (L + 2) → ByteArray × ByteArray)
    (g : Fin (L + 1)) (pkStar sk₁ sk₂ : ByteArray) :
    (Function.update keys g.castSucc (pkStar, sk₁) (Fin.last (L + 1))).2 =
    (Function.update keys g.castSucc (pkStar, sk₂) (Fin.last (L + 1))).2 := by
  have hne : Fin.last (L + 1) ≠ g.castSucc := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [Function.update_of_ne hne]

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
  have hfst := update_keys_fst_eq keys g pkStar ByteArray.empty skStar
  have hlast := update_keys_last_snd_eq keys g pkStar ByteArray.empty skStar
  intro m
  induction m with
  | zero =>
      intro hm
      simp only [buildChainPrefixOracle, buildChainPrefix, hfst, hlast]
      by_cases hg0 : g.val = 0
      · have hgEq : (⟨0, by omega⟩ : Fin (L + 2)) = g.castSucc := Fin.ext (by simp [hg0])
        simp only [hg0, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_signQuery,
          runWithSigningOracle_pure, hgEq, Function.update_self, bind_assoc, pure_bind,
          List.append_nil]
        rfl
      · have hgNe : (⟨0, by omega⟩ : Fin (L + 2)) ≠ g.castSucc :=
          fun h => hg0 (congrArg Fin.val h).symm
        have hnotLe : ¬ (g.val ≤ 0) := by omega
        simp only [hg0, hnotLe, ↓reduceIte, ↓reduceDIte, runWithSigningOracle_bind,
          runWithSigningOracle_liftProb, runWithSigningOracle_pure, Function.update_of_ne hgNe,
          map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.nil_append]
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
        simp only [hnotLe, hle, ↓reduceDIte]
        simp only [hgm, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_signQuery,
          runWithSigningOracle_pure, hgEq, Function.update_self, bind_assoc, pure_bind,
          List.nil_append, List.append_nil]
        refine congrArg (fun f => (S.algOf alg).sign _ _ _ >>= f) (funext fun x => ?_)
        let msg := Payload.blockPayloadV1 (blockDatas ⟨m + 1, by omega⟩)
          ⟨alg, (Function.update keys g.castSucc (pkStar, skStar) ⟨m + 2, by omega⟩).1⟩
          (some tok.lastBlock.signature) none
        have hsnoc : (Fin.snoc pairs (msg, x) : Fin (m + 2) → ByteArray × Signature)
            ⟨g.val, by omega⟩ = (msg, x) := by
          simp [Fin.snoc, hgm]
        congr 1; congr 1; congr 1
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · dsimp only; rw [hsnoc]
        · dsimp only; simp [Fin.snoc]
      · have hgNe : (⟨m + 1, by omega⟩ : Fin (L + 2)) ≠ g.castSucc :=
          fun h => hgm (congrArg Fin.val h).symm
        by_cases hle : g.val ≤ m
        · have hle' : g.val ≤ m + 1 := by omega
          have hglt : g.val < m + 1 := by omega
          simp only [hgm, hle, hle', ↓reduceIte, ↓reduceDIte, runWithSigningOracle_bind,
            runWithSigningOracle_liftProb, runWithSigningOracle_pure, Function.update_of_ne hgNe,
            map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.append_nil]
          refine congrArg (fun f => (S.algOf alg).sign _ _ _ >>= f) (funext fun x => ?_)
          have hsnoc : (Fin.snoc pairs (Payload.blockPayloadV1 (blockDatas ⟨m + 1, by omega⟩)
              ⟨alg, (Function.update keys g.castSucc (pkStar, skStar) ⟨m + 2, by omega⟩).1⟩
              (some tok.lastBlock.signature) none, x) : Fin (m + 2) → ByteArray × Signature)
              ⟨g.val, by omega⟩ = pairs ⟨g.val, hglt⟩ := by
            simp [Fin.snoc, hglt]
          congr 1; congr 1; congr 1
          exact Sigma.ext (congrArg Prod.fst hsnoc).symm (heq_of_eq (congrArg Prod.snd hsnoc).symm)
        · have hle' : ¬ (g.val ≤ m + 1) := by omega
          simp only [hgm, hle, hle', ↓reduceIte, ↓reduceDIte, runWithSigningOracle_bind,
            runWithSigningOracle_liftProb, runWithSigningOracle_pure, Function.update_of_ne hgNe,
            map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.nil_append]

private lemma evalDist_exists_fin_le_sum {α : Type} {n : ℕ}
    (joint : ProbComp α) (P : α → Fin n → Bool) :
    𝒟[joint >>= fun t => pure (decide (∃ k : Fin n, P t k = true))] {true} ≤
      ∑ k : Fin n, 𝒟[joint >>= fun t => pure (P t k)] {true} := by
  let : MeasurableSpace α := ⊤
  have hMapEq : ∀ (fn : α → Bool),
      𝒟[joint >>= fun t => pure (fn t)] {true} = 𝒟[joint] (fn ⁻¹' {true}) := by
    intro fn
    rw [show (joint >>= fun t => pure (fn t)) = fn <$> joint from bind_pure_comp _ _,
      evalDist_map _ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  rw [hMapEq]
  have hsub : (fun t => decide (∃ k : Fin n, P t k = true)) ⁻¹' {true} ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), (fun t => P t k) ⁻¹' {true} := by
    intro t ht
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at ht
    obtain ⟨k, hk⟩ := ht
    exact Set.mem_biUnion (Finset.mem_univ k) (by simpa using hk)
  calc 𝒟[joint] _
      ≤ 𝒟[joint] (⋃ k ∈ (Finset.univ : Finset (Fin n)), (fun t => P t k) ⁻¹' {true}) :=
          measure_mono hsub
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)), 𝒟[joint] ((fun t => P t k) ⁻¹' {true}) :=
          measure_biUnion_finset_le _ _
    _ = ∑ k : Fin n, 𝒟[joint >>= fun t => pure (P t k)] {true} :=
          Finset.sum_congr rfl fun k _ => (hMapEq _).symm

/-- Adversary attempting to forge a valid Biscuit chain against an `(L + 1)`-block
    honest v1 token chain (keys `pk_0, ..., pk_L`). -/
structure ChainForgeAdversary where
  main (rootPk : ByteArray) (honestTok : RawToken) : ProbComp RawToken

/-- Forgery event at a specific honest key index `k : Fin (L + 1)`:
    `tok'` verifies under `pk_0`, uses `pk_k` at position `k`, and either presents a fresh
    verified block payload (`≠ honestMsg_k`), or truncates the chain at `k = tok'.blocks.size + 1`
    with either a fresh seal signature or a recovered unsealed `.nextSecret` for `pk_k`. -/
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
      match tok'.proof with
      | .finalSignature _ =>
          Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature ≠ (pairs k).1
      | .nextSecret _ => True)))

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

/-- Extract a candidate `(msg, sig)` forgery at guessed index `g : Fin (L + 1)` from `tok'`,
    using `pk_g` to sign a fresh empty probe message if `tok'` truncates with an unsealed secret key. -/
def extractChainForgery (S : DeterministicSuite unifSpec) (alg : Algorithm) {L : ℕ}
    (pk_g : ByteArray) (tok' : RawToken) (g : Fin (L + 1)) : ProbComp (ByteArray × Signature) :=
  if g.val ≤ tok'.blocks.size then
    let msg := match blockPayloadAt tok' g.val with | .ok m => m | .error _ => ByteArray.empty
    pure (msg, (blockAt tok' g.val).signature)
  else
    match tok'.proof with
    | .finalSignature finalSig =>
        pure (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature, finalSig)
    | .nextSecret sk' => do
        let σ ← (S.algOf alg).sign pk_g sk' ByteArray.empty
        pure (ByteArray.empty, σ)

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
    liftProb (extractChainForgery S alg pkStar tok' g)

private theorem buildChainPrefix_pair_nonempty (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (L : ℕ) (blockDatas : Fin (L + 1) → ByteArray) (keys : Fin (L + 2) → ByteArray × ByteArray) :
    ∀ (m : ℕ) (hm : m ≤ L) (tok : RawToken) (pairs : Fin (m + 1) → ByteArray × Signature),
      (tok, pairs) ∈ support (buildChainPrefix S alg L blockDatas keys m hm) →
      ∀ g : Fin (m + 1), (pairs g).1 ≠ ByteArray.empty
  | 0, hm, tok, pairs, hsupp, g => by
      simp only [buildChainPrefix, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨sig, _, heq⟩
      cases heq
      intro hemp
      have hsz := congrArg ByteArray.size hemp
      have htag : Payload.tagBlock.size = 7 := rfl
      simp only [Payload.blockPayloadV1, ByteArray.size_append, htag, ByteArray.size_empty] at hsz
      omega
  | m + 1, hm, tok, pairs, hsupp, g => by
      simp only [buildChainPrefix, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨⟨tok0, pairs0⟩, hbc, sig, _, heq⟩
      cases heq
      refine Fin.lastCases ?_ ?_ g
      · simp only [Fin.snoc_last]
        intro hemp
        have hsz := congrArg ByteArray.size hemp
        have htag : Payload.tagBlock.size = 7 := rfl
        simp only [Payload.blockPayloadV1, ByteArray.size_append, htag, ByteArray.size_empty] at hsz
        omega
      · intro i
        simp only [Fin.snoc_castSucc]
        exact buildChainPrefix_pair_nonempty S alg L blockDatas keys m (by omega) tok0 pairs0 hbc i

/-- **Chain Unforgeability**: for any chain of `L + 1` blocks (authority + `L` attenuations),
    the adversary's chain forgery advantage (covering block-payload forgery, sealed truncation,
    and unsealed `.nextSecret` truncation) is bounded by `(L + 1)` times the EUF-CMA advantage
    of the explicit guessing reduction `chainReduction`. -/
theorem chain_euf_cma_unforgeable
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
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
  let jointAt : Fin (L + 1) → ProbComp (((Fin (L + 2) → ByteArray × ByteArray) × RawToken ×
      (Fin (L + 1) → ByteArray × Signature) × RawToken) × (ByteArray × Signature)) := fun g => do
    let t ← joint
    let forge ← extractChainForgery S alg (t.1 g.castSucc).1 t.2.2.2 g
    pure (t, forge)
  let redCheck : Fin (L + 1) →
      (((Fin (L + 2) → ByteArray × ByteArray) × RawToken ×
        (Fin (L + 1) → ByteArray × Signature) × RawToken) × (ByteArray × Signature)) → Bool :=
    fun g p =>
      let ((keys, _, pairs, _), forge) := p
      !QueryLog.wasQueried ([⟨(pairs g).1, (pairs g).2⟩] : QueryLog (ByteArray →ₒ ByteArray)) forge.1 &&
        S.verifyFn alg (keys g.castSucc).1 forge.1 forge.2
  -- Step 1: Express `unforgeableAdvantage (chainReduction)` as the uniform average over `g : Fin (L + 1)`
  have hRedAvg :
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (chainReduction S alg L blockDatas adv) =
        (∑ g : Fin (L + 1), 𝒟[jointAt g >>= fun p => pure (redCheck g p)] {true}) / (L + 1 : ℝ≥0∞) := by
    rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
    unfold SignatureAlg.unforgeableExperiment chainReduction
    simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      List.nil_append, List.append_nil, S.verify_eq]
    rw [OracleComp.evalDist_bind_bind_swap_of_uniform (S.algOf alg).keygen $[0..L]]
    let : MeasurableSpace (Fin (L + 1)) := ⊤
    rw [evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
      ProbComp.lintegral_evalDist_uniformFin]
    congr 1
    refine Finset.sum_congr rfl fun g _ => congrArg (fun (μ : Measure Bool) => μ {true}) ?_
    have hgle : g.val ≤ L := Nat.le_of_lt_succ g.isLt
    have hfinEq : (⟨g.val, by omega⟩ : Fin (L + 1)) = g := Fin.ext rfl
    let cont : (Fin (L + 2) → ByteArray × ByteArray) → ProbComp Bool := fun keysReal => do
      let (honestTok, pairs) ← buildChainPrefix S alg L blockDatas keysReal L (Nat.le_refl L)
      let tok' ← adv.main (keysReal ⟨0, by omega⟩).1 honestTok
      let forge ← extractChainForgery S alg (keysReal g.castSucc).1 tok' g
      pure (redCheck g ((keysReal, honestTok, pairs, tok'), forge))
    have hstep1 :
        𝒟[do
            let kp ← (S.algOf alg).keygen
            let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
            let keysSim := Function.update keys g.castSucc (kp.1, ByteArray.empty)
            let res ← (S.algOf alg).runWithSigningOracle kp.1 kp.2
              (buildChainPrefixOracle S alg L blockDatas g keysSim L (Nat.le_refl L))
            let tok' ← adv.main (keysSim ⟨0, by omega⟩).1 res.1.1
            let forge ← extractChainForgery S alg kp.1 tok' g
            pure (!@QueryLog.wasQueried _ _ (Classical.typeDecidableEq _) res.2 forge.1 &&
              S.verifyFn alg kp.1 forge.1 forge.2)] =
        𝒟[(do
            let kp ← (S.algOf alg).keygen
            let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
            pure (Function.update keys g.castSucc kp)) >>= cont] := by
      simp only [cont, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨pkStar, skStar⟩ _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun keys _ => ?_
      rw [runWithSigningOracle_buildChainPrefixOracle]
      have h0 := update_keys_fst_eq keys g pkStar ByteArray.empty skStar ⟨0, by omega⟩
      simp only [hgle, ↓reduceDIte, hfinEq, h0, Function.update_self, bind_assoc, pure_bind, redCheck]
      refine congrArg (fun c => 𝒟[c]) ?_
      congr 1; funext ⟨honestTok, pairs⟩; congr 1; funext tok'; congr 1; funext forge; congr 1
      convert rfl
    have hstep2 :
        𝒟[(do
            let kp ← (S.algOf alg).keygen
            let keys ← sampleKeyVec (L + 2) (S.algOf alg).keygen
            pure (Function.update keys g.castSucc kp)) >>= cont] =
        𝒟[jointAt g >>= fun p => pure (redCheck g p)] := by
      rw [show (jointAt g >>= fun p => pure (redCheck g p)) = sampleKeyVec (L + 2) (S.algOf alg).keygen >>= cont by
        simp [jointAt, joint, cont]]
      exact OracleComp.evalDist_bind_congr_left_of_forall
        (fun [MeasurableSpace _] => evalDist_update_sampleKeyVec (S.algOf alg).keygen (L + 2) g.castSucc) cont
    exact hstep1.trans hstep2
  -- Step 2: For each `g : Fin (L + 1)`, winning at `g` implies `redCheck g` succeeds
  have hAtLe : ∀ g : Fin (L + 1),
      𝒟[joint >>= fun t => pure (chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 g)] {true} ≤
        𝒟[jointAt g >>= fun p => pure (redCheck g p)] {true} := by
    intro g
    have hMarg : 𝒟[joint >>= fun t => pure (chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 g)] {true} =
        𝒟[jointAt g >>= fun p => pure (chainForgeAt S alg L p.1.1 p.1.2.2.1 p.1.2.2.2 g)] {true} := by
      refine congrArg (fun (μ : Measure Bool) => μ {true}) ?_
      simp only [jointAt, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support joint _ _ fun t _ => ?_
      exact (evalDist_bind_const (extractChainForgery S alg (t.1 g.castSucc).1 t.2.2.2 g) _).symm
    rw [hMarg]
    refine evalDist_bind_pure_bool_le (jointAt g) _ _ ?_
    rintro ⟨⟨keys, honestTok, pairs, tok'⟩, forge⟩ hsupp hf
    have ⟨htSupp, hforgeSupp⟩ : (keys, honestTok, pairs, tok') ∈ support joint ∧
        forge ∈ support (extractChainForgery S alg (keys g.castSucc).1 tok' g) := by
      simp only [jointAt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨t, ht, f, hfs, heq⟩
      cases heq; exact ⟨ht, hfs⟩
    let rootPk : PublicKey := ⟨alg, (keys ⟨0, by omega⟩).1⟩
    let pk_g : PublicKey := ⟨alg, (keys g.castSucc).1⟩
    have hwin : verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
        ((g.val ≤ tok'.blocks.size ∧
          blockKey rootPk tok' g.val = pk_g ∧
          ∃ msg, blockPayloadAt tok' g.val = .ok msg ∧ msg ≠ (pairs g).1) ∨
         (g.val = tok'.blocks.size + 1 ∧
          tok'.lastBlock.nextKey = pk_g ∧
          match tok'.proof with
          | .finalSignature _ =>
              Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature ≠ (pairs g).1
          | .nextSecret _ => True)) := by
      rw [chainForgeAt, decide_eq_true_eq] at hf; exact hf
    obtain ⟨hver, hcases⟩ := hwin
    have hvalid := (verifyChain_ok_iff S rootPk tok' true).mp hver
    cases hcases with
    | inl hblk =>
        obtain ⟨hle, hkey, msg, hmsg, hne⟩ := hblk
        obtain ⟨msg', hmsg', hv⟩ := hvalid.2.1 g.val hle
        rw [hmsg] at hmsg'; cases hmsg'
        rw [hkey] at hv
        simp only [extractChainForgery, hle, ↓reduceIte, hmsg, support_pure, Set.mem_singleton_iff] at hforgeSupp
        subst hforgeSupp
        have hnotQ := wasQueried_singleton_eq_false (σ := (pairs g).2) hne.symm
        dsimp only [pk_g] at hv
        simp [redCheck, hnotQ, hv]
    | inr htrunc =>
        obtain ⟨heqSz, hlastKey, hproof⟩ := htrunc
        have hnotLe : ¬ (g.val ≤ tok'.blocks.size) := by omega
        cases hpr : tok'.proof with
        | finalSignature finalSig =>
            rw [hpr] at hproof
            have hsealVer := hvalid.2.2.2
            rw [hpr, hlastKey] at hsealVer
            simp only [extractChainForgery, hnotLe, ↓reduceIte, hpr, support_pure, Set.mem_singleton_iff] at hforgeSupp
            subst hforgeSupp
            have hnotQ := wasQueried_singleton_eq_false (σ := (pairs g).2) hproof.symm
            simp only [redCheck, hnotQ]
            rw [hlastKey] at hnotQ ⊢
            dsimp only [pk_g] at hsealVer
            exact hsealVer
        | nextSecret sk' =>
            have hpkEq := hvalid.2.2.2
            rw [hpr, hlastKey] at hpkEq
            simp only [pk_g] at hpkEq
            simp only [extractChainForgery, hnotLe, ↓reduceIte, hpr, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hforgeSupp
            rcases hforgeSupp with ⟨σ, hσ, rfl⟩
            have hpairNe : (pairs g).1 ≠ ByteArray.empty := by
              simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at htSupp
              rcases htSupp with ⟨keys', _, ⟨ht', pairs'⟩, hbc, tok'', _, heq⟩
              cases heq
              exact buildChainPrefix_pair_nonempty S alg L blockDatas keys L (Nat.le_refl L) ht' pairs' hbc g
            have hnotQ := wasQueried_singleton_eq_false (σ := (pairs g).2) hpairNe
            have hver' := hSignFromSk (keys g.castSucc).1 sk' hpkEq ByteArray.empty σ hσ
            simp [redCheck, hnotQ, hver']
  -- Step 3: Finite union bound over `g : Fin (L + 1)` and cancel `(L + 1)`
  have hUnion :
      chainForgeAdvantage S alg L blockDatas adv ≤
        ∑ g : Fin (L + 1), 𝒟[joint >>= fun t => pure (chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 g)] {true} := by
    rw [chainForgeAdvantage, ProbCompRuntime.probComp_evalDist,
      show chainForgeExperiment S alg L blockDatas adv =
        (joint >>= fun t => pure (decide (∃ k : Fin (L + 1), chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 k = true))) by
        simp [chainForgeExperiment, joint]]
    exact evalDist_exists_fin_le_sum joint (fun t k => chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 k)
  rw [hRedAvg]
  calc chainForgeAdvantage S alg L blockDatas adv
      ≤ ∑ g : Fin (L + 1), 𝒟[joint >>= fun t => pure (chainForgeAt S alg L t.1 t.2.2.1 t.2.2.2 g)] {true} := hUnion
    _ ≤ ∑ g : Fin (L + 1), 𝒟[jointAt g >>= fun p => pure (redCheck g p)] {true} :=
        Finset.sum_le_sum fun g _ => hAtLe g
    _ = (L + 1 : ℝ≥0∞) *
          ((∑ g : Fin (L + 1), 𝒟[jointAt g >>= fun p => pure (redCheck g p)] {true}) / (L + 1 : ℝ≥0∞)) := by
        rw [ENNReal.mul_div_cancel (by positivity) (by simp)]

/-! ## 2. Prefix Extraction & Deterministic Third-Party Forgery Extraction -/

private lemma sampleKeyVec_mem_support (samp : ProbComp (ByteArray × ByteArray)) :
    ∀ (n : ℕ) {keys : Fin n → ByteArray × ByteArray},
      keys ∈ support (sampleKeyVec n samp) → ∀ j : Fin n, keys j ∈ support samp
  | 0, _, _, j => j.elim0
  | n + 1, keys, hsupp, j => by
      simp only [sampleKeyVec, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨x, hx, f, hf, rfl⟩
      refine Fin.cases ?_ ?_ j
      · simpa using hx
      · intro j'; simpa using sampleKeyVec_mem_support samp n hf j'

private lemma buildChainPrefix_spec (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray) (keys : Fin (L + 2) → ByteArray × ByteArray) :
    ∀ (m : ℕ) (hm : m ≤ L) {tok : RawToken} {pairs : Fin (m + 1) → ByteArray × Signature},
      (tok, pairs) ∈ support (buildChainPrefix S alg L blockDatas keys m hm) →
      tok.lastBlock.signature = (pairs ⟨m, by omega⟩).2 ∧
      (pairs ⟨0, by omega⟩).1 =
        Payload.blockPayloadV1 (blockDatas ⟨0, by omega⟩) ⟨alg, (keys ⟨1, by omega⟩).1⟩ none none ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ m),
        (pairs ⟨j + 1, by omega⟩).1 =
          Payload.blockPayloadV1 (blockDatas ⟨j + 1, by omega⟩)
            ⟨alg, (keys ⟨j + 2, by omega⟩).1⟩ (some (pairs ⟨j, by omega⟩).2) none) ∧
      (∀ j : Fin (m + 1),
        (pairs j).2 ∈ support ((S.algOf alg).sign (keys ⟨j.val, by omega⟩).1 (keys ⟨j.val, by omega⟩).2 (pairs j).1))
  | 0, hm, tok, pairs, hsupp => by
      simp only [buildChainPrefix, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨sig, hsig, heq⟩
      cases heq
      refine ⟨rfl, rfl, fun j hj => by omega, fun j => ?_⟩
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hj0
      exact hsig
  | m + 1, hm, tok, pairs, hsupp => by
      simp only [buildChainPrefix, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨⟨tok0, pairs0⟩, hbc, sig, hsig, heq⟩
      cases heq
      obtain ⟨hlast0, h0, hsucc, hsign⟩ := buildChainPrefix_spec S alg L blockDatas keys m (by omega) hbc
      let nextPk : PublicKey := ⟨alg, (keys ⟨m + 2, by omega⟩).1⟩
      let msg := Payload.blockPayloadV1 (blockDatas ⟨m + 1, by omega⟩) nextPk (some tok0.lastBlock.signature) none
      let newBlk : SignedBlock := {
        block := blockDatas ⟨m + 1, by omega⟩, nextKey := nextPk, signature := sig, version := 1
      }
      have hlast' : ({ tok0 with
          blocks := tok0.blocks.push newBlk
          proof := .nextSecret (keys (Fin.last (L + 1))).2 } : RawToken).lastBlock = newBlk := by
        rw [lastBlock_eq_blockAt]; simp [blockAt]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ({ tok0 with
            blocks := tok0.blocks.push newBlk
            proof := .nextSecret (keys (Fin.last (L + 1))).2 } : RawToken).lastBlock.signature =
            ((Fin.snoc pairs0 (msg, sig) : Fin (m + 2) → ByteArray × Signature) ⟨m + 1, by omega⟩).2
        rw [hlast']
        simp [Fin.snoc, newBlk]
      · have hsnoc0 : (Fin.snoc pairs0 (msg, sig) : Fin (m + 2) → ByteArray × Signature) ⟨0, by omega⟩ =
            pairs0 ⟨0, by omega⟩ := by
          simp [Fin.snoc]
        rw [hsnoc0]; exact h0
      · intro j hj
        by_cases heq_j : j = m
        · subst heq_j
          have h1 : (Fin.snoc pairs0 (msg, sig) : Fin (j + 2) → ByteArray × Signature) ⟨j + 1, by omega⟩ =
              (msg, sig) := by simp [Fin.snoc]
          have h2 : (Fin.snoc pairs0 (msg, sig) : Fin (j + 2) → ByteArray × Signature) ⟨j, by omega⟩ =
              pairs0 ⟨j, by omega⟩ := by simp [Fin.snoc]
          rw [h1, h2]
          dsimp only [msg, nextPk]
          rw [hlast0]
        · have hjlt : j + 1 < m + 1 := by omega
          have h1 : (Fin.snoc pairs0 (msg, sig) : Fin (m + 2) → ByteArray × Signature) ⟨j + 1, by omega⟩ =
              pairs0 ⟨j + 1, by omega⟩ := by simp [Fin.snoc, hjlt]
          have h2 : (Fin.snoc pairs0 (msg, sig) : Fin (m + 2) → ByteArray × Signature) ⟨j, by omega⟩ =
              pairs0 ⟨j, by omega⟩ := by simp [Fin.snoc, show j < m + 1 by omega]
          rw [h1, h2]
          exact hsucc j (by omega)
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]; exact hsig
        · intro i
          simp only [Fin.snoc_castSucc]
          exact hsign i

private lemma blockPayload_eq_ok_v1_inv {v : UInt32} {d d₂ : ByteArray} {pk pk₂ : PublicKey}
    {ps : Option Signature} {es : Option Signature} {ps₂ es₂ : Option Signature}
    (hproto : d.size = 0 ∨ d.get! 0 ≠ 0)
    (h : Payload.blockPayload v d pk ps es = .ok (Payload.blockPayloadV1 d₂ pk₂ ps₂ es₂)) :
    v = 1 ∧ Payload.blockPayloadV1 d pk ps es = Payload.blockPayloadV1 d₂ pk₂ ps₂ es₂ := by
  unfold Payload.blockPayload at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · exfalso
        have heq := Except.ok.inj h
        exact blockPayloadV0_ne_blockPayloadV1 d d₂ pk pk₂ ps₂ es₂ hproto heq
    · exact ⟨rfl, Except.ok.inj h⟩
    · cases h

private lemma blockPayloadAt_eq_of_noForge
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (keys : Fin (L + 2) → ByteArray × ByteArray)
    (pairs : Fin (L + 1) → ByteArray × Signature) (tok' : RawToken)
    (hValid : ChainValid S ⟨alg, (keys ⟨0, by omega⟩).1⟩ tok' true)
    (k : Fin (L + 1)) (hle : k.val ≤ tok'.blocks.size)
    (hkey : blockKey ⟨alg, (keys ⟨0, by omega⟩).1⟩ tok' k.val = ⟨alg, (keys k.castSucc).1⟩)
    (hnoF : chainForgeAt S alg L keys pairs tok' k = false) :
    blockPayloadAt tok' k.val = .ok (pairs k).1 := by
  obtain ⟨msg, hmsg, _⟩ := hValid.2.1 k.val hle
  have hEq : msg = (pairs k).1 := by
    by_contra hne
    have htrue : chainForgeAt S alg L keys pairs tok' k = true := by
      rw [chainForgeAt, decide_eq_true_eq]
      exact ⟨(verifyChain_ok_iff S _ tok' true).mpr hValid,
        Or.inl ⟨hle, hkey, msg, hmsg, hne⟩⟩
    rw [hnoF] at htrue; cases htrue
  rw [hmsg, hEq]

/-- **Inductive Prefix Extraction**: if `tok'` verifies under `pk₀`, its block bytes are valid
    Protobuf-framed (`hproto`), honest attenuation datas avoid `\0ALGORITHM`, no adversary block
    extends an honest block by a leading `0` byte, and no honest slot `k : Fin (L + 1)` triggers
    `chainForgeAt`, then `tok'` preserves the exact `(block, nextKey, externalSignature = none)`
    prefix across all `L + 1` blocks without any `NoSublist` hypothesis on signatures or adversary blocks. -/
theorem chain_no_forge_extracts_prefix
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (L : ℕ)
    (blockDatas : Fin (L + 1) → ByteArray)
    (keys : Fin (L + 2) → ByteArray × ByteArray)
    (pairs : Fin (L + 1) → ByteArray × Signature)
    (honestTok : RawToken)
    (hKeys : keys ∈ support (sampleKeyVec (L + 2) (S.algOf alg).keygen))
    (hChain : (honestTok, pairs) ∈ support (buildChainPrefix S alg L blockDatas keys L (Nat.le_refl L)))
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (tok' : RawToken)
    (hver : verifyChain S.toSignatureSuite ⟨alg, (keys ⟨0, by omega⟩).1⟩ tok' true = .ok ())
    (hproto : ∀ i ≤ tok'.blocks.size, (blockAt tok' i).block.size = 0 ∨ (blockAt tok' i).block.get! 0 ≠ 0)
    (hnoAlg : ∀ k : Fin (L + 1), 1 ≤ k.val → NoSublist (tagPrefixList "ALGORITHM") (blockDatas k).data.toList)
    (hnoZeroExt : ∀ k : Fin (L + 1), 1 ≤ k.val → k.val ≤ tok'.blocks.size →
      ∀ rest, (blockAt tok' k.val).block.data.toList ≠ (blockDatas k).data.toList ++ 0 :: rest)
    (hnoForge : ∀ k : Fin (L + 1), chainForgeAt S alg L keys pairs tok' k = false) :
    L ≤ tok'.blocks.size ∧
      ∀ k : Fin (L + 1),
        (blockAt tok' k.val).block = blockDatas k ∧
        (blockAt tok' k.val).nextKey = ⟨alg, (keys ⟨k.val + 1, by omega⟩).1⟩ ∧
        (blockAt tok' k.val).externalSignature = none := by
  let rootPk : PublicKey := ⟨alg, (keys ⟨0, by omega⟩).1⟩
  have hValid : ChainValid S rootPk tok' true := (verifyChain_ok_iff S rootPk tok' true).mp hver
  obtain ⟨_, hPair0, hPairSucc, hPairSign⟩ := buildChainPrefix_spec S alg L blockDatas keys L (Nat.le_refl L) hChain
  have hKeySize : ∀ j : Fin (L + 2), (keys j).1.size = alg.publicKeySize :=
    fun j => S.keygen_pk_size alg (sampleKeyVec_mem_support _ _ hKeys j)
  have hHonestSigValid : ∀ j : Fin (L + 1), validateSignature alg (pairs j).2 = .ok () := by
    intro j
    have hkp := sampleKeyVec_mem_support _ _ hKeys ⟨j.val, by omega⟩
    have hpub := S.keygen_pk alg _ hkp
    have hvf := hSignFromSk _ _ hpub _ _ (hPairSign j)
    exact S.verify_sig_valid alg _ _ _ hvf
  have hInd : ∀ m (hm : m ≤ L),
      m ≤ tok'.blocks.size ∧
        ∀ (j : ℕ) (hj : j ≤ m),
          (blockAt tok' j).block = blockDatas ⟨j, by omega⟩ ∧
          (blockAt tok' j).nextKey = ⟨alg, (keys ⟨j + 1, by omega⟩).1⟩ ∧
          (blockAt tok' j).externalSignature = none := by
    intro m
    induction m with
    | zero =>
        intro hm
        refine ⟨Nat.zero_le _, fun j hj => ?_⟩
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        have hpay := blockPayloadAt_eq_of_noForge S alg L keys pairs tok' hValid ⟨0, by omega⟩
          (Nat.zero_le _) rfl (hnoForge ⟨0, by omega⟩)
        rw [hPair0] at hpay
        have hExt0 : tok'.authority.externalSignature = none := hValid.1.2
        have hpay0 : Payload.blockPayload tok'.authority.version tok'.authority.block
            tok'.authority.nextKey none none =
            .ok (Payload.blockPayloadV1 (blockDatas ⟨0, by omega⟩) ⟨alg, (keys ⟨1, by omega⟩).1⟩ none none) := by
          simpa [blockPayloadAt, blockAt, prevSigAt, hExt0] using hpay
        obtain ⟨_, hv1⟩ := blockPayload_eq_ok_v1_inv (hproto 0 (Nat.zero_le _)) hpay0
        obtain ⟨hblk, hnk⟩ := blockPayloadV1_auth_injective hValid.authority_nextKey_size
          (hKeySize ⟨1, by omega⟩) hv1
        exact ⟨hblk, hnk, hExt0⟩
    | succ m ih =>
        intro hm1
        obtain ⟨hmSz, hPref⟩ := ih (by omega)
        have hm1Key : blockKey rootPk tok' (m + 1) = ⟨alg, (keys ⟨m + 1, by omega⟩).1⟩ := by
          rw [blockKey_succ]; exact (hPref m (Nat.le_refl m)).2.1
        have hm1Sz : m + 1 ≤ tok'.blocks.size := by
          by_contra hnot
          have hszEq : tok'.blocks.size = m := by omega
          have hlastKey : tok'.lastBlock.nextKey = ⟨alg, (keys ⟨m + 1, by omega⟩).1⟩ := by
            rw [lastBlock_eq_blockAt, hszEq]; exact (hPref m (Nat.le_refl m)).2.1
          have htrue : chainForgeAt S alg L keys pairs tok' ⟨m + 1, by omega⟩ = true := by
            rw [chainForgeAt, decide_eq_true_eq]
            refine ⟨hver, Or.inr ⟨by simp [hszEq], hlastKey, ?_⟩⟩
            cases tok'.proof with
            | nextSecret _ => trivial
            | finalSignature _ =>
                rw [hPairSucc m (by omega)]
                exact sealPayload_ne_blockPayloadV1 _ _ _ _ _ _ _
                  (by rw [lastBlock_eq_blockAt, hszEq]; exact hproto m hmSz)
          rw [hnoForge ⟨m + 1, by omega⟩] at htrue
          cases htrue
        have hpay := blockPayloadAt_eq_of_noForge S alg L keys pairs tok' hValid ⟨m + 1, by omega⟩
          hm1Sz hm1Key (hnoForge ⟨m + 1, by omega⟩)
        rw [hPairSucc m (by omega)] at hpay
        have hpay1 : Payload.blockPayload (blockAt tok' (m + 1)).version (blockAt tok' (m + 1)).block
            (blockAt tok' (m + 1)).nextKey (some (blockAt tok' m).signature)
            ((blockAt tok' (m + 1)).externalSignature.map (·.signature)) =
            .ok (Payload.blockPayloadV1 (blockDatas ⟨m + 1, by omega⟩)
              ⟨alg, (keys ⟨m + 2, by omega⟩).1⟩ (some (pairs ⟨m, by omega⟩).2) none) := by
          simpa [blockPayloadAt, prevSigAt_succ] using hpay
        obtain ⟨_, hv1⟩ := blockPayload_eq_ok_v1_inv (hproto (m + 1) hm1Sz) hpay1
        have hBlkKeyAlgM : (blockKey rootPk tok' m).algorithm = alg := by
          cases m with
          | zero => rfl
          | succ m' =>
              rw [blockKey_succ, (hPref m' (by omega)).2.1]
        have hsig1 : validateSignature alg (blockAt tok' m).signature = .ok () := by
          have := hValid.signature_valid hmSz
          rwa [hBlkKeyAlgM] at this
        have hsig2 : validateSignature alg (pairs ⟨m, by omega⟩).2 = .ok () :=
          hHonestSigValid ⟨m, by omega⟩
        let k1 : Fin (L + 1) := ⟨m + 1, by omega⟩
        obtain ⟨hblk, hnk, _, hes⟩ := blockPayloadV1_injective_att_noExt alg
          (hnoAlg k1 (Nat.succ_pos m))
          (hnoZeroExt k1 (Nat.succ_pos m) hm1Sz)
          (hValid.nextKey_size hm1Sz)
          (hKeySize ⟨m + 2, by omega⟩)
          hsig1 hsig2 hv1
        have hesNone : (blockAt tok' (m + 1)).externalSignature = none :=
          Option.map_eq_none_iff.mp hes
        refine ⟨hm1Sz, fun j hj => ?_⟩
        by_cases hjeq : j = m + 1
        · subst hjeq; exact ⟨hblk, hnk, hesNone⟩
        · exact hPref j (by omega)
  obtain ⟨hL, hAll⟩ := hInd L (Nat.le_refl L)
  exact ⟨hL, fun k => hAll k.val (Nat.le_of_lt_succ k.isLt)⟩

/-- Return the smallest block index `1 ≤ i ≤ tok.blocks.size` carrying an external signature
    under `extPk` whose `(blockData, prevSig)` pair is absent from `queried`. -/
def findFirstUnqueriedExtBlock (extPk : PublicKey)
    (queried : List (ByteArray × Signature)) (tok : RawToken) : Option Nat :=
  (List.range' 1 tok.blocks.size 1).find? fun i =>
    match (blockAt tok i).externalSignature, prevSigAt tok i with
    | some ext, some ps =>
        ext.publicKey == extPk &&
        !queried.any (fun q => q.1 == (blockAt tok i).block && q.2 == ps)
    | _, _ => false

/-- Extract `(externalPayloadV1 blk.block ps, ext.signature)` for the first unqueried
    `extPk`-signed block in `tok`, or `(ByteArray.empty, ByteArray.empty)` if none exists. -/
def extractFirstUnqueriedExtForgery (extPk : PublicKey)
    (queried : List (ByteArray × Signature)) (tok : RawToken) : ByteArray × Signature :=
  match findFirstUnqueriedExtBlock extPk queried tok with
  | none => (ByteArray.empty, ByteArray.empty)
  | some idx =>
      match (blockAt tok idx).externalSignature, prevSigAt tok idx with
      | some ext, some ps => (Payload.externalPayloadV1 (blockAt tok idx).block ps, ext.signature)
      | _, _ => (ByteArray.empty, ByteArray.empty)

/-- Completeness and soundness of `findFirstUnqueriedExtBlock`. -/
theorem findFirstUnqueriedExtBlock_spec (extPk : PublicKey)
    (queried : List (ByteArray × Signature)) (tok : RawToken)
    (hex : ∃ m, 1 ≤ m ∧ m ≤ tok.blocks.size ∧
      ∃ ext ps, (blockAt tok m).externalSignature = some ext ∧
        ext.publicKey = extPk ∧
        prevSigAt tok m = some ps ∧
        ((blockAt tok m).block, ps) ∉ queried) :
    ∃ idx, findFirstUnqueriedExtBlock extPk queried tok = some idx ∧
      1 ≤ idx ∧ idx ≤ tok.blocks.size ∧
      ∃ ext ps, (blockAt tok idx).externalSignature = some ext ∧
        ext.publicKey = extPk ∧
        prevSigAt tok idx = some ps ∧
        ((blockAt tok idx).block, ps) ∉ queried := by
  let pred : Nat → Bool := fun i =>
    match (blockAt tok i).externalSignature, prevSigAt tok i with
    | some ext, some ps =>
        ext.publicKey == extPk &&
        !queried.any (fun q => q.1 == (blockAt tok i).block && q.2 == ps)
    | _, _ => false
  have hmem : ∃ m ∈ List.range' 1 tok.blocks.size 1, pred m = true := by
    obtain ⟨m, h1, h2, ext, ps, hext, hpk, hps, hnotq⟩ := hex
    refine ⟨m, ?_, ?_⟩
    · rw [List.mem_range'_1]; omega
    · simp only [pred, hext, hps, hpk, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
        List.any_eq_false]
      intro q hq
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro hd hp
      exact hnotq (by cases q; simp at hd hp; subst hd; subst hp; exact hq)
  have hisSome : ((List.range' 1 tok.blocks.size 1).find? pred).isSome = true := by
    rw [List.find?_isSome]; exact hmem
  cases hfind : (List.range' 1 tok.blocks.size 1).find? pred with
  | none => simp [hfind] at hisSome
  | some idx =>
      have hidxMem : idx ∈ List.range' 1 tok.blocks.size 1 := List.mem_of_find?_eq_some hfind
      rw [List.mem_range'_1] at hidxMem
      have hpred : pred idx = true := List.find?_some hfind
      refine ⟨idx, hfind, by omega, by omega, ?_⟩
      cases hext : (blockAt tok idx).externalSignature with
      | none => simp [pred, hext] at hpred
      | some ext =>
        cases hps : prevSigAt tok idx with
        | none => simp [pred, hext, hps] at hpred
        | some ps =>
            simp only [pred, hext, hps, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
              List.any_eq_false] at hpred
            refine ⟨ext, ps, rfl, hpred.1, rfl, fun hq => ?_⟩
            have := hpred.2 ((blockAt tok idx).block, ps) hq
            simp at this

/-! ## 3. Model 1: Adaptive Multi-Token Root Minting + Third-Party Oracle (`1× + 1×` EUF-CMA) -/

/-- Request to mint a fresh root-signed authority token with `authData` and `nextAlg`. -/
abbrev RootMintReq := ByteArray × Algorithm

/-- Adaptive root-token minting oracle returning `some tok` when admitted, `none` otherwise. -/
abbrev RootMintOracleSpec : OracleSpec RootMintReq := RootMintReq →ₒ Option RawToken

/-- Adversary with adaptive access to both root-token minting and third-party signing oracles. -/
structure AdaptiveRootAndThirdPartyAdversary where
  main (rootPk extPk : ByteArray) :
    OracleComp (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec)) RawToken

private structure RootAndTpState where
  mintedAuth : List ByteArray
  tpQueried  : List (ByteArray × Signature)
  rootLog    : QueryLog (ByteArray →ₒ ByteArray)
  tpLog      : QueryLog (ByteArray →ₒ ByteArray)

private def rootAndTpRealLoggedImpl (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk extPk extSk : ByteArray) :
    QueryImpl (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
      (StateT RootAndTpState ProbComp) :=
  let hMint : QueryImpl RootMintOracleSpec (StateT RootAndTpState ProbComp) :=
    ⟨fun req st => do
      let (authData, nextAlg) := req
      if admissibleMint authData then
        let (nextPk, nextSk) ← (S.algOf nextAlg).keygen
        let msg := Payload.blockPayloadV1 authData ⟨nextAlg, nextPk⟩ none none
        let sig ← (S.algOf alg).sign rootPk rootSk msg
        let tok : RawToken := {
          authority := { block := authData, nextKey := ⟨nextAlg, nextPk⟩, signature := sig, version := 1 }
          blocks := #[]
          proof := .nextSecret nextSk
        }
        pure (some tok, { st with
          mintedAuth := st.mintedAuth ++ [authData]
          rootLog := st.rootLog ++ [⟨msg, sig⟩] })
      else pure (none, st)⟩
  let hTp : QueryImpl ThirdPartyOracleSpec (StateT RootAndTpState ProbComp) :=
    ⟨fun q st => do
      if admissible3P q then
        let sig ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2)
        pure (sig, { st with
          tpQueried := st.tpQueried ++ [q]
          tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 q.1 q.2, sig⟩] })
      else pure (ByteArray.empty, st)⟩
  (QueryImpl.id' unifSpec).liftTarget (StateT RootAndTpState ProbComp) + (hMint + hTp)

private def rootMintSimImpl (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (extPk extSk : ByteArray) :
    QueryImpl (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
      (StateT (List ByteArray × List (ByteArray × Signature))
        (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
  let hMint : QueryImpl RootMintOracleSpec
      (StateT (List ByteArray × List (ByteArray × Signature))
        (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
    ⟨fun req st => do
      let (authData, nextAlg) := req
      if admissibleMint authData then
        let (nextPk, nextSk) ← liftProb (S.algOf nextAlg).keygen
        let msg := Payload.blockPayloadV1 authData ⟨nextAlg, nextPk⟩ none none
        let sig ← signQuery msg
        let tok : RawToken := {
          authority := { block := authData, nextKey := ⟨nextAlg, nextPk⟩, signature := sig, version := 1 }
          blocks := #[]
          proof := .nextSecret nextSk
        }
        pure (some tok, (st.1 ++ [authData], st.2))
      else pure (none, st)⟩
  let hTp : QueryImpl ThirdPartyOracleSpec
      (StateT (List ByteArray × List (ByteArray × Signature))
        (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
    ⟨fun q st => do
      if admissible3P q then
        let sig ← liftProb ((S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2))
        pure (sig, (st.1, st.2 ++ [q]))
      else pure (ByteArray.empty, st)⟩
  (QueryImpl.id' unifSpec).liftTarget
    (StateT (List ByteArray × List (ByteArray × Signature))
      (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) + (hMint + hTp)

private def rootTpSimImpl (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk : ByteArray) :
    QueryImpl (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
      (StateT (List ByteArray × List (ByteArray × Signature))
        (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
  let hMint : QueryImpl RootMintOracleSpec
      (StateT (List ByteArray × List (ByteArray × Signature))
        (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
    ⟨fun req st => do
      let (authData, nextAlg) := req
      if admissibleMint authData then
        let (nextPk, nextSk) ← liftProb (S.algOf nextAlg).keygen
        let msg := Payload.blockPayloadV1 authData ⟨nextAlg, nextPk⟩ none none
        let sig ← liftProb ((S.algOf alg).sign rootPk rootSk msg)
        let tok : RawToken := {
          authority := { block := authData, nextKey := ⟨nextAlg, nextPk⟩, signature := sig, version := 1 }
          blocks := #[]
          proof := .nextSecret nextSk
        }
        pure (some tok, (st.1 ++ [authData], st.2))
      else pure (none, st)⟩
  let hTp : QueryImpl ThirdPartyOracleSpec
      (StateT (List ByteArray × List (ByteArray × Signature))
        (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
    ⟨fun q st => do
      if admissible3P q then
        let sig ← signQuery (Payload.externalPayloadV1 q.1 q.2)
        pure (sig, (st.1, st.2 ++ [q]))
      else pure (ByteArray.empty, st)⟩
  (QueryImpl.id' unifSpec).liftTarget
    (StateT (List ByteArray × List (ByteArray × Signature))
      (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) + (hMint + hTp)

private lemma simulateQ_rootAndTpReal_inl (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk extPk extSk : ByteArray) (n : ℕ) (st : RootAndTpState) :
    (simulateQ (rootAndTpRealLoggedImpl S alg extAlg admissibleMint admissible3P
        rootPk rootSk extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inl n)))).run st =
    (·, st) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl

private lemma simulateQ_rootAndTpReal_mint (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk extPk extSk : ByteArray) (req : RootMintReq) (st : RootAndTpState) :
    (simulateQ (rootAndTpRealLoggedImpl S alg extAlg admissibleMint admissible3P
        rootPk rootSk extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inl req))))).run st =
    (if admissibleMint req.1 then do
      let (nextPk, nextSk) ← (S.algOf req.2).keygen
      let msg := Payload.blockPayloadV1 req.1 ⟨req.2, nextPk⟩ none none
      let sig ← (S.algOf alg).sign rootPk rootSk msg
      let tok : RawToken := {
        authority := { block := req.1, nextKey := ⟨req.2, nextPk⟩, signature := sig, version := 1 }
        blocks := #[]
        proof := .nextSecret nextSk
      }
      pure (some tok, { st with
        mintedAuth := st.mintedAuth ++ [req.1]
        rootLog := st.rootLog ++ [⟨msg, sig⟩] })
    else pure (none, st)) := by
  simp [simulateQ_query, OracleSpec.query, rootAndTpRealLoggedImpl, StateT.run]

private lemma simulateQ_rootAndTpReal_tp (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk extPk extSk : ByteArray) (q : ByteArray × Signature) (st : RootAndTpState) :
    (simulateQ (rootAndTpRealLoggedImpl S alg extAlg admissibleMint admissible3P
        rootPk rootSk extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inr q))))).run st =
    (if admissible3P q then do
      let sig ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2)
      pure (sig, { st with
        tpQueried := st.tpQueried ++ [q]
        tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 q.1 q.2, sig⟩] })
    else pure (ByteArray.empty, st)) := by
  simp [simulateQ_query, OracleSpec.query, rootAndTpRealLoggedImpl, StateT.run]

private lemma simulateQ_rootMintSim_inl (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (extPk extSk : ByteArray) (n : ℕ) (st : List ByteArray × List (ByteArray × Signature)) :
    (simulateQ (rootMintSimImpl S extAlg admissibleMint admissible3P extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inl n)))).run st =
    (·, st) <$> liftProb (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl

private lemma simulateQ_rootMintSim_mint (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (extPk extSk : ByteArray) (req : RootMintReq) (st : List ByteArray × List (ByteArray × Signature)) :
    (simulateQ (rootMintSimImpl S extAlg admissibleMint admissible3P extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inl req))))).run st =
    (if admissibleMint req.1 then do
      let (nextPk, nextSk) ← liftProb (S.algOf req.2).keygen
      let msg := Payload.blockPayloadV1 req.1 ⟨req.2, nextPk⟩ none none
      let sig ← signQuery msg
      let tok : RawToken := {
        authority := { block := req.1, nextKey := ⟨req.2, nextPk⟩, signature := sig, version := 1 }
        blocks := #[]
        proof := .nextSecret nextSk
      }
      pure (some tok, (st.1 ++ [req.1], st.2))
    else pure (none, st)) := by
  simp [simulateQ_query, OracleSpec.query, rootMintSimImpl, StateT.run]

private lemma simulateQ_rootMintSim_tp (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (extPk extSk : ByteArray) (q : ByteArray × Signature) (st : List ByteArray × List (ByteArray × Signature)) :
    (simulateQ (rootMintSimImpl S extAlg admissibleMint admissible3P extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inr q))))).run st =
    (if admissible3P q then do
      let sig ← liftProb ((S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2))
      pure (sig, (st.1, st.2 ++ [q]))
    else pure (ByteArray.empty, st)) := by
  simp [simulateQ_query, OracleSpec.query, rootMintSimImpl, StateT.run]

private lemma simulateQ_rootTpSim_inl (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk : ByteArray) (n : ℕ) (st : List ByteArray × List (ByteArray × Signature)) :
    (simulateQ (rootTpSimImpl S alg admissibleMint admissible3P rootPk rootSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inl n)))).run st =
    (·, st) <$> liftProb (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl

private lemma simulateQ_rootTpSim_mint (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk : ByteArray) (req : RootMintReq) (st : List ByteArray × List (ByteArray × Signature)) :
    (simulateQ (rootTpSimImpl S alg admissibleMint admissible3P rootPk rootSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inl req))))).run st =
    (if admissibleMint req.1 then do
      let (nextPk, nextSk) ← liftProb (S.algOf req.2).keygen
      let msg := Payload.blockPayloadV1 req.1 ⟨req.2, nextPk⟩ none none
      let sig ← liftProb ((S.algOf alg).sign rootPk rootSk msg)
      let tok : RawToken := {
        authority := { block := req.1, nextKey := ⟨req.2, nextPk⟩, signature := sig, version := 1 }
        blocks := #[]
        proof := .nextSecret nextSk
      }
      pure (some tok, (st.1 ++ [req.1], st.2))
    else pure (none, st)) := by
  simp [simulateQ_query, OracleSpec.query, rootTpSimImpl, StateT.run]

private lemma simulateQ_rootTpSim_tp (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk : ByteArray) (q : ByteArray × Signature) (st : List ByteArray × List (ByteArray × Signature)) :
    (simulateQ (rootTpSimImpl S alg admissibleMint admissible3P rootPk rootSk)
      (liftM (OracleSpec.query (spec := unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inr q))))).run st =
    (if admissible3P q then do
      let sig ← signQuery (Payload.externalPayloadV1 q.1 q.2)
      pure (sig, (st.1, st.2 ++ [q]))
    else pure (ByteArray.empty, st)) := by
  simp [simulateQ_query, OracleSpec.query, rootTpSimImpl, StateT.run]

private lemma rootAndTpRealLogged_inv (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk extPk extSk : ByteArray)
    {α : Type} (oa : OracleComp (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec)) α) :
    ∀ (st : RootAndTpState),
      (∀ d ∈ st.mintedAuth, admissibleMint d = true) →
      (∀ e ∈ st.rootLog, ∃ d pk, d ∈ st.mintedAuth ∧ admissibleMint d = true ∧
        pk.bytes.size = pk.algorithm.publicKeySize ∧ e.1 = Payload.blockPayloadV1 d pk none none) →
      (∀ q ∈ st.tpQueried, admissible3P q = true) →
      (∀ e ∈ st.tpLog, ∃ q ∈ st.tpQueried, admissible3P q = true ∧
        e.1 = Payload.externalPayloadV1 q.1 q.2) →
      ∀ {a st'},
        (a, st') ∈ support ((simulateQ (rootAndTpRealLoggedImpl S alg extAlg
          admissibleMint admissible3P rootPk rootSk extPk extSk) oa).run st) →
        (∀ d ∈ st'.mintedAuth, admissibleMint d = true) ∧
        (∀ e ∈ st'.rootLog, ∃ d pk, d ∈ st'.mintedAuth ∧ admissibleMint d = true ∧
          pk.bytes.size = pk.algorithm.publicKeySize ∧ e.1 = Payload.blockPayloadV1 d pk none none) ∧
        (∀ q ∈ st'.tpQueried, admissible3P q = true) ∧
        (∀ e ∈ st'.tpLog, ∃ q ∈ st'.tpQueried, admissible3P q = true ∧
          e.1 = Payload.externalPayloadV1 q.1 q.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st h1 h2 h3 h4 a' st' hsupp
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsupp
      cases hsupp
      exact ⟨h1, h2, h3, h4⟩
  | query_bind q k ih =>
      intro st h1 h2 h3 h4 a' st' hsupp
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨⟨r, st₁⟩, hr, hrest⟩
      refine ih r st₁ ?_ ?_ ?_ ?_ hrest
      all_goals
        cases q with
        | inl n =>
            rw [simulateQ_rootAndTpReal_inl] at hr
            simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hr
            rcases hr with ⟨_, _, heq⟩; cases heq
            first | exact h1 | exact h2 | exact h3 | exact h4
        | inr q' =>
          cases q' with
          | inl req =>
              rcases req with ⟨authData, nextAlg⟩
              rw [simulateQ_rootAndTpReal_mint] at hr
              by_cases hadm : admissibleMint authData = true
              · simp only [hadm, ↓reduceIte, mem_support_bind_iff, support_pure,
                  Set.mem_singleton_iff] at hr
                rcases hr with ⟨⟨nextPk, nextSk⟩, hkp, sig, _, heq⟩
                cases heq
                first
                | (intro d hd
                   simp only [List.mem_append, List.mem_singleton] at hd
                   rcases hd with hd | rfl
                   · exact h1 d hd
                   · exact hadm)
                | (intro e he
                   simp only [List.mem_append, List.mem_singleton] at he
                   rcases he with he | rfl
                   · obtain ⟨d, pk, hdm, hda, hpk, heq⟩ := h2 e he
                     exact ⟨d, pk, List.mem_append_left _ hdm, hda, hpk, heq⟩
                   · exact ⟨authData, ⟨nextAlg, nextPk⟩, List.mem_append_right _ (by simp), hadm,
                       S.keygen_pk_size nextAlg hkp, rfl⟩)
                | exact h3
                | exact h4
              · simp only [hadm, Bool.false_eq_true, ↓reduceIte, support_pure,
                  Set.mem_singleton_iff] at hr
                cases hr
                first | exact h1 | exact h2 | exact h3 | exact h4
          | inr tpReq =>
              rw [simulateQ_rootAndTpReal_tp] at hr
              by_cases hadm : admissible3P tpReq = true
              · simp only [hadm, ↓reduceIte, mem_support_bind_iff, support_pure,
                  Set.mem_singleton_iff] at hr
                rcases hr with ⟨sig, _, heq⟩
                cases heq
                first
                | exact h1
                | exact h2
                | (intro q hq
                   simp only [List.mem_append, List.mem_singleton] at hq
                   rcases hq with hq | rfl
                   · exact h3 q hq
                   · exact hadm)
                | (intro e he
                   simp only [List.mem_append, List.mem_singleton] at he
                   rcases he with he | rfl
                   · obtain ⟨q, hqm, hqa, heq⟩ := h4 e he
                     exact ⟨q, List.mem_append_left _ hqm, hqa, heq⟩
                   · exact ⟨tpReq, List.mem_append_right _ (by simp), hadm, rfl⟩)
              · simp only [hadm, Bool.false_eq_true, ↓reduceIte, support_pure,
                  Set.mem_singleton_iff] at hr
                cases hr
                first | exact h1 | exact h2 | exact h3 | exact h4

private lemma runWithSigningOracle_rootMintSim (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk extPk extSk : ByteArray)
    {α : Type} (oa : OracleComp (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec)) α) :
    ∀ (st : RootAndTpState),
      (do
        let (res, l) ← (S.algOf alg).runWithSigningOracle rootPk rootSk
          ((simulateQ (rootMintSimImpl S extAlg admissibleMint admissible3P extPk extSk) oa).run
            (st.mintedAuth, st.tpQueried))
        pure (res, st.rootLog ++ l)) =
      (fun (a, st') => ((a, (st'.mintedAuth, st'.tpQueried)), st'.rootLog)) <$>
        (simulateQ (rootAndTpRealLoggedImpl S alg extAlg admissibleMint admissible3P
          rootPk rootSk extPk extSk) oa).run st := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st
      simp [StateT.run_pure]
  | query_bind q k ih =>
      intro st
      cases q with
      | inl n =>
          simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
            simulateQ_rootMintSim_inl, simulateQ_rootAndTpReal_inl,
            map_eq_bind_pure_comp, Function.comp_def, runWithSigningOracle_liftProb,
            bind_assoc, pure_bind, List.nil_append]
          refine congrArg (fun f => (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= f) ?_
          funext x
          simpa using ih x st
      | inr q' =>
        cases q' with
        | inl req =>
            rcases req with ⟨authData, nextAlg⟩
            simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
              simulateQ_rootMintSim_mint, simulateQ_rootAndTpReal_mint]
            by_cases hadm : admissibleMint authData = true
            · simp only [hadm, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_liftProb,
                runWithSigningOracle_signQuery, runWithSigningOracle_pure,
                map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
                List.nil_append, List.append_nil]
              refine congrArg (fun f => (S.algOf nextAlg).keygen >>= f) (funext fun ⟨nextPk, nextSk⟩ => ?_)
              refine congrArg (fun f => (S.algOf alg).sign rootPk rootSk _ >>= f) (funext fun sig => ?_)
              simpa [List.append_assoc] using ih _ { st with
                mintedAuth := st.mintedAuth ++ [authData]
                rootLog := st.rootLog ++ [⟨Payload.blockPayloadV1 authData ⟨nextAlg, nextPk⟩ none none, sig⟩] }
            · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWithSigningOracle_pure,
                pure_bind, List.nil_append]
              simpa using ih none st
        | inr tpReq =>
            simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
              simulateQ_rootMintSim_tp, simulateQ_rootAndTpReal_tp]
            by_cases hadm : admissible3P tpReq = true
            · simp only [hadm, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_liftProb,
                runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.nil_append]
              refine congrArg (fun f => (S.algOf extAlg).sign extPk extSk _ >>= f) (funext fun sig => ?_)
              simpa [List.append_assoc] using ih sig { st with
                tpQueried := st.tpQueried ++ [tpReq]
                tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 tpReq.1 tpReq.2, sig⟩] }
            · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWithSigningOracle_pure,
                pure_bind, List.nil_append]
              simpa using ih ByteArray.empty st

private lemma runWithSigningOracle_rootTpSim (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (rootPk rootSk extPk extSk : ByteArray)
    {α : Type} (oa : OracleComp (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec)) α) :
    ∀ (st : RootAndTpState),
      (do
        let (res, l) ← (S.algOf extAlg).runWithSigningOracle extPk extSk
          ((simulateQ (rootTpSimImpl S alg admissibleMint admissible3P rootPk rootSk) oa).run
            (st.mintedAuth, st.tpQueried))
        pure (res, st.tpLog ++ l)) =
      (fun (a, st') => ((a, (st'.mintedAuth, st'.tpQueried)), st'.tpLog)) <$>
        (simulateQ (rootAndTpRealLoggedImpl S alg extAlg admissibleMint admissible3P
          rootPk rootSk extPk extSk) oa).run st := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st
      simp [StateT.run_pure]
  | query_bind q k ih =>
      intro st
      cases q with
      | inl n =>
          simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
            simulateQ_rootTpSim_inl, simulateQ_rootAndTpReal_inl,
            map_eq_bind_pure_comp, Function.comp_def, runWithSigningOracle_liftProb,
            bind_assoc, pure_bind, List.nil_append]
          refine congrArg (fun f => (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= f) ?_
          funext x
          simpa using ih x st
      | inr q' =>
        cases q' with
        | inl req =>
            rcases req with ⟨authData, nextAlg⟩
            simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
              simulateQ_rootTpSim_mint, simulateQ_rootAndTpReal_mint]
            by_cases hadm : admissibleMint authData = true
            · simp only [hadm, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_liftProb,
                runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.nil_append]
              refine congrArg (fun f => (S.algOf nextAlg).keygen >>= f) (funext fun ⟨nextPk, nextSk⟩ => ?_)
              refine congrArg (fun f => (S.algOf alg).sign rootPk rootSk _ >>= f) (funext fun sig => ?_)
              simpa [List.append_assoc] using ih _ { st with
                mintedAuth := st.mintedAuth ++ [authData]
                rootLog := st.rootLog ++ [⟨Payload.blockPayloadV1 authData ⟨nextAlg, nextPk⟩ none none, sig⟩] }
            · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWithSigningOracle_pure,
                pure_bind, List.nil_append]
              simpa using ih none st
        | inr tpReq =>
            simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
              simulateQ_rootTpSim_tp, simulateQ_rootAndTpReal_tp]
            by_cases hadm : admissible3P tpReq = true
            · simp only [hadm, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_signQuery,
                runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.append_nil]
              refine congrArg (fun f => (S.algOf extAlg).sign extPk extSk _ >>= f) (funext fun sig => ?_)
              simpa [List.append_assoc] using ih sig { st with
                tpQueried := st.tpQueried ++ [tpReq]
                tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 tpReq.1 tpReq.2, sig⟩] }
            · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWithSigningOracle_pure,
                pure_bind, List.nil_append]
              simpa using ih ByteArray.empty st

/-- Full transcript generated by the adaptive root-minting + third-party experiment,
    polymorphic in the adversary's output type `α` (e.g., raw serialized `ByteArray`). -/
def adaptiveRootMintAndTpTranscriptGen {α : Type} (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (runAdv : ByteArray → ByteArray →
      OracleComp (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec)) α) :
    ProbComp (ByteArray × ByteArray × List ByteArray × List (ByteArray × Signature) × α) := do
  let (rootPk, rootSk) ← (S.algOf alg).keygen
  let (extPk, extSk) ← (S.algOf extAlg).keygen
  let (a, st) ←
    (simulateQ (rootAndTpRealLoggedImpl S alg extAlg admissibleMint admissible3P
      rootPk rootSk extPk extSk) (runAdv rootPk extPk)).run ⟨[], [], [], []⟩
  pure (rootPk, extPk, st.mintedAuth, st.tpQueried, a)

/-- Full transcript generated by the adaptive root-minting + third-party experiment. -/
def adaptiveRootMintAndTpTranscript (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveRootAndThirdPartyAdversary) :
    ProbComp (ByteArray × ByteArray × List ByteArray × List (ByteArray × Signature) × RawToken) :=
  adaptiveRootMintAndTpTranscriptGen S alg extAlg admissibleMint admissible3P adv.main

/-- Functoriality relating `adaptiveRootMintAndTpTranscript` and `adaptiveRootMintAndTpTranscriptGen`. -/
theorem adaptiveRootMintAndTpTranscript_map_gen {α : Type} (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (runAdv : ByteArray → ByteArray →
      OracleComp (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec)) α)
    (f : α → RawToken) :
    adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P
      ⟨fun r e => f <$> runAdv r e⟩ =
    (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, f t.2.2.2.2)) <$>
      adaptiveRootMintAndTpTranscriptGen S alg extAlg admissibleMint admissible3P runAdv := by
  simp only [adaptiveRootMintAndTpTranscript, adaptiveRootMintAndTpTranscriptGen,
    map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]

/-- Support invariant for `adaptiveRootMintAndTpTranscriptGen`. -/
theorem adaptiveRootMintAndTpTranscriptGen_support_inv {α : Type}
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (runAdv : ByteArray → ByteArray →
      OracleComp (unifSpec + (RootMintOracleSpec + ThirdPartyOracleSpec)) α)
    {rootPk extPk mintedAuth tpQueried a}
    (hsupp : (rootPk, extPk, mintedAuth, tpQueried, a) ∈
      support (adaptiveRootMintAndTpTranscriptGen S alg extAlg admissibleMint admissible3P runAdv)) :
    (∀ d ∈ mintedAuth, admissibleMint d = true) ∧
    (∀ q ∈ tpQueried, admissible3P q = true) := by
  simp only [adaptiveRootMintAndTpTranscriptGen, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hsupp
  rcases hsupp with ⟨⟨rPk, rSk⟩, _, ⟨ePk, eSk⟩, _, ts, hts, heq⟩
  cases heq
  have hinv := rootAndTpRealLogged_inv S alg extAlg admissibleMint admissible3P
    rPk rSk ePk eSk (runAdv rPk ePk) ⟨[], [], [], []⟩
    (by simp) (by simp) (by simp) (by simp) hts
  exact ⟨hinv.1, hinv.2.2.1⟩

/-- Support invariant for `adaptiveRootMintAndTpTranscript`, giving callers direct access to
    admissibility of every minted authority block and every queried third-party pair. -/
theorem adaptiveRootMintAndTpTranscript_support_inv
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveRootAndThirdPartyAdversary)
    {rootPk extPk mintedAuth tpQueried tok'}
    (hsupp : (rootPk, extPk, mintedAuth, tpQueried, tok') ∈
      support (adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv)) :
    (∀ d ∈ mintedAuth, admissibleMint d = true) ∧
    (∀ q ∈ tpQueried, admissible3P q = true) :=
  adaptiveRootMintAndTpTranscriptGen_support_inv S alg extAlg admissibleMint admissible3P
    adv.main hsupp

/-- Root-forgery event in the adaptive root-minting + third-party experiment. -/
def adaptiveRootForgeEvent (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : ByteArray) (mintedAuth : List ByteArray) (tok' : RawToken) : Prop :=
  verifyChain S.toSignatureSuite ⟨alg, rootPk⟩ tok' true = .ok () ∧
  (tok'.authority.block.size = 0 ∨ tok'.authority.block.get! 0 ≠ 0) ∧
  tok'.authority.block ∉ mintedAuth

/-- Third-party forgery/transplant event in the adaptive root-minting + third-party experiment
    (requiring `\0PREVSIG` delimiter-freeness and no leading-zero extension only on admitted queries). -/
def adaptiveRootTpForgeEvent (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (rootPk extPk : ByteArray) (tpQueried : List (ByteArray × Signature)) (tok' : RawToken) : Prop :=
  verifyChain S.toSignatureSuite ⟨alg, rootPk⟩ tok' true = .ok () ∧
  (∀ q ∈ tpQueried,
    NoSublist (tagPrefixList "PREVSIG") q.1.data.toList ∧
    ∀ i, 1 ≤ i → i ≤ tok'.blocks.size → ∀ ext, (blockAt tok' i).externalSignature = some ext →
      ext.publicKey = ⟨extAlg, extPk⟩ →
      ∀ rest, (blockAt tok' i).block.data.toList ≠ q.1.data.toList ++ 0 :: rest) ∧
  ∃ m, 1 ≤ m ∧ m ≤ tok'.blocks.size ∧
    ∃ ext ps, (blockAt tok' m).externalSignature = some ext ∧
      ext.publicKey = ⟨extAlg, extPk⟩ ∧
      prevSigAt tok' m = some ps ∧
      ((blockAt tok' m).block, ps) ∉ tpQueried

/-- Concrete combined winning condition for `adaptive_root_mint_and_tp_unforgeable`. -/
noncomputable def adaptiveRootMintAndTpWin (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (rootPk extPk : ByteArray) (mintedAuth : List ByteArray)
    (tpQueried : List (ByteArray × Signature)) (tok' : RawToken) : Bool :=
  decide (adaptiveRootForgeEvent S alg rootPk mintedAuth tok' ∨
    adaptiveRootTpForgeEvent S alg extAlg rootPk extPk tpQueried tok')

/-- Explicit black-box EUF-CMA reduction against `rootPk` in Model 1. -/
def adaptiveRootMintReduction (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveRootAndThirdPartyAdversary) :
    SignatureAlg.UnforgeableAdversary (S.algOf alg) where
  main rootPk := do
    let (extPk, extSk) ← liftProb (S.algOf extAlg).keygen
    let (tok', _) ← (simulateQ (rootMintSimImpl S extAlg admissibleMint admissible3P extPk extSk)
      (adv.main rootPk extPk)).run ([], [])
    let msg0 := match blockPayloadAt tok' 0 with | .ok m => m | .error _ => ByteArray.empty
    pure (msg0, tok'.authority.signature)

/-- Explicit black-box EUF-CMA reduction against `extPk` in Model 1. -/
def adaptiveRootTpReduction (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveRootAndThirdPartyAdversary) :
    SignatureAlg.UnforgeableAdversary (S.algOf extAlg) where
  main extPk := do
    let (rootPk, rootSk) ← liftProb (S.algOf alg).keygen
    let (tok', (_, tpQueried)) ←
      (simulateQ (rootTpSimImpl S alg admissibleMint admissible3P rootPk rootSk)
        (adv.main rootPk extPk)).run ([], [])
    pure (extractFirstUnqueriedExtForgery ⟨extAlg, extPk⟩ tpQueried tok')

/-- **Reusable Model 1 Bound (`1× + 1×` EUF-CMA)**: for any winning predicate `win` over the
    adaptive root-minting + third-party transcript such that `win = true` implies either a fresh
    root block-0 forgery (`adaptiveRootForgeEvent`) or an unqueried `extPk`-signed block
    (`adaptiveRootTpForgeEvent`), its probability is bounded by the sum of the two EUF-CMA
    advantages (tight `1× + 1×` loss, independent of the number of minted tokens). -/
theorem adaptive_root_mint_and_tp_bound
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveRootAndThirdPartyAdversary)
    (win : ByteArray → ByteArray → List ByteArray → List (ByteArray × Signature) → RawToken → Bool)
    (himp : ∀ rootPk extPk mintedAuth tpQueried tok',
      (rootPk, extPk, mintedAuth, tpQueried, tok') ∈
        support (adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv) →
      win rootPk extPk mintedAuth tpQueried tok' = true →
      adaptiveRootForgeEvent S alg rootPk mintedAuth tok' ∨
        adaptiveRootTpForgeEvent S alg extAlg rootPk extPk tpQueried tok') :
    ProbCompRuntime.probComp.evalDist (do
      let t ← adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv
      pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) {true} ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootMintReduction S alg extAlg admissibleMint admissible3P adv) +
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootTpReduction S alg extAlg admissibleMint admissible3P adv) := by
  let joint : ProbComp (ByteArray × ByteArray × RawToken × RootAndTpState) := do
    let (rootPk, rootSk) ← (S.algOf alg).keygen
    let (extPk, extSk) ← (S.algOf extAlg).keygen
    let (tok', st) ←
      (simulateQ (rootAndTpRealLoggedImpl S alg extAlg admissibleMint admissible3P
        rootPk rootSk extPk extSk) (adv.main rootPk extPk)).run ⟨[], [], [], []⟩
    pure (rootPk, extPk, tok', st)
  let e1 : ByteArray × ByteArray × RawToken × RootAndTpState → Bool :=
    fun t => decide (adaptiveRootForgeEvent S alg t.1 t.2.2.2.mintedAuth t.2.2.1)
  let e2 : ByteArray × ByteArray × RawToken × RootAndTpState → Bool :=
    fun t => decide (adaptiveRootTpForgeEvent S alg extAlg t.1 t.2.1 t.2.2.2.tpQueried t.2.2.1)
  have hWinEq :
      (do
        let t ← adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv
        pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) =
      (joint >>= fun t => pure (win t.1 t.2.1 t.2.2.2.mintedAuth t.2.2.2.tpQueried t.2.2.1)) := by
    simp [adaptiveRootMintAndTpTranscript, adaptiveRootMintAndTpTranscriptGen, joint]
  rw [ProbCompRuntime.probComp_evalDist, hWinEq]
  refine le_trans (evalDist_or_bool_le_add joint
    (fun t => win t.1 t.2.1 t.2.2.2.mintedAuth t.2.2.2.tpQueried t.2.2.1) e1 e2 ?_) ?_
  · rintro ⟨rootPk, extPk, tok', st⟩ hsupp hw
    have htSupp : (rootPk, extPk, st.mintedAuth, st.tpQueried, tok') ∈
        support (adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv) := by
      simp only [joint, adaptiveRootMintAndTpTranscript, adaptiveRootMintAndTpTranscriptGen,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp ⊢
      rcases hsupp with ⟨kpR, hR, kpE, hE, ts, hts, heq⟩
      cases heq
      exact ⟨kpR, hR, kpE, hE, ts, hts, rfl⟩
    simpa [e1, e2] using himp rootPk extPk st.mintedAuth st.tpQueried tok' htSupp hw
  have hBound1 :
      𝒟[joint >>= fun t => pure (e1 t)] {true} ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveRootMintReduction S alg extAlg admissibleMint admissible3P adv) := by
    let g1 : ByteArray × ByteArray × RawToken × RootAndTpState → Bool := fun t =>
      let msg0 := match blockPayloadAt t.2.2.1 0 with | .ok m => m | .error _ => ByteArray.empty
      !QueryLog.wasQueried t.2.2.2.rootLog msg0 && S.verifyFn alg t.1 msg0 t.2.2.1.authority.signature
    have hExp1 :
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveRootMintReduction S alg extAlg admissibleMint admissible3P adv) =
        𝒟[joint >>= fun t => pure (g1 t)] {true} := by
      rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
      refine congrArg (fun (μ : Measure Bool) => μ {true}) (congrArg (fun c => 𝒟[c]) ?_)
      unfold SignatureAlg.unforgeableExperiment adaptiveRootMintReduction
      simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
        runWithSigningOracle_pure, S.verify_eq, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, List.nil_append, List.append_nil, joint, g1]
      congr 1; funext ⟨rootPk, rootSk⟩
      congr 1; funext ⟨extPk, extSk⟩
      have hsim := runWithSigningOracle_rootMintSim S alg extAlg admissibleMint admissible3P
        rootPk rootSk extPk extSk (adv.main rootPk extPk) ⟨[], [], [], []⟩
      simp only [List.nil_append] at hsim
      have hsim' := congrArg (fun c => c >>= fun p =>
        let msg0 := match blockPayloadAt p.1.1 0 with | .ok m => m | .error _ => ByteArray.empty
        pure (!@QueryLog.wasQueried _ _ (Classical.typeDecidableEq _) p.2 msg0 &&
          S.verifyFn alg rootPk msg0 p.1.1.authority.signature)) hsim
      simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def] at hsim'
      exact hsim'.trans (by congr 1; funext x; congr 1; congr 1; convert rfl)
    rw [hExp1]
    refine evalDist_bind_pure_bool_le joint e1 g1 ?_
    rintro ⟨rootPk, extPk, tok', st⟩ hsupp he1
    have hInv : ∀ e ∈ st.rootLog, ∃ d pk, d ∈ st.mintedAuth ∧ admissibleMint d = true ∧
        pk.bytes.size = pk.algorithm.publicKeySize ∧ e.1 = Payload.blockPayloadV1 d pk none none := by
      simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨⟨rPk, rSk⟩, _, ⟨ePk, eSk⟩, _, ts, hts, heq⟩
      cases heq
      exact (rootAndTpRealLogged_inv S alg extAlg admissibleMint admissible3P rPk rSk ePk eSk
        (adv.main rPk ePk) ⟨[], [], [], []⟩ (by simp) (by simp) (by simp) (by simp) hts).2.1
    have ⟨hver, hproto0, hnotMint⟩ : adaptiveRootForgeEvent S alg rootPk st.mintedAuth tok' := by
      simpa [e1] using he1
    have hValid := (verifyChain_ok_iff S ⟨alg, rootPk⟩ tok' true).mp hver
    obtain ⟨msg0, hmsg0, hv0⟩ := hValid.2.1 0 (Nat.zero_le _)
    have hnotQ : QueryLog.wasQueried st.rootLog msg0 = false := by
      rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
      intro hmem
      obtain ⟨e, heLog, heMsg⟩ := List.mem_map.mp hmem
      obtain ⟨d, pk, hdm, _, hpkSize, heDef⟩ := hInv e heLog
      rw [heDef] at heMsg
      rw [← heMsg] at hmsg0
      have hExt0 : tok'.authority.externalSignature = none := hValid.1.2
      have hpay0 : Payload.blockPayload tok'.authority.version tok'.authority.block
          tok'.authority.nextKey none none = .ok (Payload.blockPayloadV1 d pk none none) := by
        simpa [blockPayloadAt, blockAt, prevSigAt, hExt0] using hmsg0
      obtain ⟨_, hv1⟩ := blockPayload_eq_ok_v1_inv hproto0 hpay0
      obtain ⟨hd, _⟩ := blockPayloadV1_auth_injective hValid.authority_nextKey_size hpkSize hv1
      exact hnotMint (hd ▸ hdm)
    simp [g1, hmsg0, hnotQ]
    exact hv0
  have hBound2 :
      𝒟[joint >>= fun t => pure (e2 t)] {true} ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveRootTpReduction S alg extAlg admissibleMint admissible3P adv) := by
    let g2 : ByteArray × ByteArray × RawToken × RootAndTpState → Bool := fun t =>
      let forge := extractFirstUnqueriedExtForgery ⟨extAlg, t.2.1⟩ t.2.2.2.tpQueried t.2.2.1
      !QueryLog.wasQueried t.2.2.2.tpLog forge.1 && S.verifyFn extAlg t.2.1 forge.1 forge.2
    have hExp2 :
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveRootTpReduction S alg extAlg admissibleMint admissible3P adv) =
        𝒟[joint >>= fun t => pure (g2 t)] {true} := by
      rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
      refine congrArg (fun (μ : Measure Bool) => μ {true}) ?_
      unfold SignatureAlg.unforgeableExperiment adaptiveRootTpReduction
      simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
        runWithSigningOracle_pure, S.verify_eq, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, List.nil_append, List.append_nil, joint, g2]
      rw [OracleComp.evalDist_bind_bind_swap_of_uniform (S.algOf extAlg).keygen (S.algOf alg).keygen]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨rootPk, rootSk⟩ _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨extPk, extSk⟩ _ => ?_
      refine congrArg (fun c => 𝒟[c]) ?_
      have hsim := runWithSigningOracle_rootTpSim S alg extAlg admissibleMint admissible3P
        rootPk rootSk extPk extSk (adv.main rootPk extPk) ⟨[], [], [], []⟩
      simp only [List.nil_append] at hsim
      have hsim' := congrArg (fun c => c >>= fun p =>
        let forge := extractFirstUnqueriedExtForgery ⟨extAlg, extPk⟩ p.1.2.2 p.1.1
        pure (!@QueryLog.wasQueried _ _ (Classical.typeDecidableEq _) p.2 forge.1 &&
          S.verifyFn extAlg extPk forge.1 forge.2)) hsim
      simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def] at hsim'
      exact hsim'.trans (by congr 1; funext x; congr 1; congr 1; convert rfl)
    rw [hExp2]
    refine evalDist_bind_pure_bool_le joint e2 g2 ?_
    rintro ⟨rootPk, extPk, tok', st⟩ hsupp he2
    have hInv : ∀ e ∈ st.tpLog, ∃ q ∈ st.tpQueried, admissible3P q = true ∧
        e.1 = Payload.externalPayloadV1 q.1 q.2 := by
      simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨⟨rPk, rSk⟩, _, ⟨ePk, eSk⟩, _, ts, hts, heq⟩
      cases heq
      exact (rootAndTpRealLogged_inv S alg extAlg admissibleMint admissible3P rPk rSk ePk eSk
        (adv.main rPk ePk) ⟨[], [], [], []⟩ (by simp) (by simp) (by simp) (by simp) hts).2.2.2
    have ⟨hver, hLogCond, hex⟩ : adaptiveRootTpForgeEvent S alg extAlg rootPk extPk st.tpQueried tok' := by
      simpa [e2] using he2
    obtain ⟨idx, hfind, h1, h2, ext, ps, hext, hpk, hps, hnotQ⟩ :=
      findFirstUnqueriedExtBlock_spec ⟨extAlg, extPk⟩ st.tpQueried tok' hex
    have hValid := (verifyChain_ok_iff S ⟨alg, rootPk⟩ tok' true).mp hver
    obtain ⟨ps', hps', hv⟩ := hValid.2.2.1 idx h1 h2 ext hext
    rw [hps] at hps'; cases hps'
    rw [hpk] at hv
    have hForgeEq : extractFirstUnqueriedExtForgery ⟨extAlg, extPk⟩ st.tpQueried tok' =
        (Payload.externalPayloadV1 (blockAt tok' idx).block ps, ext.signature) := by
      simp [extractFirstUnqueriedExtForgery, hfind, hext, hps]
    have hnotLog : QueryLog.wasQueried st.tpLog
        (Payload.externalPayloadV1 (blockAt tok' idx).block ps) = false := by
      rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
      intro hmem
      obtain ⟨e, heLog, heMsg⟩ := List.mem_map.mp hmem
      obtain ⟨q, hqMem, _, heDef⟩ := hInv e heLog
      rw [heDef] at heMsg
      obtain ⟨hns, hnoZ⟩ := hLogCond q hqMem
      obtain ⟨hd, hp⟩ := externalPayloadV1_injective_one_sided hns
        (hnoZ idx h1 h2 ext hext hpk) heMsg.symm
      exact hnotQ (by cases q; simp at hd hp; subst hd; subst hp; exact hqMem)
    simp [g2, hForgeEq, hnotLog, hv]
  exact add_le_add hBound1 hBound2

/-- **Model 1 Concrete Theorem (`1× + 1×` EUF-CMA)**: against unbounded adaptive root-token minting
    and a guarded third-party oracle, forging either a root block not in the minted list or an
    unqueried third-party block reduces tightly (`1× + 1×`) to EUF-CMA under `rootPk` and `extPk`. -/
theorem adaptive_root_mint_and_tp_unforgeable
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveRootAndThirdPartyAdversary) :
    ProbCompRuntime.probComp.evalDist (do
      let t ← adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv
      pure (adaptiveRootMintAndTpWin S alg extAlg t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) {true} ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootMintReduction S alg extAlg admissibleMint admissible3P adv) +
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootTpReduction S alg extAlg admissibleMint admissible3P adv) :=
  adaptive_root_mint_and_tp_bound S alg extAlg admissibleMint admissible3P adv
    (adaptiveRootMintAndTpWin S alg extAlg)
    (fun _ _ _ _ _ _ hw => by simpa [adaptiveRootMintAndTpWin] using hw)

/-- **Reusable Model 1 Root-Only Bound (tight unbounded `1×` EUF-CMA)**: for any winning
    predicate `win` over the adaptive root-minting transcript implying `adaptiveRootForgeEvent`
    (no third-party forgery term), its probability is bounded by `1×` the EUF-CMA advantage of
    `adaptiveRootMintReduction`. -/
theorem adaptive_root_mint_bound
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (admissibleMint : ByteArray → Bool) (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveRootAndThirdPartyAdversary)
    (win : ByteArray → ByteArray → List ByteArray → List (ByteArray × Signature) → RawToken → Bool)
    (himp : ∀ rootPk extPk mintedAuth tpQueried tok',
      (rootPk, extPk, mintedAuth, tpQueried, tok') ∈
        support (adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv) →
      win rootPk extPk mintedAuth tpQueried tok' = true →
      adaptiveRootForgeEvent S alg rootPk mintedAuth tok') :
    ProbCompRuntime.probComp.evalDist (do
      let t ← adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv
      pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) {true} ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootMintReduction S alg extAlg admissibleMint admissible3P adv) := by
  let joint : ProbComp (ByteArray × ByteArray × RawToken × RootAndTpState) := do
    let (rootPk, rootSk) ← (S.algOf alg).keygen
    let (extPk, extSk) ← (S.algOf extAlg).keygen
    let (tok', st) ←
      (simulateQ (rootAndTpRealLoggedImpl S alg extAlg admissibleMint admissible3P
        rootPk rootSk extPk extSk) (adv.main rootPk extPk)).run ⟨[], [], [], []⟩
    pure (rootPk, extPk, tok', st)
  let g1 : ByteArray × ByteArray × RawToken × RootAndTpState → Bool := fun t =>
    let msg0 := match blockPayloadAt t.2.2.1 0 with | .ok m => m | .error _ => ByteArray.empty
    !QueryLog.wasQueried t.2.2.2.rootLog msg0 && S.verifyFn alg t.1 msg0 t.2.2.1.authority.signature
  have hWinEq :
      (do
        let t ← adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv
        pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) =
      (joint >>= fun t => pure (win t.1 t.2.1 t.2.2.2.mintedAuth t.2.2.2.tpQueried t.2.2.1)) := by
    simp [adaptiveRootMintAndTpTranscript, adaptiveRootMintAndTpTranscriptGen, joint]
  have hExp1 :
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveRootMintReduction S alg extAlg admissibleMint admissible3P adv) =
      𝒟[joint >>= fun t => pure (g1 t)] {true} := by
    rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
    refine congrArg (fun (μ : Measure Bool) => μ {true}) (congrArg (fun c => 𝒟[c]) ?_)
    unfold SignatureAlg.unforgeableExperiment adaptiveRootMintReduction
    simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
      runWithSigningOracle_pure, S.verify_eq, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, List.nil_append, List.append_nil, joint, g1]
    congr 1; funext ⟨rootPk, rootSk⟩
    congr 1; funext ⟨extPk, extSk⟩
    have hsim := runWithSigningOracle_rootMintSim S alg extAlg admissibleMint admissible3P
      rootPk rootSk extPk extSk (adv.main rootPk extPk) ⟨[], [], [], []⟩
    simp only [List.nil_append] at hsim
    have hsim' := congrArg (fun c => c >>= fun p =>
      let msg0 := match blockPayloadAt p.1.1 0 with | .ok m => m | .error _ => ByteArray.empty
      pure (!@QueryLog.wasQueried _ _ (Classical.typeDecidableEq _) p.2 msg0 &&
        S.verifyFn alg rootPk msg0 p.1.1.authority.signature)) hsim
    simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def] at hsim'
    exact hsim'.trans (by congr 1; funext x; congr 1; congr 1; convert rfl)
  rw [ProbCompRuntime.probComp_evalDist, hWinEq, hExp1]
  refine evalDist_bind_pure_bool_le joint _ g1 ?_
  rintro ⟨rootPk, extPk, tok', st⟩ hsupp hw
  have htSupp : (rootPk, extPk, st.mintedAuth, st.tpQueried, tok') ∈
      support (adaptiveRootMintAndTpTranscript S alg extAlg admissibleMint admissible3P adv) := by
    simp only [joint, adaptiveRootMintAndTpTranscript, adaptiveRootMintAndTpTranscriptGen,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp ⊢
    rcases hsupp with ⟨kpR, hR, kpE, hE, ts, hts, heq⟩
    cases heq
    exact ⟨kpR, hR, kpE, hE, ts, hts, rfl⟩
  have hInv : ∀ e ∈ st.rootLog, ∃ d pk, d ∈ st.mintedAuth ∧ admissibleMint d = true ∧
      pk.bytes.size = pk.algorithm.publicKeySize ∧ e.1 = Payload.blockPayloadV1 d pk none none := by
    simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
    rcases hsupp with ⟨⟨rPk, rSk⟩, _, ⟨ePk, eSk⟩, _, ts, hts, heq⟩
    cases heq
    exact (rootAndTpRealLogged_inv S alg extAlg admissibleMint admissible3P rPk rSk ePk eSk
      (adv.main rPk ePk) ⟨[], [], [], []⟩ (by simp) (by simp) (by simp) (by simp) hts).2.1
  have ⟨hver, hproto0, hnotMint⟩ := himp rootPk extPk st.mintedAuth st.tpQueried tok' htSupp hw
  have hValid := (verifyChain_ok_iff S ⟨alg, rootPk⟩ tok' true).mp hver
  obtain ⟨msg0, hmsg0, hv0⟩ := hValid.2.1 0 (Nat.zero_le _)
  have hnotQ : QueryLog.wasQueried st.rootLog msg0 = false := by
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
    intro hmem
    obtain ⟨e, heLog, heMsg⟩ := List.mem_map.mp hmem
    obtain ⟨d, pk, hdm, _, hpkSize, heDef⟩ := hInv e heLog
    rw [heDef] at heMsg
    rw [← heMsg] at hmsg0
    have hExt0 : tok'.authority.externalSignature = none := hValid.1.2
    have hpay0 : Payload.blockPayload tok'.authority.version tok'.authority.block
        tok'.authority.nextKey none none = .ok (Payload.blockPayloadV1 d pk none none) := by
      simpa [blockPayloadAt, blockAt, prevSigAt, hExt0] using hmsg0
    obtain ⟨_, hv1⟩ := blockPayload_eq_ok_v1_inv hproto0 hpay0
    obtain ⟨hd, _⟩ := blockPayloadV1_auth_injective hValid.authority_nextKey_size hpkSize hv1
    exact hnotMint (hd ▸ hdm)
  simp [g1, hmsg0, hnotQ]
  exact hv0

/-! ## 4. Model 2: `Q`-Query Adaptive `(L + 1)`-Block Chain Minting + Third-Party Oracle -/

/-- Adaptive oracle minting fresh `(L + 1)`-block chains up to budget `Q`. -/
abbrev ChainMintOracleSpec (L : ℕ) : OracleSpec (Fin (L + 1) → ByteArray) :=
  (Fin (L + 1) → ByteArray) →ₒ Option RawToken

/-- Adversary with adaptive access to both `(L + 1)`-block chain minting and third-party signing oracles. -/
structure AdaptiveChainAndThirdPartyAdversary (L : ℕ) where
  main (rootPk extPk : ByteArray) :
    OracleComp (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec)) RawToken

/-- Map an unexposed key index `g : Fin (1 + Q * L)` to either `none` (the shared root key `0`)
    or `some (q, k)` (query `q : Fin Q`, attenuation block `k.succ`). -/
def slotOf (L Q : ℕ) (g : Fin (1 + Q * L)) : Option (Fin Q × Fin L) :=
  if h0 : g.val = 0 then none
  else
    have hpos : 0 < Q * L := by omega
    have hLpos : 0 < L := by
      by_contra h
      have hL0 : L = 0 := by omega
      simp [hL0] at hpos
    have ht : g.val - 1 < L * Q := by
      have hg := g.isLt
      have hcomm : Q * L = L * Q := Nat.mul_comm Q L
      omega
    some (⟨(g.val - 1) / L, Nat.div_lt_of_lt_mul ht⟩,
          ⟨(g.val - 1) % L, Nat.mod_lt _ hLpos⟩)

/-- Inverse embedding for non-root slots `(q, k) ↦ 1 + q * L + k`. -/
def slotIdxOf {L Q : ℕ} (q : Fin Q) (k : Fin L) : Fin (1 + Q * L) :=
  ⟨1 + q.val * L + k.val, by
    have h1 : q.val + 1 ≤ Q := q.isLt
    have h2 : (q.val + 1) * L ≤ Q * L := Nat.mul_le_mul_right L h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega⟩

/-- Map `(q, j)` with `q : Fin Q` and `j : Fin (L + 1)` to its unexposed key index in `Fin (1 + Q * L)`. -/
def blockSlotIdx {L Q : ℕ} (q : Fin Q) (j : Fin (L + 1)) : Fin (1 + Q * L) :=
  if h0 : j.val = 0 then ⟨0, by omega⟩
  else slotIdxOf q ⟨j.val - 1, by omega⟩

/-- Assemble the `(L + 2)`-key vector for accepted mint query `q` from the shared root key `unexp 0`,
    per-query attenuation keys `unexp (1 + q * L + k)`, and exposed tail key `tail q`. -/
def chainKeysOf {L Q : ℕ} (unexp : Fin (1 + Q * L) → ByteArray × ByteArray)
    (tail : Fin Q → ByteArray × ByteArray) (q : Fin Q) : Fin (L + 2) → ByteArray × ByteArray :=
  fun j =>
    if h0 : j.val = 0 then unexp ⟨0, by omega⟩
    else if hL : j.val ≤ L then
      unexp (slotIdxOf q ⟨j.val - 1, by omega⟩)
    else tail q

private lemma chainKeysOf_castSucc {L Q : ℕ} (unexp : Fin (1 + Q * L) → ByteArray × ByteArray)
    (tail : Fin Q → ByteArray × ByteArray) (q : Fin Q) (j : Fin (L + 1)) :
    chainKeysOf unexp tail q j.castSucc = unexp (blockSlotIdx q j) := by
  dsimp only [chainKeysOf, blockSlotIdx, Fin.castSucc]
  by_cases h0 : j.val = 0
  · simp [h0]
  · have hL : j.val ≤ L := Nat.le_of_lt_succ j.isLt
    simp [h0, hL]

private lemma chainKeysOf_last {L Q : ℕ} (unexp : Fin (1 + Q * L) → ByteArray × ByteArray)
    (tail : Fin Q → ByteArray × ByteArray) (q : Fin Q) :
    chainKeysOf unexp tail q (Fin.last (L + 1)) = tail q := by
  dsimp only [chainKeysOf, Fin.last]
  have h2 : ¬ (L + 1 ≤ L) := by omega
  simp [h2]

private lemma slotOf_zero (L Q : ℕ) : slotOf L Q ⟨0, by omega⟩ = none := by
  simp [slotOf]

private lemma slotOf_slotIdxOf {L Q : ℕ} (q : Fin Q) (k : Fin L) :
    slotOf L Q (slotIdxOf q k) = some (q, k) := by
  have hLpos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hne0 : (slotIdxOf q k).val ≠ 0 := by simp [slotIdxOf]
  have hsub : (slotIdxOf q k).val - 1 = L * q.val + k.val := by
    have : 1 + q.val * L + k.val - 1 = q.val * L + k.val := by omega
    simpa [slotIdxOf, Nat.mul_comm] using this
  simp only [slotOf, hne0, ↓reduceDIte, hsub, Option.some.injEq, Prod.mk.injEq]
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · dsimp only; rw [Nat.mul_add_div hLpos, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]

private lemma blockSlotIdx_eq_iff_slotOf {L Q : ℕ} (q : Fin Q) (j : Fin (L + 1))
    (g : Fin (1 + Q * L)) :
    blockSlotIdx q j = g ↔
      match slotOf L Q g with
      | none => j.val = 0
      | some (q₀, k₀) => q = q₀ ∧ j.val = k₀.val + 1 := by
  cases hs : slotOf L Q g with
  | none =>
      have hg0 : g = ⟨0, by omega⟩ := by
        dsimp only [slotOf] at hs
        split at hs
        · exact Fin.ext ‹_›
        · cases hs
      subst hg0
      dsimp only [blockSlotIdx]
      constructor
      · intro h
        by_cases hj0 : j.val = 0
        · exact hj0
        · exfalso
          simp [hj0, slotIdxOf] at h
      · intro hj0; simp [hj0]
  | some p =>
      rcases p with ⟨q₀, k₀⟩
      have hne0 : g.val ≠ 0 := by
        intro h0; have : slotOf L Q g = none := by simp [slotOf, h0]
        rw [this] at hs; cases hs
      have hq : q₀.val = (g.val - 1) / L := by
        simp only [slotOf, hne0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hs
        exact (congrArg Fin.val hs.1).symm
      have hk : k₀.val = (g.val - 1) % L := by
        simp only [slotOf, hne0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hs
        exact (congrArg Fin.val hs.2).symm
      have hgEq : g = slotIdxOf q₀ k₀ := Fin.ext (by
        simp only [slotIdxOf, hq, hk]
        have hdm := Nat.div_add_mod (g.val - 1) L
        rw [Nat.mul_comm] at hdm
        omega)
      subst hgEq
      dsimp only [blockSlotIdx]
      by_cases hj0 : j.val = 0
      · simp [hj0, slotIdxOf]
      · simp only [hj0, ↓reduceDIte]
        constructor
        · intro h
          have hs' := congrArg (slotOf L Q) h
          rw [slotOf_slotIdxOf, slotOf_slotIdxOf] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          refine ⟨hs'.1, ?_⟩
          have := congrArg Fin.val hs'.2
          dsimp only at this
          omega
        · rintro ⟨rfl, hj⟩
          congr 1; exact Fin.ext (by dsimp only; omega)

private lemma update_chainKeys_fst_eq {L Q : ℕ}
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray)
    (tail : Fin Q → ByteArray × ByteArray)
    (g : Fin (1 + Q * L)) (pkStar sk₁ sk₂ : ByteArray)
    (q : Fin Q) (j : Fin (L + 2)) :
    (chainKeysOf (Function.update unexp g (pkStar, sk₁)) tail q j).1 =
    (chainKeysOf (Function.update unexp g (pkStar, sk₂)) tail q j).1 := by
  refine Fin.lastCases ?_ ?_ j
  · simp [chainKeysOf_last]
  · intro i
    rw [chainKeysOf_castSucc, chainKeysOf_castSucc]
    by_cases hi : blockSlotIdx q i = g
    · subst hi; simp
    · simp [Function.update_of_ne hi]

private lemma update_chainKeys_last_snd_eq {L Q : ℕ}
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray)
    (tail : Fin Q → ByteArray × ByteArray)
    (g : Fin (1 + Q * L)) (pkStar sk₁ sk₂ : ByteArray) (q : Fin Q) :
    (chainKeysOf (Function.update unexp g (pkStar, sk₁)) tail q (Fin.last (L + 1))).2 =
    (chainKeysOf (Function.update unexp g (pkStar, sk₂)) tail q (Fin.last (L + 1))).2 := by
  simp [chainKeysOf_last]

/-- Record of a single accepted chain-mint oracle query in Model 2. -/
structure MintedChainEntry (L Q : ℕ) where
  qIdx  : Fin Q
  datas : Fin (L + 1) → ByteArray
  pairs : Fin (L + 1) → ByteArray × Signature

private structure ChainAndTpState (L Q : ℕ) where
  cnt       : ℕ
  minted    : List (MintedChainEntry L Q)
  tpQueried : List (ByteArray × Signature)
  tpLog     : QueryLog (ByteArray →ₒ ByteArray)

private def chainSlotLog {L Q : ℕ} (g : Fin (1 + Q * L))
    (minted : List (MintedChainEntry L Q)) : QueryLog (ByteArray →ₒ ByteArray) :=
  match slotOf L Q g with
  | none => minted.map fun e => ⟨(e.pairs ⟨0, by omega⟩).1, (e.pairs ⟨0, by omega⟩).2⟩
  | some (q₀, k₀) =>
      (minted.filter fun e => e.qIdx == q₀).map fun e =>
        ⟨(e.pairs k₀.succ).1, (e.pairs k₀.succ).2⟩

private lemma chainSlotLog_append_singleton {L Q : ℕ} (g : Fin (1 + Q * L))
    (minted : List (MintedChainEntry L Q)) (e : MintedChainEntry L Q) :
    chainSlotLog g (minted ++ [e]) = chainSlotLog g minted ++ chainSlotLog g [e] := by
  unfold chainSlotLog
  cases slotOf L Q g with
  | none => simp
  | some p => simp [List.filter_append]

private def buildChainPrefixAtSlot (S : DeterministicSuite unifSpec) (alg : Algorithm)
    {L Q : ℕ} (blockDatas : Fin (L + 1) → ByteArray)
    (g : Fin (1 + Q * L)) (q : Fin Q)
    (keys : Fin (L + 2) → ByteArray × ByteArray) :
    (m : ℕ) → (hm : m ≤ L) →
    OracleComp (unifSpec + (ByteArray →ₒ ByteArray))
      (RawToken × (Fin (m + 1) → ByteArray × Signature))
  | 0, hm => do
      let nextPk : PublicKey := ⟨alg, (keys ⟨1, by omega⟩).1⟩
      let msg := Payload.blockPayloadV1 (blockDatas ⟨0, by omega⟩) nextPk none none
      let sig ← if blockSlotIdx q ⟨0, by omega⟩ = g then signQuery msg
                else liftProb ((S.algOf alg).sign (keys ⟨0, by omega⟩).1 (keys ⟨0, by omega⟩).2 msg)
      let tok : RawToken := {
        authority := { block := blockDatas ⟨0, by omega⟩, nextKey := nextPk, signature := sig, version := 1 }
        blocks := #[]
        proof := .nextSecret (keys (Fin.last (L + 1))).2
      }
      pure (tok, fun _ => (msg, sig))
  | m + 1, hm => do
      let (tok, pairs) ← buildChainPrefixAtSlot S alg blockDatas g q keys m (by omega)
      let nextPk : PublicKey := ⟨alg, (keys ⟨m + 2, by omega⟩).1⟩
      let msg := Payload.blockPayloadV1 (blockDatas ⟨m + 1, by omega⟩) nextPk (some tok.lastBlock.signature) none
      let sig ← if blockSlotIdx q ⟨m + 1, by omega⟩ = g then signQuery msg
                else liftProb ((S.algOf alg).sign (keys ⟨m + 1, by omega⟩).1 (keys ⟨m + 1, by omega⟩).2 msg)
      let tok' : RawToken := {
        tok with
        blocks := tok.blocks.push {
          block := blockDatas ⟨m + 1, by omega⟩, nextKey := nextPk, signature := sig, version := 1
        }
        proof := .nextSecret (keys (Fin.last (L + 1))).2
      }
      pure (tok', Fin.snoc pairs (msg, sig))

private lemma runWithSigningOracle_buildChainPrefixAtSlot
    (S : DeterministicSuite unifSpec) (alg : Algorithm) {L Q : ℕ}
    (blockDatas : Fin (L + 1) → ByteArray) (g : Fin (1 + Q * L)) (q : Fin Q)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (pkStar skStar : ByteArray) :
    ∀ (m : ℕ) (hm : m ≤ L),
      let keysReal := chainKeysOf (Function.update unexp g (pkStar, skStar)) tail q
      let keysSim  := chainKeysOf (Function.update unexp g (pkStar, ByteArray.empty)) tail q
      (S.algOf alg).runWithSigningOracle pkStar skStar
        (buildChainPrefixAtSlot S alg blockDatas g q keysSim m hm) =
      (do
        let (tok, pairs) ← buildChainPrefix S alg L blockDatas keysReal m hm
        let log : QueryLog (ByteArray →ₒ ByteArray) :=
          match slotOf L Q g with
          | none => [⟨(pairs ⟨0, by omega⟩).1, (pairs ⟨0, by omega⟩).2⟩]
          | some (q₀, k₀) =>
              if h : q = q₀ ∧ k₀.val + 1 ≤ m then
                [⟨(pairs ⟨k₀.val + 1, by omega⟩).1, (pairs ⟨k₀.val + 1, by omega⟩).2⟩]
              else []
        pure ((tok, pairs), log)) := by
  have hfst := update_chainKeys_fst_eq unexp tail g pkStar ByteArray.empty skStar q
  have hlast := update_chainKeys_last_snd_eq unexp tail g pkStar ByteArray.empty skStar q
  intro m
  induction m with
  | zero =>
      intro hm
      simp only [buildChainPrefixAtSlot, buildChainPrefix, hfst, hlast]
      have hhit := blockSlotIdx_eq_iff_slotOf q ⟨0, by omega⟩ g
      cases hs : slotOf L Q g with
      | none =>
          rw [hs] at hhit
          have hcond : blockSlotIdx q ⟨0, by omega⟩ = g := hhit.mpr rfl
          have hkey0 : chainKeysOf (Function.update unexp g (pkStar, skStar)) tail q ⟨0, by omega⟩ =
              (pkStar, skStar) := by
            have h1 := chainKeysOf_castSucc (Function.update unexp g (pkStar, skStar)) tail q ⟨0, by omega⟩
            change chainKeysOf _ tail q (⟨0, by omega⟩ : Fin (L + 1)).castSucc = _
            rw [h1, hcond, Function.update_self]
          simp only [hcond, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_signQuery,
            runWithSigningOracle_pure, hkey0, bind_assoc, pure_bind, List.append_nil]
      | some p =>
          rcases p with ⟨q₀, k₀⟩
          rw [hs] at hhit
          have hne : blockSlotIdx q ⟨0, by omega⟩ ≠ g := fun h => by
            have h' := (hhit.mp h).2; dsimp only at h'; omega
          have hkeyEq : chainKeysOf (Function.update unexp g (pkStar, ByteArray.empty)) tail q ⟨0, by omega⟩ =
              chainKeysOf (Function.update unexp g (pkStar, skStar)) tail q ⟨0, by omega⟩ := by
            have h1 := chainKeysOf_castSucc (Function.update unexp g (pkStar, ByteArray.empty)) tail q ⟨0, by omega⟩
            have h2 := chainKeysOf_castSucc (Function.update unexp g (pkStar, skStar)) tail q ⟨0, by omega⟩
            change chainKeysOf _ tail q (⟨0, by omega⟩ : Fin (L + 1)).castSucc =
              chainKeysOf _ tail q (⟨0, by omega⟩ : Fin (L + 1)).castSucc
            rw [h1, h2, Function.update_of_ne hne, Function.update_of_ne hne]
          simp only [hne, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_liftProb,
            runWithSigningOracle_pure, hkeyEq, map_eq_bind_pure_comp, Function.comp_def,
            bind_assoc, pure_bind, List.nil_append]
          simp
  | succ m ih =>
      intro hm
      simp only [buildChainPrefixAtSlot, buildChainPrefix, hfst, hlast,
        runWithSigningOracle_bind, ih (by omega), bind_assoc, pure_bind]
      refine congrArg (fun f => buildChainPrefix S alg L blockDatas _ m (by omega) >>= f) ?_
      funext ⟨tok, pairs⟩
      have hhit := blockSlotIdx_eq_iff_slotOf q ⟨m + 1, by omega⟩ g
      cases hs : slotOf L Q g with
      | none =>
          rw [hs] at hhit
          have hne : blockSlotIdx q ⟨m + 1, by omega⟩ ≠ g := fun h => by
            have h' := hhit.mp h; dsimp only at h'; omega
          have hkeyEq : chainKeysOf (Function.update unexp g (pkStar, ByteArray.empty)) tail q ⟨m + 1, by omega⟩ =
              chainKeysOf (Function.update unexp g (pkStar, skStar)) tail q ⟨m + 1, by omega⟩ := by
            have h1 := chainKeysOf_castSucc (Function.update unexp g (pkStar, ByteArray.empty)) tail q ⟨m + 1, by omega⟩
            have h2 := chainKeysOf_castSucc (Function.update unexp g (pkStar, skStar)) tail q ⟨m + 1, by omega⟩
            change chainKeysOf _ tail q (⟨m + 1, by omega⟩ : Fin (L + 1)).castSucc =
              chainKeysOf _ tail q (⟨m + 1, by omega⟩ : Fin (L + 1)).castSucc
            rw [h1, h2, Function.update_of_ne hne, Function.update_of_ne hne]
          simp only [hne, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_liftProb,
            runWithSigningOracle_pure, hkeyEq, map_eq_bind_pure_comp, Function.comp_def,
            bind_assoc, pure_bind, List.append_nil]
          refine congrArg (fun f => (S.algOf alg).sign _ _ _ >>= f) (funext fun sig => ?_)
          let msg := Payload.blockPayloadV1 (blockDatas ⟨m + 1, by omega⟩)
            ⟨alg, (chainKeysOf (Function.update unexp g (pkStar, skStar)) tail q ⟨m + 2, by omega⟩).1⟩
            (some tok.lastBlock.signature) none
          have hsnoc0 : (Fin.snoc pairs (msg, sig) : Fin (m + 2) → ByteArray × Signature) ⟨0, by omega⟩ =
              pairs ⟨0, by omega⟩ := by simp [Fin.snoc]
          congr 1
      | some p =>
          rcases p with ⟨q₀, k₀⟩
          rw [hs] at hhit
          by_cases hnow : q = q₀ ∧ k₀.val = m
          · have hcond : blockSlotIdx q ⟨m + 1, by omega⟩ = g := hhit.mpr ⟨hnow.1, by dsimp only; omega⟩
            have hnotLe : ¬ (q = q₀ ∧ k₀.val + 1 ≤ m) := by omega
            have hle : q = q₀ ∧ k₀.val + 1 ≤ m + 1 := ⟨hnow.1, by omega⟩
            have hkeyM : chainKeysOf (Function.update unexp g (pkStar, skStar)) tail q ⟨m + 1, by omega⟩ =
                (pkStar, skStar) := by
              have h1 := chainKeysOf_castSucc (Function.update unexp g (pkStar, skStar)) tail q ⟨m + 1, by omega⟩
              change chainKeysOf _ tail q (⟨m + 1, by omega⟩ : Fin (L + 1)).castSucc = _
              rw [h1, hcond, Function.update_self]
            dsimp only
            rw [ite_eq_left hcond, dite_eq_right hnotLe]
            simp only [runWithSigningOracle_bind, runWithSigningOracle_signQuery,
              runWithSigningOracle_pure, hkeyM, bind_assoc, pure_bind, List.nil_append,
              List.append_nil]
            refine congrArg (fun f => (S.algOf alg).sign pkStar skStar _ >>= f) (funext fun sig => ?_)
            split
            · simp [Fin.snoc, hnow.2]
            · contradiction
          · have hne : blockSlotIdx q ⟨m + 1, by omega⟩ ≠ g := fun h => by
              have ⟨hq, hk⟩ := hhit.mp h; exact hnow ⟨hq, by dsimp only at hk; omega⟩
            have hkeyEq : chainKeysOf (Function.update unexp g (pkStar, ByteArray.empty)) tail q ⟨m + 1, by omega⟩ =
                chainKeysOf (Function.update unexp g (pkStar, skStar)) tail q ⟨m + 1, by omega⟩ := by
              have h1 := chainKeysOf_castSucc (Function.update unexp g (pkStar, ByteArray.empty)) tail q ⟨m + 1, by omega⟩
              have h2 := chainKeysOf_castSucc (Function.update unexp g (pkStar, skStar)) tail q ⟨m + 1, by omega⟩
              change chainKeysOf _ tail q (⟨m + 1, by omega⟩ : Fin (L + 1)).castSucc =
                chainKeysOf _ tail q (⟨m + 1, by omega⟩ : Fin (L + 1)).castSucc
              rw [h1, h2, Function.update_of_ne hne, Function.update_of_ne hne]
            by_cases hle : q = q₀ ∧ k₀.val + 1 ≤ m
            · have hle' : q = q₀ ∧ k₀.val + 1 ≤ m + 1 := ⟨hle.1, by omega⟩
              have hlt : k₀.val + 1 < m + 1 := by omega
              dsimp only
              rw [ite_eq_right hne, dite_eq_left hle]
              simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
                runWithSigningOracle_pure, hkeyEq, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.append_nil]
              refine congrArg (fun f => (S.algOf alg).sign _ _ _ >>= f) (funext fun sig => ?_)
              split
              · simp [Fin.snoc, hlt]
              · contradiction
            · have hle' : ¬ (q = q₀ ∧ k₀.val + 1 ≤ m + 1) := by
                rintro ⟨hq, hk⟩
                exact hnow ⟨hq, by omega⟩
              dsimp only
              rw [ite_eq_right hne, dite_eq_right hle]
              simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
                runWithSigningOracle_pure, hkeyEq, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.nil_append]
              refine congrArg (fun f => (S.algOf alg).sign _ _ _ >>= f) (funext fun sig => ?_)
              split
              · contradiction
              · rfl

private def chainAndTpRealImpl (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray) :
    QueryImpl (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
      (StateT (ChainAndTpState L Q) ProbComp) :=
  let hMint : QueryImpl (ChainMintOracleSpec L) (StateT (ChainAndTpState L Q) ProbComp) :=
    ⟨fun datas st =>
      if h : st.cnt < Q ∧ admissibleChain datas = true then do
        let q : Fin Q := ⟨st.cnt, h.1⟩
        let (tok, pairs) ← buildChainPrefix S alg L datas (chainKeysOf unexp tail q) L (Nat.le_refl L)
        let entry : MintedChainEntry L Q := { qIdx := q, datas := datas, pairs := pairs }
        pure (some tok, { st with cnt := st.cnt + 1, minted := st.minted ++ [entry] })
      else pure (none, st)⟩
  let hTp : QueryImpl ThirdPartyOracleSpec (StateT (ChainAndTpState L Q) ProbComp) :=
    ⟨fun q st =>
      if admissible3P q then do
        let sig ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2)
        pure (sig, { st with
          tpQueried := st.tpQueried ++ [q]
          tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 q.1 q.2, sig⟩] })
      else pure (ByteArray.empty, st)⟩
  (QueryImpl.id' unifSpec).liftTarget (StateT (ChainAndTpState L Q) ProbComp) + (hMint + hTp)

private def chainSimImpl (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (g : Fin (1 + Q * L))
    (unexpSim : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray) :
    QueryImpl (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
      (StateT (ChainAndTpState L Q) (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
  let hMint : QueryImpl (ChainMintOracleSpec L)
      (StateT (ChainAndTpState L Q) (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
    ⟨fun datas st =>
      if h : st.cnt < Q ∧ admissibleChain datas = true then do
        let q : Fin Q := ⟨st.cnt, h.1⟩
        let (tok, pairs) ← buildChainPrefixAtSlot S alg datas g q (chainKeysOf unexpSim tail q) L (Nat.le_refl L)
        let entry : MintedChainEntry L Q := { qIdx := q, datas := datas, pairs := pairs }
        pure (some tok, { st with cnt := st.cnt + 1, minted := st.minted ++ [entry] })
      else pure (none, st)⟩
  let hTp : QueryImpl ThirdPartyOracleSpec
      (StateT (ChainAndTpState L Q) (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
    ⟨fun q st =>
      if admissible3P q then do
        let sig ← liftProb ((S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2))
        pure (sig, { st with
          tpQueried := st.tpQueried ++ [q]
          tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 q.1 q.2, sig⟩] })
      else pure (ByteArray.empty, st)⟩
  (QueryImpl.id' unifSpec).liftTarget
    (StateT (ChainAndTpState L Q) (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) + (hMint + hTp)

private def chainTpSimImpl (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray) :
    QueryImpl (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
      (StateT (ChainAndTpState L Q) (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
  let hMint : QueryImpl (ChainMintOracleSpec L)
      (StateT (ChainAndTpState L Q) (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
    ⟨fun datas st =>
      if h : st.cnt < Q ∧ admissibleChain datas = true then do
        let q : Fin Q := ⟨st.cnt, h.1⟩
        let (tok, pairs) ← liftProb (buildChainPrefix S alg L datas (chainKeysOf unexp tail q) L (Nat.le_refl L))
        let entry : MintedChainEntry L Q := { qIdx := q, datas := datas, pairs := pairs }
        pure (some tok, { st with cnt := st.cnt + 1, minted := st.minted ++ [entry] })
      else pure (none, st)⟩
  let hTp : QueryImpl ThirdPartyOracleSpec
      (StateT (ChainAndTpState L Q) (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) :=
    ⟨fun q st =>
      if admissible3P q then do
        let sig ← signQuery (Payload.externalPayloadV1 q.1 q.2)
        pure (sig, { st with
          tpQueried := st.tpQueried ++ [q]
          tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 q.1 q.2, sig⟩] })
      else pure (ByteArray.empty, st)⟩
  (QueryImpl.id' unifSpec).liftTarget
    (StateT (ChainAndTpState L Q) (OracleComp (unifSpec + (ByteArray →ₒ ByteArray)))) + (hMint + hTp)

private lemma simulateQ_chainReal_inl (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray) (n : ℕ) (st : ChainAndTpState L Q) :
    (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P unexp tail extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inl n)))).run st =
    (·, st) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl

private lemma simulateQ_chainReal_mint (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray) (datas : Fin (L + 1) → ByteArray) (st : ChainAndTpState L Q) :
    (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P unexp tail extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inl datas))))).run st =
    (if h : st.cnt < Q ∧ admissibleChain datas = true then do
      let q : Fin Q := ⟨st.cnt, h.1⟩
      let (tok, pairs) ← buildChainPrefix S alg L datas (chainKeysOf unexp tail q) L (Nat.le_refl L)
      let entry : MintedChainEntry L Q := { qIdx := q, datas := datas, pairs := pairs }
      pure (some tok, { st with cnt := st.cnt + 1, minted := st.minted ++ [entry] })
    else pure (none, st)) := by
  simp [simulateQ_query, OracleSpec.query, chainAndTpRealImpl, StateT.run]

private lemma simulateQ_chainReal_tp (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray) (q : ByteArray × Signature) (st : ChainAndTpState L Q) :
    (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P unexp tail extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inr q))))).run st =
    (if admissible3P q then do
      let sig ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2)
      pure (sig, { st with
        tpQueried := st.tpQueried ++ [q]
        tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 q.1 q.2, sig⟩] })
    else pure (ByteArray.empty, st)) := by
  simp [simulateQ_query, OracleSpec.query, chainAndTpRealImpl, StateT.run]

private lemma simulateQ_chainSim_inl (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool) (g : Fin (1 + Q * L))
    (unexpSim : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray) (n : ℕ) (st : ChainAndTpState L Q) :
    (simulateQ (chainSimImpl S alg extAlg L Q admissibleChain admissible3P g unexpSim tail extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inl n)))).run st =
    (·, st) <$> liftProb (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl

private lemma simulateQ_chainSim_mint (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool) (g : Fin (1 + Q * L))
    (unexpSim : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray) (datas : Fin (L + 1) → ByteArray) (st : ChainAndTpState L Q) :
    (simulateQ (chainSimImpl S alg extAlg L Q admissibleChain admissible3P g unexpSim tail extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inl datas))))).run st =
    (if h : st.cnt < Q ∧ admissibleChain datas = true then do
      let q : Fin Q := ⟨st.cnt, h.1⟩
      let (tok, pairs) ← buildChainPrefixAtSlot S alg datas g q (chainKeysOf unexpSim tail q) L (Nat.le_refl L)
      let entry : MintedChainEntry L Q := { qIdx := q, datas := datas, pairs := pairs }
      pure (some tok, { st with cnt := st.cnt + 1, minted := st.minted ++ [entry] })
    else pure (none, st)) := by
  simp [simulateQ_query, OracleSpec.query, chainSimImpl, StateT.run]

private lemma simulateQ_chainSim_tp (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool) (g : Fin (1 + Q * L))
    (unexpSim : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray) (q : ByteArray × Signature) (st : ChainAndTpState L Q) :
    (simulateQ (chainSimImpl S alg extAlg L Q admissibleChain admissible3P g unexpSim tail extPk extSk)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inr q))))).run st =
    (if admissible3P q then do
      let sig ← liftProb ((S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2))
      pure (sig, { st with
        tpQueried := st.tpQueried ++ [q]
        tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 q.1 q.2, sig⟩] })
    else pure (ByteArray.empty, st)) := by
  simp [simulateQ_query, OracleSpec.query, chainSimImpl, StateT.run]

private lemma simulateQ_chainTpSim_inl (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (n : ℕ) (st : ChainAndTpState L Q) :
    (simulateQ (chainTpSimImpl S alg L Q admissibleChain admissible3P unexp tail)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inl n)))).run st =
    (·, st) <$> liftProb (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl

private lemma simulateQ_chainTpSim_mint (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (datas : Fin (L + 1) → ByteArray) (st : ChainAndTpState L Q) :
    (simulateQ (chainTpSimImpl S alg L Q admissibleChain admissible3P unexp tail)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inl datas))))).run st =
    (if h : st.cnt < Q ∧ admissibleChain datas = true then do
      let q : Fin Q := ⟨st.cnt, h.1⟩
      let (tok, pairs) ← liftProb (buildChainPrefix S alg L datas (chainKeysOf unexp tail q) L (Nat.le_refl L))
      let entry : MintedChainEntry L Q := { qIdx := q, datas := datas, pairs := pairs }
      pure (some tok, { st with cnt := st.cnt + 1, minted := st.minted ++ [entry] })
    else pure (none, st)) := by
  simp [simulateQ_query, OracleSpec.query, chainTpSimImpl, StateT.run]

private lemma simulateQ_chainTpSim_tp (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (q : ByteArray × Signature) (st : ChainAndTpState L Q) :
    (simulateQ (chainTpSimImpl S alg L Q admissibleChain admissible3P unexp tail)
      (liftM (OracleSpec.query (spec := unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec))
        (Sum.inr (Sum.inr q))))).run st =
    (if admissible3P q then do
      let sig ← signQuery (Payload.externalPayloadV1 q.1 q.2)
      pure (sig, { st with
        tpQueried := st.tpQueried ++ [q]
        tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 q.1 q.2, sig⟩] })
    else pure (ByteArray.empty, st)) := by
  simp [simulateQ_query, OracleSpec.query, chainTpSimImpl, StateT.run]

private lemma chainAndTpReal_inv (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray)
    {α : Type} (oa : OracleComp (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec)) α) :
    ∀ (st : ChainAndTpState L Q),
      (∀ e ∈ st.minted, e.qIdx.val < st.cnt) →
      (∀ e₁ ∈ st.minted, ∀ e₂ ∈ st.minted, e₁.qIdx = e₂.qIdx → e₁ = e₂) →
      (∀ e ∈ st.minted, admissibleChain e.datas = true) →
      (∀ e ∈ st.minted, ∃ tok, (tok, e.pairs) ∈
        support (buildChainPrefix S alg L e.datas (chainKeysOf unexp tail e.qIdx) L (Nat.le_refl L))) →
      (∀ q ∈ st.tpQueried, admissible3P q = true) →
      (∀ e ∈ st.tpLog, ∃ q ∈ st.tpQueried, admissible3P q = true ∧
        e.1 = Payload.externalPayloadV1 q.1 q.2) →
      ∀ {a st'},
        (a, st') ∈ support ((simulateQ (chainAndTpRealImpl S alg extAlg L Q
          admissibleChain admissible3P unexp tail extPk extSk) oa).run st) →
        (∀ e ∈ st'.minted, e.qIdx.val < st'.cnt) ∧
        (∀ e₁ ∈ st'.minted, ∀ e₂ ∈ st'.minted, e₁.qIdx = e₂.qIdx → e₁ = e₂) ∧
        (∀ e ∈ st'.minted, admissibleChain e.datas = true) ∧
        (∀ e ∈ st'.minted, ∃ tok, (tok, e.pairs) ∈
          support (buildChainPrefix S alg L e.datas (chainKeysOf unexp tail e.qIdx) L (Nat.le_refl L))) ∧
        (∀ q ∈ st'.tpQueried, admissible3P q = true) ∧
        (∀ e ∈ st'.tpLog, ∃ q ∈ st'.tpQueried, admissible3P q = true ∧
          e.1 = Payload.externalPayloadV1 q.1 q.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st h1 h2 h3 h4 h5 h6 a' st' hsupp
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsupp
      cases hsupp
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  | query_bind q k ih =>
      intro st h1 h2 h3 h4 h5 h6 a' st' hsupp
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨⟨r, st₁⟩, hr, hrest⟩
      refine ih r st₁ ?_ ?_ ?_ ?_ ?_ ?_ hrest
      all_goals
        cases q with
        | inl n =>
            rw [simulateQ_chainReal_inl] at hr
            simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hr
            rcases hr with ⟨_, _, heq⟩; cases heq
            first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        | inr q' =>
          cases q' with
          | inl datas =>
              rw [simulateQ_chainReal_mint] at hr
              by_cases hadm : st.cnt < Q ∧ admissibleChain datas = true
              · rw [dite_eq_left hadm] at hr
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
                rcases hr with ⟨⟨tok, pairs⟩, hbc, heq⟩
                cases heq
                first
                | (intro e he
                   simp only [List.mem_append, List.mem_singleton] at he
                   rcases he with he | rfl
                   · have := h1 e he; dsimp only; omega
                   · dsimp only; omega)
                | (intro e₁ he₁ e₂ he₂ hqeq
                   simp only [List.mem_append, List.mem_singleton] at he₁ he₂
                   rcases he₁ with he₁ | rfl <;> rcases he₂ with he₂ | rfl
                   · exact h2 e₁ he₁ e₂ he₂ hqeq
                   · have := h1 e₁ he₁; have := congrArg Fin.val hqeq; dsimp only at this; omega
                   · have := h1 e₂ he₂; have := congrArg Fin.val hqeq; dsimp only at this; omega
                   · rfl)
                | (intro e he
                   simp only [List.mem_append, List.mem_singleton] at he
                   rcases he with he | rfl
                   · exact h3 e he
                   · exact hadm.2)
                | (intro e he
                   simp only [List.mem_append, List.mem_singleton] at he
                   rcases he with he | rfl
                   · exact h4 e he
                   · exact ⟨tok, hbc⟩)
                | exact h5
                | exact h6
              · rw [dite_eq_right hadm] at hr
                simp only [support_pure, Set.mem_singleton_iff] at hr
                cases hr
                first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          | inr tpReq =>
              rw [simulateQ_chainReal_tp] at hr
              by_cases hadm : admissible3P tpReq = true
              · simp only [hadm, ↓reduceIte, mem_support_bind_iff, support_pure,
                  Set.mem_singleton_iff] at hr
                rcases hr with ⟨sig, _, heq⟩
                cases heq
                first
                | exact h1
                | exact h2
                | exact h3
                | exact h4
                | (intro q hq
                   simp only [List.mem_append, List.mem_singleton] at hq
                   rcases hq with hq | rfl
                   · exact h5 q hq
                   · exact hadm)
                | (intro e he
                   simp only [List.mem_append, List.mem_singleton] at he
                   rcases he with he | rfl
                   · obtain ⟨q, hqm, hqa, heq⟩ := h6 e he
                     exact ⟨q, List.mem_append_left _ hqm, hqa, heq⟩
                   · exact ⟨tpReq, List.mem_append_right _ (by simp), hadm, rfl⟩)
              · simp only [hadm, Bool.false_eq_true, ↓reduceIte, support_pure,
                  Set.mem_singleton_iff] at hr
                cases hr
                first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

private lemma runWithSigningOracle_chainSim (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool) (g : Fin (1 + Q * L))
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (pkStar skStar extPk extSk : ByteArray)
    {α : Type} (oa : OracleComp (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec)) α) :
    ∀ (st : ChainAndTpState L Q),
      (do
        let (res, l) ← (S.algOf alg).runWithSigningOracle pkStar skStar
          ((simulateQ (chainSimImpl S alg extAlg L Q admissibleChain admissible3P g
            (Function.update unexp g (pkStar, ByteArray.empty)) tail extPk extSk) oa).run st)
        pure (res, chainSlotLog g st.minted ++ l)) =
      (fun (a, st') => ((a, st'), chainSlotLog g st'.minted)) <$>
        (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P
          (Function.update unexp g (pkStar, skStar)) tail extPk extSk) oa).run st := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st
      simp [StateT.run_pure]
  | query_bind q k ih =>
      intro st
      cases q with
      | inl n =>
          simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
            simulateQ_chainSim_inl, simulateQ_chainReal_inl,
            map_eq_bind_pure_comp, Function.comp_def, runWithSigningOracle_liftProb,
            bind_assoc, pure_bind, List.nil_append]
          refine congrArg (fun f => (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= f) ?_
          funext x
          simpa using ih x st
      | inr q' =>
        cases q' with
        | inl datas =>
            simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
              simulateQ_chainSim_mint, simulateQ_chainReal_mint]
            by_cases hadm : st.cnt < Q ∧ admissibleChain datas = true
            · let qIdx : Fin Q := ⟨st.cnt, hadm.1⟩
              rw [dite_eq_left hadm, dite_eq_left hadm]
              simp only [runWithSigningOracle_bind, runWithSigningOracle_buildChainPrefixAtSlot,
                runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.append_nil]
              refine congrArg (fun f => buildChainPrefix S alg L datas
                (chainKeysOf (Function.update unexp g (pkStar, skStar)) tail qIdx) L (Nat.le_refl L) >>= f) ?_
              funext ⟨tok, pairs⟩
              let entry : MintedChainEntry L Q := { qIdx := qIdx, datas := datas, pairs := pairs }
              have hlogEq :
                  (match slotOf L Q g with
                   | none => [⟨(pairs ⟨0, by omega⟩).1, (pairs ⟨0, by omega⟩).2⟩]
                   | some (q₀, k₀) =>
                       if h : qIdx = q₀ ∧ k₀.val + 1 ≤ L then
                         [⟨(pairs ⟨k₀.val + 1, by omega⟩).1, (pairs ⟨k₀.val + 1, by omega⟩).2⟩]
                       else []) = chainSlotLog g [entry] := by
                unfold chainSlotLog
                cases slotOf L Q g with
                | none => rfl
                | some p =>
                    rcases p with ⟨q₀, k₀⟩
                    by_cases hq : qIdx = q₀
                    · have hle : qIdx = q₀ ∧ k₀.val + 1 ≤ L := ⟨hq, k₀.isLt⟩
                      simp [hle, entry, Fin.succ]
                    · simp [hq, entry]
              rw [hlogEq]
              have hih := ih (some tok) { st with cnt := st.cnt + 1, minted := st.minted ++ [entry] }
              rw [chainSlotLog_append_singleton] at hih
              simpa [List.append_assoc, qIdx, entry] using hih
            · rw [dite_eq_right hadm, dite_eq_right hadm]
              simp only [runWithSigningOracle_pure, pure_bind, List.nil_append]
              simpa using ih none st
        | inr tpReq =>
            simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
              simulateQ_chainSim_tp, simulateQ_chainReal_tp]
            by_cases hadm : admissible3P tpReq = true
            · simp only [hadm, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_liftProb,
                runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.nil_append]
              refine congrArg (fun f => (S.algOf extAlg).sign extPk extSk _ >>= f) (funext fun sig => ?_)
              simpa [List.append_assoc] using ih sig { st with
                tpQueried := st.tpQueried ++ [tpReq]
                tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 tpReq.1 tpReq.2, sig⟩] }
            · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWithSigningOracle_pure,
                pure_bind, List.nil_append]
              simpa using ih ByteArray.empty st

private lemma runWithSigningOracle_chainTpSim (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (extPk extSk : ByteArray)
    {α : Type} (oa : OracleComp (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec)) α) :
    ∀ (st : ChainAndTpState L Q),
      (do
        let (res, l) ← (S.algOf extAlg).runWithSigningOracle extPk extSk
          ((simulateQ (chainTpSimImpl S alg L Q admissibleChain admissible3P unexp tail) oa).run st)
        pure (res, st.tpLog ++ l)) =
      (fun (a, st') => ((a, st'), st'.tpLog)) <$>
        (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P
          unexp tail extPk extSk) oa).run st := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st
      simp [StateT.run_pure]
  | query_bind q k ih =>
      intro st
      cases q with
      | inl n =>
          simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
            simulateQ_chainTpSim_inl, simulateQ_chainReal_inl,
            map_eq_bind_pure_comp, Function.comp_def, runWithSigningOracle_liftProb,
            bind_assoc, pure_bind, List.nil_append]
          refine congrArg (fun f => (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= f) ?_
          funext x
          simpa using ih x st
      | inr q' =>
        cases q' with
        | inl datas =>
            simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
              simulateQ_chainTpSim_mint, simulateQ_chainReal_mint]
            by_cases hadm : st.cnt < Q ∧ admissibleChain datas = true
            · rw [dite_eq_left hadm, dite_eq_left hadm]
              simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
                runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.nil_append]
              refine congrArg (fun f => buildChainPrefix S alg L datas
                (chainKeysOf unexp tail ⟨st.cnt, hadm.1⟩) L (Nat.le_refl L) >>= f) ?_
              funext ⟨tok, pairs⟩
              simpa [List.append_assoc] using ih (some tok) { st with
                cnt := st.cnt + 1
                minted := st.minted ++ [{ qIdx := ⟨st.cnt, hadm.1⟩, datas := datas, pairs := pairs }] }
            · rw [dite_eq_right hadm, dite_eq_right hadm]
              simp only [runWithSigningOracle_pure, pure_bind, List.nil_append]
              simpa using ih none st
        | inr tpReq =>
            simp only [simulateQ_bind, StateT.run_bind, runWithSigningOracle_bind,
              simulateQ_chainTpSim_tp, simulateQ_chainReal_tp]
            by_cases hadm : admissible3P tpReq = true
            · simp only [hadm, ↓reduceIte, runWithSigningOracle_bind, runWithSigningOracle_signQuery,
                runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
                bind_assoc, pure_bind, List.append_nil]
              refine congrArg (fun f => (S.algOf extAlg).sign extPk extSk _ >>= f) (funext fun sig => ?_)
              simpa [List.append_assoc] using ih sig { st with
                tpQueried := st.tpQueried ++ [tpReq]
                tpLog := st.tpLog ++ [⟨Payload.externalPayloadV1 tpReq.1 tpReq.2, sig⟩] }
            · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWithSigningOracle_pure,
                pure_bind, List.nil_append]
              simpa using ih ByteArray.empty st

/-- Full transcript generated by the `Q`-query adaptive `(L + 1)`-block chain-minting + third-party experiment. -/
def adaptiveChainMintAndTpTranscript (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    (L Q : ℕ) (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveChainAndThirdPartyAdversary L) :
    ProbComp ((Fin (1 + Q * L) → ByteArray × ByteArray) ×
      (Fin Q → ByteArray × ByteArray) × ByteArray ×
      List (MintedChainEntry L Q) × List (ByteArray × Signature) × RawToken) := do
  let unexp ← sampleKeyVec (1 + Q * L) (S.algOf alg).keygen
  let tail ← sampleKeyVec Q (S.algOf alg).keygen
  let (extPk, extSk) ← (S.algOf extAlg).keygen
  let (tok', st) ←
    (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P
      unexp tail extPk extSk) (adv.main (unexp ⟨0, by omega⟩).1 extPk)).run ⟨0, [], [], []⟩
  pure (unexp, tail, extPk, st.minted, st.tpQueried, tok')

/-- Support invariant for `adaptiveChainMintAndTpTranscript`, giving callers direct access to
    admissibility and `buildChainPrefix` support witnesses for every minted entry. -/
theorem adaptiveChainMintAndTpTranscript_support_inv
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveChainAndThirdPartyAdversary L)
    {unexp tail extPk minted tpQueried tok'}
    (hsupp : (unexp, tail, extPk, minted, tpQueried, tok') ∈
      support (adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv)) :
    unexp ∈ support (sampleKeyVec (1 + Q * L) (S.algOf alg).keygen) ∧
    tail ∈ support (sampleKeyVec Q (S.algOf alg).keygen) ∧
    (∀ e ∈ minted, admissibleChain e.datas = true) ∧
    (∀ e ∈ minted, ∃ tok, (tok, e.pairs) ∈
      support (buildChainPrefix S alg L e.datas (chainKeysOf unexp tail e.qIdx) L (Nat.le_refl L))) ∧
    (∀ q ∈ tpQueried, admissible3P q = true) := by
  simp only [adaptiveChainMintAndTpTranscript, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hsupp
  rcases hsupp with ⟨u, hu, tl, ht, ⟨extPk', extSk'⟩, _, ts, hts, heq⟩
  cases heq
  have hinv := chainAndTpReal_inv S alg extAlg L Q admissibleChain admissible3P
    unexp tail extPk' extSk' (adv.main (unexp ⟨0, by omega⟩).1 extPk') ⟨0, [], [], []⟩
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hts
  exact ⟨hu, ht, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1⟩

/-- Full transcript generated by the `Q`-query adaptive `(L + 1)`-block chain-minting + third-party
    experiment, polymorphic in the adversary's output type `α` (e.g., raw serialized `ByteArray`). -/
def adaptiveChainMintAndTpTranscriptGen {α : Type} (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (runAdv : ByteArray → ByteArray →
      OracleComp (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec)) α) :
    ProbComp ((Fin (1 + Q * L) → ByteArray × ByteArray) ×
      (Fin Q → ByteArray × ByteArray) × ByteArray ×
      List (MintedChainEntry L Q) × List (ByteArray × Signature) × α) := do
  let unexp ← sampleKeyVec (1 + Q * L) (S.algOf alg).keygen
  let tail ← sampleKeyVec Q (S.algOf alg).keygen
  let (extPk, extSk) ← (S.algOf extAlg).keygen
  let (a, st) ←
    (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P
      unexp tail extPk extSk) (runAdv (unexp ⟨0, by omega⟩).1 extPk)).run ⟨0, [], [], []⟩
  pure (unexp, tail, extPk, st.minted, st.tpQueried, a)

/-- Functoriality relating `adaptiveChainMintAndTpTranscript` and `adaptiveChainMintAndTpTranscriptGen`. -/
theorem adaptiveChainMintAndTpTranscript_map_gen {α : Type} (S : DeterministicSuite unifSpec)
    (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (runAdv : ByteArray → ByteArray →
      OracleComp (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec)) α)
    (f : α → RawToken) :
    adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P
      ⟨fun r e => f <$> runAdv r e⟩ =
    (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, f t.2.2.2.2.2)) <$>
      adaptiveChainMintAndTpTranscriptGen S alg extAlg L Q admissibleChain admissible3P runAdv := by
  simp only [adaptiveChainMintAndTpTranscript, adaptiveChainMintAndTpTranscriptGen,
    map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]

/-- Support invariant for `adaptiveChainMintAndTpTranscriptGen`. -/
theorem adaptiveChainMintAndTpTranscriptGen_support_inv {α : Type}
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (runAdv : ByteArray → ByteArray →
      OracleComp (unifSpec + (ChainMintOracleSpec L + ThirdPartyOracleSpec)) α)
    {unexp tail extPk minted tpQueried a}
    (hsupp : (unexp, tail, extPk, minted, tpQueried, a) ∈
      support (adaptiveChainMintAndTpTranscriptGen S alg extAlg L Q admissibleChain admissible3P runAdv)) :
    unexp ∈ support (sampleKeyVec (1 + Q * L) (S.algOf alg).keygen) ∧
    tail ∈ support (sampleKeyVec Q (S.algOf alg).keygen) ∧
    (∀ e ∈ minted, admissibleChain e.datas = true) ∧
    (∀ e ∈ minted, ∃ tok, (tok, e.pairs) ∈
      support (buildChainPrefix S alg L e.datas (chainKeysOf unexp tail e.qIdx) L (Nat.le_refl L))) ∧
    (∀ q ∈ tpQueried, admissible3P q = true) := by
  simp only [adaptiveChainMintAndTpTranscriptGen, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hsupp
  rcases hsupp with ⟨u, hu, tl, ht, ⟨extPk', extSk'⟩, _, ts, hts, heq⟩
  cases heq
  have hinv := chainAndTpReal_inv S alg extAlg L Q admissibleChain admissible3P
    unexp tail extPk' extSk' (runAdv (unexp ⟨0, by omega⟩).1 extPk') ⟨0, [], [], []⟩
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hts
  exact ⟨hu, ht, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1⟩

/-- Chain-forgery event in Model 2: `tok'` verifies under `unexp 0`, and either its block-0 payload
    matches no minted chain's block-0 payload, or it triggers `chainForgeAt` at some attenuation
    position `k.succ` of some minted chain `e ∈ minted`. -/
def adaptiveChainForgeEvent (S : DeterministicSuite unifSpec) (alg : Algorithm)
    {L Q : ℕ} (unexp : Fin (1 + Q * L) → ByteArray × ByteArray)
    (tail : Fin Q → ByteArray × ByteArray)
    (minted : List (MintedChainEntry L Q)) (tok' : RawToken) : Prop :=
  let rootPk : PublicKey := ⟨alg, (unexp ⟨0, by omega⟩).1⟩
  verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
  ((∃ msg0, blockPayloadAt tok' 0 = .ok msg0 ∧ ∀ e ∈ minted, msg0 ≠ (e.pairs ⟨0, by omega⟩).1) ∨
   (∃ e ∈ minted, ∃ k : Fin L,
     chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok' k.succ = true))

/-- Concrete combined winning condition for `adaptive_multiblock_mint_and_tp_unforgeable`. -/
noncomputable def adaptiveChainMintAndTpWin (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm)
    {L Q : ℕ} (unexp : Fin (1 + Q * L) → ByteArray × ByteArray)
    (tail : Fin Q → ByteArray × ByteArray) (extPk : ByteArray)
    (minted : List (MintedChainEntry L Q)) (tpQueried : List (ByteArray × Signature))
    (tok' : RawToken) : Bool :=
  decide (adaptiveChainForgeEvent S alg unexp tail minted tok' ∨
    adaptiveRootTpForgeEvent S alg extAlg (unexp ⟨0, by omega⟩).1 extPk tpQueried tok')

/-- Extract a candidate `(msg, sig)` forgery for guessed unexposed key index `g : Fin (1 + Q * L)`. -/
def extractAdaptiveChainForgery (S : DeterministicSuite unifSpec) (alg : Algorithm) {L Q : ℕ}
    (g : Fin (1 + Q * L)) (pkStar : ByteArray) (tok' : RawToken) :
    ProbComp (ByteArray × Signature) :=
  match slotOf L Q g with
  | none =>
      let msg0 := match blockPayloadAt tok' 0 with | .ok m => m | .error _ => ByteArray.empty
      pure (msg0, tok'.authority.signature)
  | some (_, k₀) =>
      extractChainForgery S alg pkStar tok' k₀.succ

/-- Explicit black-box EUF-CMA reduction against the `(1 + Q * L)` unexposed chain keys in Model 2. -/
def adaptiveChainReduction (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveChainAndThirdPartyAdversary L) :
    SignatureAlg.UnforgeableAdversary (S.algOf alg) where
  main pkStar := do
    let gRaw ← liftProb $[0..(Q * L)]
    let g : Fin (1 + Q * L) := ⟨gRaw.val, by omega⟩
    let unexp ← liftProb (sampleKeyVec (1 + Q * L) (S.algOf alg).keygen)
    let tail ← liftProb (sampleKeyVec Q (S.algOf alg).keygen)
    let (extPk, extSk) ← liftProb (S.algOf extAlg).keygen
    let unexpSim := Function.update unexp g (pkStar, ByteArray.empty)
    let (tok', _) ←
      (simulateQ (chainSimImpl S alg extAlg L Q admissibleChain admissible3P g
        unexpSim tail extPk extSk)
        (adv.main (unexpSim ⟨0, by omega⟩).1 extPk)).run ⟨0, [], [], []⟩
    liftProb (extractAdaptiveChainForgery S alg g pkStar tok')

/-- Explicit black-box EUF-CMA reduction against `extPk` in Model 2. -/
def adaptiveChainTpReduction (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (adv : AdaptiveChainAndThirdPartyAdversary L) :
    SignatureAlg.UnforgeableAdversary (S.algOf extAlg) where
  main extPk := do
    let unexp ← liftProb (sampleKeyVec (1 + Q * L) (S.algOf alg).keygen)
    let tail ← liftProb (sampleKeyVec Q (S.algOf alg).keygen)
    let (tok', st) ←
      (simulateQ (chainTpSimImpl S alg L Q admissibleChain admissible3P unexp tail)
        (adv.main (unexp ⟨0, by omega⟩).1 extPk)).run ⟨0, [], [], []⟩
    pure (extractFirstUnqueriedExtForgery ⟨extAlg, extPk⟩ st.tpQueried tok')

private noncomputable def chainForgeAtSlot {L Q : ℕ} (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (unexp : Fin (1 + Q * L) → ByteArray × ByteArray) (tail : Fin Q → ByteArray × ByteArray)
    (minted : List (MintedChainEntry L Q)) (tok' : RawToken) (g : Fin (1 + Q * L)) : Bool :=
  let rootPk : PublicKey := ⟨alg, (unexp ⟨0, by omega⟩).1⟩
  decide (verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
    match slotOf L Q g with
    | none =>
        ∃ msg0, blockPayloadAt tok' 0 = .ok msg0 ∧ ∀ e ∈ minted, msg0 ≠ (e.pairs ⟨0, by omega⟩).1
    | some (q₀, k₀) =>
        ∃ e ∈ minted, e.qIdx = q₀ ∧
          chainForgeAt S alg L (chainKeysOf unexp tail e.qIdx) e.pairs tok' k₀.succ = true)

/-- **Reusable Model 2 Chain-Only Bound (`(1 + Q * L)×` EUF-CMA)**: for any winning predicate `win`
    over the Model 2 transcript implying `adaptiveChainForgeEvent` (no third-party forgery term),
    its probability is bounded by `(1 + Q * L)` times the EUF-CMA advantage of `adaptiveChainReduction`. -/
theorem adaptive_multiblock_mint_bound
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : AdaptiveChainAndThirdPartyAdversary L)
    (win : (Fin (1 + Q * L) → ByteArray × ByteArray) →
      (Fin Q → ByteArray × ByteArray) → ByteArray →
      List (MintedChainEntry L Q) → List (ByteArray × Signature) → RawToken → Bool)
    (himp : ∀ unexp tail extPk minted tpQueried tok',
      (unexp, tail, extPk, minted, tpQueried, tok') ∈
        support (adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv) →
      win unexp tail extPk minted tpQueried tok' = true →
      adaptiveChainForgeEvent S alg unexp tail minted tok') :
    ProbCompRuntime.probComp.evalDist (do
      let t ← adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv
      pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)) {true} ≤
      (1 + Q * L : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveChainReduction S alg extAlg L Q admissibleChain admissible3P adv) := by
  let joint : ProbComp ((Fin (1 + Q * L) → ByteArray × ByteArray) ×
      (Fin Q → ByteArray × ByteArray) × ByteArray × RawToken × ChainAndTpState L Q) := do
    let unexp ← sampleKeyVec (1 + Q * L) (S.algOf alg).keygen
    let tail ← sampleKeyVec Q (S.algOf alg).keygen
    let (extPk, extSk) ← (S.algOf extAlg).keygen
    let (tok', st) ←
      (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P
        unexp tail extPk extSk) (adv.main (unexp ⟨0, by omega⟩).1 extPk)).run ⟨0, [], [], []⟩
    pure (unexp, tail, extPk, tok', st)
  have hWinEq :
      (do
        let t ← adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv
        pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)) =
      (joint >>= fun t => pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.2.minted t.2.2.2.2.tpQueried t.2.2.2.1)) := by
    simp [adaptiveChainMintAndTpTranscript, joint]
  let slotOfRaw : Fin (Q * L + 1) → Fin (1 + Q * L) := fun gRaw => ⟨gRaw.val, by omega⟩
  let jointAt : Fin (Q * L + 1) → ProbComp (((Fin (1 + Q * L) → ByteArray × ByteArray) ×
      (Fin Q → ByteArray × ByteArray) × ByteArray × RawToken × ChainAndTpState L Q) ×
      (ByteArray × Signature)) := fun gRaw => do
    let t ← joint
    let g := slotOfRaw gRaw
    let forge ← extractAdaptiveChainForgery S alg g (t.1 g).1 t.2.2.2.1
    pure (t, forge)
  let redCheck : Fin (Q * L + 1) →
      (((Fin (1 + Q * L) → ByteArray × ByteArray) ×
        (Fin Q → ByteArray × ByteArray) × ByteArray × RawToken × ChainAndTpState L Q) ×
        (ByteArray × Signature)) → Bool := fun gRaw p =>
    let ((unexp, _, _, _, st), forge) := p
    let g := slotOfRaw gRaw
    !QueryLog.wasQueried (chainSlotLog g st.minted) forge.1 &&
      S.verifyFn alg (unexp g).1 forge.1 forge.2
  have hRedAvg :
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveChainReduction S alg extAlg L Q admissibleChain admissible3P adv) =
        (∑ gRaw : Fin (Q * L + 1), 𝒟[jointAt gRaw >>= fun p => pure (redCheck gRaw p)] {true}) /
          (Q * L + 1 : ℝ≥0∞) := by
    rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
    unfold SignatureAlg.unforgeableExperiment adaptiveChainReduction
    simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      List.nil_append, List.append_nil, S.verify_eq]
    rw [OracleComp.evalDist_bind_bind_swap_of_uniform (S.algOf alg).keygen $[0..(Q * L)]]
    let : MeasurableSpace (Fin (Q * L + 1)) := ⊤
    rw [evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
      ProbComp.lintegral_evalDist_uniformFin]
    rw [show (Q * L + 1 : ℝ≥0∞) = ((Q * L : ℕ) : ℝ≥0∞) + 1 by push_cast; rfl]
    congr 1
    refine Finset.sum_congr rfl fun gRaw _ => congrArg (fun (μ : Measure Bool) => μ {true}) ?_
    let g := slotOfRaw gRaw
    let cont : (Fin (1 + Q * L) → ByteArray × ByteArray) → ProbComp Bool := fun unexpReal => do
      let tail ← sampleKeyVec Q (S.algOf alg).keygen
      let (extPk, extSk) ← (S.algOf extAlg).keygen
      let (tok', st) ←
        (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P
          unexpReal tail extPk extSk) (adv.main (unexpReal ⟨0, by omega⟩).1 extPk)).run ⟨0, [], [], []⟩
      let forge ← extractAdaptiveChainForgery S alg g (unexpReal g).1 tok'
      pure (redCheck gRaw ((unexpReal, tail, extPk, tok', st), forge))
    have hstep1 :
        𝒟[do
            let kp ← (S.algOf alg).keygen
            let unexp ← sampleKeyVec (1 + Q * L) (S.algOf alg).keygen
            let tail ← sampleKeyVec Q (S.algOf alg).keygen
            let (extPk, extSk) ← (S.algOf extAlg).keygen
            let unexpSim := Function.update unexp g (kp.1, ByteArray.empty)
            let res ← (S.algOf alg).runWithSigningOracle kp.1 kp.2
              ((simulateQ (chainSimImpl S alg extAlg L Q admissibleChain admissible3P g
                unexpSim tail extPk extSk) (adv.main (unexpSim ⟨0, by omega⟩).1 extPk)).run ⟨0, [], [], []⟩)
            let forge ← extractAdaptiveChainForgery S alg g kp.1 res.1.1
            pure (!@QueryLog.wasQueried _ _ (Classical.typeDecidableEq _) res.2 forge.1 &&
              S.verifyFn alg kp.1 forge.1 forge.2)] =
        𝒟[(do
            let kp ← (S.algOf alg).keygen
            let unexp ← sampleKeyVec (1 + Q * L) (S.algOf alg).keygen
            pure (Function.update unexp g kp)) >>= cont] := by
      simp only [cont, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨pkStar, skStar⟩ _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun unexp _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun tail _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨extPk, extSk⟩ _ => ?_
      have h0 : (Function.update unexp g (pkStar, ByteArray.empty) ⟨0, by omega⟩).1 =
          (Function.update unexp g (pkStar, skStar) ⟨0, by omega⟩).1 := by
        by_cases hg0 : (⟨0, by omega⟩ : Fin (1 + Q * L)) = g
        · rw [hg0]; simp
        · rw [Function.update_of_ne hg0, Function.update_of_ne hg0]
      have hsim := runWithSigningOracle_chainSim S alg extAlg L Q admissibleChain admissible3P g
        unexp tail pkStar skStar extPk extSk
        (adv.main (Function.update unexp g (pkStar, skStar) ⟨0, by omega⟩).1 extPk) ⟨0, [], [], []⟩
      have hlogNil : chainSlotLog (L := L) (Q := Q) g [] = [] := by
        simp only [chainSlotLog]; cases slotOf L Q g <;> simp
      simp only [hlogNil, List.nil_append] at hsim
      refine congrArg (fun c => 𝒟[c]) ?_
      rw [h0]
      have hsim' := congrArg (fun c => c >>= fun res => do
        let forge ← extractAdaptiveChainForgery S alg g pkStar res.1.1
        pure (!@QueryLog.wasQueried _ _ (Classical.typeDecidableEq _) res.2 forge.1 &&
          S.verifyFn alg pkStar forge.1 forge.2)) hsim
      simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def,
        Function.update_self] at hsim' ⊢
      refine hsim'.trans ?_
      simp only [redCheck, g, Function.update_self]
      congr 1; funext ⟨tok', st⟩; congr 1; funext forge; congr 1; congr 1; convert rfl
    have hstep2 :
        𝒟[(do
            let kp ← (S.algOf alg).keygen
            let unexp ← sampleKeyVec (1 + Q * L) (S.algOf alg).keygen
            pure (Function.update unexp g kp)) >>= cont] =
        𝒟[jointAt gRaw >>= fun p => pure (redCheck gRaw p)] := by
      rw [show (jointAt gRaw >>= fun p => pure (redCheck gRaw p)) =
          sampleKeyVec (1 + Q * L) (S.algOf alg).keygen >>= cont by
        simp only [jointAt, joint, cont, g, bind_assoc, pure_bind]]
      exact OracleComp.evalDist_bind_congr_left_of_forall
        (fun [MeasurableSpace _] => evalDist_update_sampleKeyVec (S.algOf alg).keygen (1 + Q * L) g) cont
    exact hstep1.trans hstep2
  have hAtLe : ∀ gRaw : Fin (Q * L + 1),
      𝒟[joint >>= fun t => pure (chainForgeAtSlot S alg t.1 t.2.1 t.2.2.2.2.minted t.2.2.2.1 (slotOfRaw gRaw))] {true} ≤
        𝒟[jointAt gRaw >>= fun p => pure (redCheck gRaw p)] {true} := by
    intro gRaw
    let g := slotOfRaw gRaw
    have hMarg :
        𝒟[joint >>= fun t => pure (chainForgeAtSlot S alg t.1 t.2.1 t.2.2.2.2.minted t.2.2.2.1 g)] {true} =
        𝒟[jointAt gRaw >>= fun p => pure (chainForgeAtSlot S alg p.1.1 p.1.2.1 p.1.2.2.2.2.minted p.1.2.2.2.1 g)] {true} := by
      refine congrArg (fun (μ : Measure Bool) => μ {true}) ?_
      simp only [jointAt, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support joint _ _ fun t _ => ?_
      exact (evalDist_bind_const (extractAdaptiveChainForgery S alg g (t.1 g).1 t.2.2.2.1) _).symm
    rw [hMarg]
    refine evalDist_bind_pure_bool_le (jointAt gRaw) _ _ ?_
    rintro ⟨⟨unexp, tail, extPk, tok', st⟩, forge⟩ hsupp hf
    have ⟨htSupp, hforgeSupp⟩ :
        (unexp, tail, extPk, tok', st) ∈ support joint ∧
        forge ∈ support (extractAdaptiveChainForgery S alg g (unexp g).1 tok') := by
      simp only [jointAt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨t, ht, f, hfs, heq⟩
      cases heq; exact ⟨ht, hfs⟩
    have hInv :
        (∀ e₁ ∈ st.minted, ∀ e₂ ∈ st.minted, e₁.qIdx = e₂.qIdx → e₁ = e₂) ∧
        (∀ e ∈ st.minted, ∃ tok, (tok, e.pairs) ∈
          support (buildChainPrefix S alg L e.datas (chainKeysOf unexp tail e.qIdx) L (Nat.le_refl L))) := by
      simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at htSupp
      rcases htSupp with ⟨u, _, tl, _, ⟨ep, es⟩, _, ts, hts, heq⟩
      cases heq
      have hfull := chainAndTpReal_inv S alg extAlg L Q admissibleChain admissible3P
        unexp tail ep es (adv.main (unexp ⟨0, by omega⟩).1 ep) ⟨0, [], [], []⟩
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hts
      exact ⟨hfull.2.1, hfull.2.2.2.1⟩
    rw [chainForgeAtSlot, decide_eq_true_eq] at hf
    obtain ⟨hver, hcase⟩ := hf
    let rootPk : PublicKey := ⟨alg, (unexp ⟨0, by omega⟩).1⟩
    have hValid := (verifyChain_ok_iff S rootPk tok' true).mp hver
    cases hs : slotOf L Q g with
    | none =>
        rw [hs] at hcase
        obtain ⟨msg0, hmsg0, hfresh0⟩ := hcase
        have hg0 : g = ⟨0, by omega⟩ := by
          dsimp only [slotOf] at hs; split at hs; exact Fin.ext ‹_›; cases hs
        simp only [extractAdaptiveChainForgery, hs, hmsg0, support_pure, Set.mem_singleton_iff] at hforgeSupp
        subst hforgeSupp
        obtain ⟨msg0', hmsg0', hv0⟩ := hValid.2.1 0 (Nat.zero_le _)
        rw [hmsg0] at hmsg0'; cases hmsg0'
        have hnotQ : QueryLog.wasQueried (chainSlotLog g st.minted) msg0 = false := by
          rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
          intro hmem
          simp only [chainSlotLog, hs, List.mem_map] at hmem
          rcases hmem with ⟨_, ⟨e, heM, rfl⟩, heq⟩
          exact hfresh0 e heM heq.symm
        change (!QueryLog.wasQueried (chainSlotLog g st.minted) msg0 &&
          S.verifyFn alg (unexp g).1 msg0 tok'.authority.signature) = true
        rw [hnotQ, hg0]
        simpa [rootPk, blockKey, blockAt] using hv0
    | some p =>
        rcases p with ⟨q₀, k₀⟩
        rw [hs] at hcase
        obtain ⟨e, heM, heqIdx, hcf⟩ := hcase
        have hgEq : g = slotIdxOf q₀ k₀ := by
          have hne0 : g.val ≠ 0 := by
            intro h0; have : slotOf L Q g = none := by simp [slotOf, h0]
            rw [this] at hs; cases hs
          simp only [slotOf, hne0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hs
          refine Fin.ext ?_
          have hq : q₀.val = (g.val - 1) / L := (congrArg Fin.val hs.1).symm
          have hk : k₀.val = (g.val - 1) % L := (congrArg Fin.val hs.2).symm
          have hdm := Nat.div_add_mod (g.val - 1) L
          rw [Nat.mul_comm] at hdm
          simp [slotIdxOf, hq, hk]; omega
        have hpkEq : (chainKeysOf unexp tail e.qIdx k₀.succ.castSucc).1 = (unexp g).1 := by
          rw [chainKeysOf_castSucc, heqIdx, hgEq]
          congr 1
        have hLogSub : ∀ m, m ∈ (chainSlotLog g st.minted).map (·.fst) → m = (e.pairs k₀.succ).1 := by
          intro m hm
          simp only [chainSlotLog, hs, List.mem_map, List.mem_filter, beq_iff_eq] at hm
          rcases hm with ⟨_, ⟨e', ⟨he'M, he'q⟩, rfl⟩, rfl⟩
          have heEq : e' = e := hInv.1 e' he'M e heM (he'q.trans heqIdx.symm)
          rw [heEq]
        simp only [extractAdaptiveChainForgery, hs] at hforgeSupp
        rw [chainForgeAt, decide_eq_true_eq] at hcf
        obtain ⟨_, hbranches⟩ := hcf
        cases hbranches with
        | inl hblk =>
            obtain ⟨hle, hkey, msg, hmsg, hne⟩ := hblk
            obtain ⟨msg', hmsg', hv⟩ := hValid.2.1 k₀.succ.val hle
            rw [hmsg] at hmsg'; cases hmsg'
            have hkey' : blockKey rootPk tok' k₀.succ.val =
                ⟨alg, (chainKeysOf unexp tail e.qIdx k₀.succ.castSucc).1⟩ := by
              simpa [rootPk, chainKeysOf] using hkey
            rw [hkey', hpkEq] at hv
            simp only [extractChainForgery, hle, ↓reduceIte, hmsg, support_pure,
              Set.mem_singleton_iff] at hforgeSupp
            subst hforgeSupp
            have hnotQ : QueryLog.wasQueried (chainSlotLog g st.minted) msg = false := by
              rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
              exact fun hm => hne (hLogSub msg hm)
            change (!QueryLog.wasQueried (chainSlotLog g st.minted) msg &&
              S.verifyFn alg (unexp g).1 msg (blockAt tok' k₀.succ.val).signature) = true
            rw [hnotQ]
            simpa using hv
        | inr htrunc =>
            obtain ⟨heqSz, hlastKey, hproof⟩ := htrunc
            have hnotLe : ¬ (k₀.succ.val ≤ tok'.blocks.size) := by
              have : k₀.succ.val = tok'.blocks.size + 1 := heqSz
              omega
            cases hpr : tok'.proof with
            | finalSignature finalSig =>
                rw [hpr] at hproof
                have hsealVer := hValid.2.2.2
                rw [hpr] at hsealVer
                simp only [extractChainForgery, hnotLe, ↓reduceIte, hpr, support_pure,
                  Set.mem_singleton_iff] at hforgeSupp
                subst hforgeSupp
                have hnotQ : QueryLog.wasQueried (chainSlotLog g st.minted)
                    (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature) = false := by
                  rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
                  exact fun hm => hproof (hLogSub _ hm)
                change (!QueryLog.wasQueried (chainSlotLog g st.minted) _ &&
                  S.verifyFn alg (unexp g).1 _ finalSig) = true
                rw [hnotQ]
                have hkval : tok'.lastBlock.nextKey = ⟨alg, (unexp g).1⟩ := hlastKey.trans (by rw [hpkEq])
                have hsealVer' : S.verifyFn alg (unexp g).1
                    (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature)
                    finalSig = true := by
                  change S.verifyFn tok'.lastBlock.nextKey.algorithm tok'.lastBlock.nextKey.bytes
                    (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature)
                    finalSig = true at hsealVer
                  rwa [show tok'.lastBlock.nextKey.algorithm = alg from congrArg PublicKey.algorithm hkval,
                       show tok'.lastBlock.nextKey.bytes = (unexp g).1 from congrArg PublicKey.bytes hkval] at hsealVer
                simpa using hsealVer'
            | nextSecret sk' =>
                have hpkValid := hValid.2.2.2
                rw [hpr, hlastKey, hpkEq] at hpkValid
                simp only [extractChainForgery, hnotLe, ↓reduceIte, hpr,
                  mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hforgeSupp
                rcases hforgeSupp with ⟨σ, hσ, rfl⟩
                obtain ⟨honTok, hbc⟩ := hInv.2 e heM
                have hpairNe : (e.pairs k₀.succ).1 ≠ ByteArray.empty :=
                  buildChainPrefix_pair_nonempty S alg L e.datas (chainKeysOf unexp tail e.qIdx)
                    L (Nat.le_refl L) honTok e.pairs hbc k₀.succ
                have hnotQ : QueryLog.wasQueried (chainSlotLog g st.minted) ByteArray.empty = false := by
                  rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
                  exact fun hm => hpairNe (hLogSub ByteArray.empty hm).symm
                have hv' := hSignFromSk (unexp g).1 sk' hpkValid ByteArray.empty σ hσ
                change (!QueryLog.wasQueried (chainSlotLog g st.minted) ByteArray.empty &&
                  S.verifyFn alg (unexp g).1 ByteArray.empty σ) = true
                rw [hnotQ]
                simpa using hv'
  rw [ProbCompRuntime.probComp_evalDist, hWinEq]
  have hToExists :
      𝒟[joint >>= fun t => pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.2.minted t.2.2.2.2.tpQueried t.2.2.2.1)] {true} ≤
      𝒟[joint >>= fun t => pure (decide (∃ gRaw : Fin (Q * L + 1),
        chainForgeAtSlot S alg t.1 t.2.1 t.2.2.2.2.minted t.2.2.2.1 (slotOfRaw gRaw) = true))] {true} := by
    refine evalDist_bind_pure_bool_le joint _ _ ?_
    rintro ⟨unexp, tail, extPk, tok', st⟩ hsupp hw
    have htSupp : (unexp, tail, extPk, st.minted, st.tpQueried, tok') ∈
        support (adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv) := by
      simp only [joint, adaptiveChainMintAndTpTranscript, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hsupp ⊢
      rcases hsupp with ⟨u, hu, tl, ht, kpE, hE, ts, hts, heq⟩
      cases heq
      exact ⟨unexp, hu, tail, ht, kpE, hE, ts, hts, rfl⟩
    obtain ⟨hver, hdisj⟩ := himp unexp tail extPk st.minted st.tpQueried tok' htSupp hw
    rw [decide_eq_true_eq]
    cases hdisj with
    | inl h0 =>
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [chainForgeAtSlot, decide_eq_true_eq]
        have hg0 : slotOfRaw (⟨0, by omega⟩ : Fin (Q * L + 1)) = ⟨0, by omega⟩ := rfl
        rw [hg0, slotOf_zero]
        exact ⟨hver, h0⟩
    | inr hk =>
        obtain ⟨e, heM, k, hcf⟩ := hk
        let gIdx := slotIdxOf e.qIdx k
        refine ⟨⟨gIdx.val, by omega⟩, ?_⟩
        rw [chainForgeAtSlot, decide_eq_true_eq]
        have hgEq : slotOfRaw ⟨gIdx.val, by omega⟩ = gIdx := Fin.ext rfl
        rw [hgEq, slotOf_slotIdxOf]
        exact ⟨hver, e, heM, rfl, hcf⟩
  rw [hRedAvg, show (1 + Q * L : ℝ≥0∞) = (Q * L + 1 : ℝ≥0∞) by rw [add_comm]]
  calc 𝒟[joint >>= fun t => pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.2.minted t.2.2.2.2.tpQueried t.2.2.2.1)] {true}
      ≤ 𝒟[joint >>= fun t => pure (decide (∃ gRaw : Fin (Q * L + 1),
          chainForgeAtSlot S alg t.1 t.2.1 t.2.2.2.2.minted t.2.2.2.1 (slotOfRaw gRaw) = true))] {true} :=
          hToExists
    _ ≤ ∑ gRaw : Fin (Q * L + 1),
          𝒟[joint >>= fun t => pure (chainForgeAtSlot S alg t.1 t.2.1 t.2.2.2.2.minted t.2.2.2.1 (slotOfRaw gRaw))] {true} :=
          evalDist_exists_fin_le_sum joint _
    _ ≤ ∑ gRaw : Fin (Q * L + 1), 𝒟[jointAt gRaw >>= fun p => pure (redCheck gRaw p)] {true} :=
          Finset.sum_le_sum fun gRaw _ => hAtLe gRaw
    _ = (Q * L + 1 : ℝ≥0∞) *
          ((∑ gRaw : Fin (Q * L + 1), 𝒟[jointAt gRaw >>= fun p => pure (redCheck gRaw p)] {true}) /
            (Q * L + 1 : ℝ≥0∞)) := by
          rw [ENNReal.mul_div_cancel (by positivity) (by simp [ENNReal.add_eq_top, ENNReal.mul_eq_top])]

/-- **Reusable Model 2 Combined Bound (`(1 + Q * L)× + 1×` EUF-CMA)**: for any winning predicate
    `win` over the Model 2 transcript implying either `adaptiveChainForgeEvent` or
    `adaptiveRootTpForgeEvent`, its probability is bounded by `(1 + Q * L) * Adv(chain)` +
    `Adv(ext)`. -/
theorem adaptive_multiblock_mint_and_tp_bound
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : AdaptiveChainAndThirdPartyAdversary L)
    (win : (Fin (1 + Q * L) → ByteArray × ByteArray) →
      (Fin Q → ByteArray × ByteArray) → ByteArray →
      List (MintedChainEntry L Q) → List (ByteArray × Signature) → RawToken → Bool)
    (himp : ∀ unexp tail extPk minted tpQueried tok',
      (unexp, tail, extPk, minted, tpQueried, tok') ∈
        support (adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv) →
      win unexp tail extPk minted tpQueried tok' = true →
      adaptiveChainForgeEvent S alg unexp tail minted tok' ∨
        adaptiveRootTpForgeEvent S alg extAlg (unexp ⟨0, by omega⟩).1 extPk tpQueried tok') :
    ProbCompRuntime.probComp.evalDist (do
      let t ← adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv
      pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)) {true} ≤
      (1 + Q * L : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveChainReduction S alg extAlg L Q admissibleChain admissible3P adv) +
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveChainTpReduction S alg extAlg L Q admissibleChain admissible3P adv) := by
  let JTy : Type := (Fin (1 + Q * L) → ByteArray × ByteArray) ×
      (Fin Q → ByteArray × ByteArray) × ByteArray × RawToken × ChainAndTpState L Q
  let joint : ProbComp JTy := do
    let unexp ← sampleKeyVec (1 + Q * L) (S.algOf alg).keygen
    let tail ← sampleKeyVec Q (S.algOf alg).keygen
    let (extPk, extSk) ← (S.algOf extAlg).keygen
    let (tok', st) ←
      (simulateQ (chainAndTpRealImpl S alg extAlg L Q admissibleChain admissible3P
        unexp tail extPk extSk) (adv.main (unexp ⟨0, by omega⟩).1 extPk)).run ⟨0, [], [], []⟩
    pure (unexp, tail, extPk, tok', st)
  let e1 : JTy → Bool := fun t =>
    decide (adaptiveChainForgeEvent S alg t.1 t.2.1 t.2.2.2.2.minted t.2.2.2.1)
  let e2 : JTy → Bool := fun t =>
    decide (adaptiveRootTpForgeEvent S alg extAlg (t.1 ⟨0, by omega⟩).1 t.2.2.1 t.2.2.2.2.tpQueried t.2.2.2.1)
  have hWinEq :
      (do
        let t ← adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv
        pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)) =
      (joint >>= fun t => pure (win t.1 t.2.1 t.2.2.1 t.2.2.2.2.minted t.2.2.2.2.tpQueried t.2.2.2.1)) := by
    simp [adaptiveChainMintAndTpTranscript, joint]
  rw [ProbCompRuntime.probComp_evalDist, hWinEq]
  refine le_trans (evalDist_or_bool_le_add joint _ e1 e2 ?_) ?_
  · rintro ⟨unexp, tail, extPk, tok', st⟩ hsupp hw
    have htSupp : (unexp, tail, extPk, st.minted, st.tpQueried, tok') ∈
        support (adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv) := by
      simp only [joint, adaptiveChainMintAndTpTranscript, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hsupp ⊢
      rcases hsupp with ⟨u, hu, tl, ht, kpE, hE, ts, hts, heq⟩
      cases heq
      exact ⟨unexp, hu, tail, ht, kpE, hE, ts, hts, rfl⟩
    rcases himp unexp tail extPk st.minted st.tpQueried tok' htSupp hw with h1 | h2
    · exact Or.inl (by dsimp only [e1]; rw [decide_eq_true_eq]; exact h1)
    · exact Or.inr (by dsimp only [e2]; rw [decide_eq_true_eq]; exact h2)
  have hBound1 :
      𝒟[joint >>= fun t => pure (e1 t)] {true} ≤
        (1 + Q * L : ℝ≥0∞) *
          SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
            (adaptiveChainReduction S alg extAlg L Q admissibleChain admissible3P adv) := by
    have := adaptive_multiblock_mint_bound S alg extAlg L Q admissibleChain admissible3P
      hSignFromSk adv
      (fun u tl _ m _ tk => decide (adaptiveChainForgeEvent S alg u tl m tk))
      (fun _ _ _ _ _ _ _ hw => by simp at hw; exact hw)
    simpa [ProbCompRuntime.probComp_evalDist, adaptiveChainMintAndTpTranscript, joint, e1] using this
  have hBound2 :
      𝒟[joint >>= fun t => pure (e2 t)] {true} ≤
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveChainTpReduction S alg extAlg L Q admissibleChain admissible3P adv) := by
    let g2 : JTy → Bool := fun t =>
      let forge := extractFirstUnqueriedExtForgery ⟨extAlg, t.2.2.1⟩ t.2.2.2.2.tpQueried t.2.2.2.1
      !QueryLog.wasQueried t.2.2.2.2.tpLog forge.1 && S.verifyFn extAlg t.2.2.1 forge.1 forge.2
    have hExp2 :
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveChainTpReduction S alg extAlg L Q admissibleChain admissible3P adv) =
        𝒟[joint >>= fun t => pure (g2 t)] {true} := by
      rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
      refine congrArg (fun (μ : Measure Bool) => μ {true}) ?_
      unfold SignatureAlg.unforgeableExperiment adaptiveChainTpReduction
      simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
        runWithSigningOracle_pure, S.verify_eq, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, List.nil_append, List.append_nil, joint, g2]
      rw [OracleComp.evalDist_bind_bind_swap_of_uniform (S.algOf extAlg).keygen
        (sampleKeyVec (1 + Q * L) (S.algOf alg).keygen)]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun unexp _ => ?_
      rw [OracleComp.evalDist_bind_bind_swap_of_uniform (S.algOf extAlg).keygen
        (sampleKeyVec Q (S.algOf alg).keygen)]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun tail _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨extPk, extSk⟩ _ => ?_
      refine congrArg (fun c => 𝒟[c]) ?_
      have hsim := runWithSigningOracle_chainTpSim S alg extAlg L Q admissibleChain admissible3P
        unexp tail extPk extSk (adv.main (unexp ⟨0, by omega⟩).1 extPk) ⟨0, [], [], []⟩
      simp only [List.nil_append] at hsim
      have hsim' := congrArg (fun c => c >>= fun p =>
        let forge := extractFirstUnqueriedExtForgery ⟨extAlg, extPk⟩ p.1.2.tpQueried p.1.1
        pure (!@QueryLog.wasQueried _ _ (Classical.typeDecidableEq _) p.2 forge.1 &&
          S.verifyFn extAlg extPk forge.1 forge.2)) hsim
      simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def] at hsim'
      exact hsim'.trans (by congr 1; funext x; congr 1; congr 1; convert rfl)
    rw [hExp2]
    refine evalDist_bind_pure_bool_le joint e2 g2 ?_
    rintro ⟨unexp, tail, extPk, tok', st⟩ hsupp he2
    have hInv : ∀ e ∈ st.tpLog, ∃ q ∈ st.tpQueried, admissible3P q = true ∧
        e.1 = Payload.externalPayloadV1 q.1 q.2 := by
      simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨u, _, tl, _, ⟨ep, es⟩, _, ts, hts, heq⟩
      cases heq
      exact (chainAndTpReal_inv S alg extAlg L Q admissibleChain admissible3P
        unexp tail ep es (adv.main (unexp ⟨0, by omega⟩).1 ep) ⟨0, [], [], []⟩
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hts).2.2.2.2.2
    have ⟨hver, hLogCond, hex⟩ :
        adaptiveRootTpForgeEvent S alg extAlg (unexp ⟨0, by omega⟩).1 extPk st.tpQueried tok' :=
      of_decide_eq_true he2
    obtain ⟨idx, hfind, h1, h2, ext, ps, hext, hpk, hps, hnotQ⟩ :=
      findFirstUnqueriedExtBlock_spec ⟨extAlg, extPk⟩ st.tpQueried tok' hex
    have hValid := (verifyChain_ok_iff S ⟨alg, (unexp ⟨0, by omega⟩).1⟩ tok' true).mp hver
    obtain ⟨ps', hps', hv⟩ := hValid.2.2.1 idx h1 h2 ext hext
    rw [hps] at hps'; cases hps'
    rw [hpk] at hv
    have hForgeEq : extractFirstUnqueriedExtForgery ⟨extAlg, extPk⟩ st.tpQueried tok' =
        (Payload.externalPayloadV1 (blockAt tok' idx).block ps, ext.signature) := by
      simp [extractFirstUnqueriedExtForgery, hfind, hext, hps]
    have hnotLog : QueryLog.wasQueried st.tpLog
        (Payload.externalPayloadV1 (blockAt tok' idx).block ps) = false := by
      rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
      intro hmem
      obtain ⟨e, heLog, heMsg⟩ := List.mem_map.mp hmem
      obtain ⟨q, hqMem, _, heDef⟩ := hInv e heLog
      rw [heDef] at heMsg
      obtain ⟨hns, hnoZ⟩ := hLogCond q hqMem
      obtain ⟨hd, hp⟩ := externalPayloadV1_injective_one_sided hns
        (hnoZ idx h1 h2 ext hext hpk) heMsg.symm
      exact hnotQ (by cases q; simp at hd hp; subst hd; subst hp; exact hqMem)
    simp [g2, hForgeEq, hnotLog, hv]
  exact add_le_add hBound1 hBound2

/-- **Model 2 Concrete Theorem (`(1 + Q * L)× + 1×` EUF-CMA)**: against up to `Q` adaptive
    `(L + 1)`-block chain mints and a guarded third-party oracle, forging either a chain payload /
    truncation against the minted chains or an unqueried third-party block reduces to EUF-CMA with
    factor `(1 + Q * L)` on `alg` and `1` on `extAlg`. -/
theorem adaptive_multiblock_mint_and_tp_unforgeable
    (S : DeterministicSuite unifSpec) (alg extAlg : Algorithm) (L Q : ℕ)
    (admissibleChain : (Fin (L + 1) → ByteArray) → Bool)
    (admissible3P : ByteArray × Signature → Bool)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : AdaptiveChainAndThirdPartyAdversary L) :
    ProbCompRuntime.probComp.evalDist (do
      let t ← adaptiveChainMintAndTpTranscript S alg extAlg L Q admissibleChain admissible3P adv
      pure (adaptiveChainMintAndTpWin S alg extAlg t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)) {true} ≤
      (1 + Q * L : ℝ≥0∞) *
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (adaptiveChainReduction S alg extAlg L Q admissibleChain admissible3P adv) +
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (adaptiveChainTpReduction S alg extAlg L Q admissibleChain admissible3P adv) :=
  adaptive_multiblock_mint_and_tp_bound S alg extAlg L Q admissibleChain admissible3P hSignFromSk adv
    (adaptiveChainMintAndTpWin S alg extAlg)
    (fun _ _ _ _ _ _ _ hw => by
      dsimp only [adaptiveChainMintAndTpWin] at hw
      exact of_decide_eq_true hw)

end BiscuitProofs.Crypto
