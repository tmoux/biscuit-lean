import BiscuitProofs.Crypto.VerifySpec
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
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = pk →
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
            simp only [pk_g, PublicKey.mk.injEq] at hpkEq
            simp only [extractChainForgery, hnotLe, ↓reduceIte, hpr, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hforgeSupp
            rcases hforgeSupp with ⟨σ, hσ, rfl⟩
            have hpairNe : (pairs g).1 ≠ ByteArray.empty := by
              simp only [joint, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at htSupp
              rcases htSupp with ⟨keys', _, ⟨ht', pairs'⟩, hbc, tok'', _, heq⟩
              cases heq
              exact buildChainPrefix_pair_nonempty S alg L blockDatas keys L (Nat.le_refl L) ht' pairs' hbc g
            have hnotQ := wasQueried_singleton_eq_false (σ := (pairs g).2) hpairNe
            have hver' := hSignFromSk (keys g.castSucc).1 sk' hpkEq.2 ByteArray.empty σ hσ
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

end BiscuitProofs.Crypto
