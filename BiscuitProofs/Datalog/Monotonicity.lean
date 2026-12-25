import BiscuitProofs.Datalog.Common
import BiscuitProofs.Datalog.ExprSoundness
import BiscuitProofs.Datalog.WorldIsolation

/-!
  BiscuitProofs/Datalog/Monotonicity.lean

  Formal soundness and attenuation-monotonicity proofs directly over `Biscuit.Datalog.{Ast,Expr,World}`:
  1. Expression determinism, step monotonicity, and `tryOr` error/step preservation (`ExprSoundness`)
  2. World-level isolation and step-shift preservation (`WorldIsolation`)
  3. Origin provenance soundness across `World.runRules` (`iterate_provenance`, `world_runRules_origin_provenance`)
  4. Fact non-escalation for attenuation blocks `k ≥ 1` (`fact_non_escalation`, `trustedSlice_addFact(s)_attenuation`)
  5. Authority scope isolation for `World.runRules`, check monotonicity, and `attenuation_monotonicity`
-/

namespace BiscuitProofs.Datalog

open Biscuit.Datalog
open Biscuit.Datalog.Expr
open Biscuit.Format
open Biscuit.Crypto

/-! ### Section 1: `foldlM` Rule-Pass Combinators & Origin Provenance (`World.runRules`) -/

private theorem array_foldlM_append_run {ε α β : Type}
    (a b : Array β) (init : α) (f : α → β → ExceptT ε (StateM UInt64) α) (s : UInt64) :
    ((a ++ b).foldlM (init := init) f).run.run s =
      match (a.toList.foldlM (init := init) f).run.run s with
      | (.ok mid, sa) => (b.toList.foldlM (init := mid) f).run.run sa
      | (.error e, sa) => (.error e, sa) := by
  rw [← Array.foldlM_toList, Array.toList_append, List.foldlM_append, esM_bind_run]
  cases (a.toList.foldlM (init := init) f).run.run s with
  | mk r sa => cases r <;> rfl

private theorem foldlM_runSingleRule_provenance (w : World)
    (rr : List (ScopedRule × TrustedOrigins))
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (pending : Array TaggedFact) (s : UInt64) (out : Array TaggedFact) (s' : UInt64)
    (hrun : (rr.foldlM (init := pending) fun acc (sr, trusted) =>
      World.runSingleRule w sr trusted st limits ffi acc).run.run s = (.ok out, s')) :
    ∀ tf ∈ out.toList,
      tf ∈ pending.toList ∨
      ∃ p ∈ rr, p.1.origin ∈ tf.origins.toList ∧
        ∀ o ∈ tf.origins.toList, o = p.1.origin ∨ o ∈ p.2.origins.toList :=
  list_foldlM_esM_unary (fun acc (sr, trusted) => World.runSingleRule w sr trusted st limits ffi acc)
    (fun a b _ _ => ∀ tf ∈ b.toList, tf ∈ a.toList ∨
      ∃ p ∈ rr, p.1.origin ∈ tf.origins.toList ∧
        ∀ o ∈ tf.origins.toList, o = p.1.origin ∨ o ∈ p.2.origins.toList)
    (fun _ => True)
    (fun _ _ _ _ h => .inl h)
    (fun _ _ _ _ _ _ hab hbc tf htf => (hbc tf htf).elim (hab tf) .inr)
    (fun _ _ _ _ _ => trivial)
    rr
    (fun ⟨sr, tr⟩ hp a t a' t' _ h1 tf htf =>
      ((runSingleRule_provenance w sr tr st limits ffi a t a' t' h1).2 tf htf).imp id (fun h => ⟨(sr, tr), hp, h⟩))
    pending out s s' trivial hrun

private theorem foldlM_runSingleRule_monotone (w : World)
    (rr : List (ScopedRule × TrustedOrigins))
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (pending : Array TaggedFact) (s : UInt64) (hcap : StepCapOk limits.maxSteps s)
    (out : Array TaggedFact) (s' : UInt64)
    (hrun : (rr.foldlM (init := pending) fun acc (sr, trusted) =>
      World.runSingleRule w sr trusted st limits ffi acc).run.run s = (.ok out, s')) :
    StepRel limits.maxSteps s s' :=
  list_foldlM_esM_unary (fun acc (sr, trusted) => World.runSingleRule w sr trusted st limits ffi acc)
    (fun _ _ t1 t2 => StepRel limits.maxSteps t1 t2) (StepCapOk limits.maxSteps)
    (fun _ _ h => h) (fun _ _ _ _ _ _ => StepRel.trans) (fun _ _ _ _ => StepRel.capRight)
    rr (fun ⟨sr, tr⟩ _ a t a' t' ht => runSingleRule_monotone w sr tr st limits ffi a t ht a' t')
    pending out s s' hcap hrun

private theorem foldlM_runSingleRule_prefix_shift (L : Nat) (w1 w2 : World)
    (rrT : List (ScopedRule × TrustedOrigins))
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hrrT : ∀ p ∈ rrT, IsPrefixOrigin L p.1.origin ∧ IsPrefixTrusted L p.2)
    (hslice : prefixSlice L w1.facts = prefixSlice L w2.facts)
    (hsize : w1.facts.size ≤ w2.facts.size)
    (pending : Array TaggedFact) (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2)
    (out : Array TaggedFact) (s2' : UInt64)
    (h2 : (rrT.foldlM (init := pending) fun acc (sr, trusted) =>
        World.runSingleRule w2 sr trusted st limits ffi acc).run.run s2 = (.ok out, s2')) :
    ∃ s1', (rrT.foldlM (init := pending) fun acc (sr, trusted) =>
        World.runSingleRule w1 sr trusted st limits ffi acc).run.run s1 = (.ok out, s1') ∧
      StepRel limits.maxSteps s1' s2' :=
  list_foldlM_esM_shift
    (fun acc (sr, trusted) => World.runSingleRule w1 sr trusted st limits ffi acc)
    (fun acc (sr, trusted) => World.runSingleRule w2 sr trusted st limits ffi acc)
    limits.maxSteps rrT
    (fun ⟨sr, tr⟩ hp a t1 t2 a' t2' hrt h => by
      rcases hrrT (sr, tr) hp with ⟨hsrorig, htr⟩
      exact runSingleRule_prefix_shift L w1 w2 sr tr st limits ffi a hsrorig htr hslice hsize t1 t2 hrt a' t2' h)
    pending out s1 s2 s2' hrel h2

private theorem foldlM_runSingleRule_prefix_step_irrel (L : Nat) (w : World)
    (rrT : List (ScopedRule × TrustedOrigins))
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hrrT : ∀ p ∈ rrT, IsPrefixOrigin L p.1.origin ∧ IsPrefixTrusted L p.2)
    (s1 s2 s1' s2' : UInt64) (out1 out2 : Array TaggedFact)
    (hc1 : StepCapOk limits.maxSteps s1) (hc2 : StepCapOk limits.maxSteps s2)
    (h1 : (rrT.foldlM (init := #[]) fun acc (sr, t) =>
      World.runSingleRule w sr t st limits ffi acc).run.run s1 = (.ok out1, s1'))
    (h2 : (rrT.foldlM (init := #[]) fun acc (sr, t) =>
      World.runSingleRule w sr t st limits ffi acc).run.run s2 = (.ok out2, s2')) :
    out1 = out2 := by
  rcases StepCapOk.total hc1 hc2 with hrel | hrel
  · obtain ⟨_, h1', _⟩ :=
      foldlM_runSingleRule_prefix_shift L w w rrT st limits ffi hrrT rfl (Nat.le_refl _) #[] s1 s2 hrel out2 s2' h2
    rw [h1] at h1'; exact (Except.ok.inj (Prod.mk.inj h1').1)
  · obtain ⟨_, h2', _⟩ :=
      foldlM_runSingleRule_prefix_shift L w w rrT st limits ffi hrrT rfl (Nat.le_refl _) #[] s2 s1 hrel out1 s1' h1
    rw [h2] at h2'; exact (Except.ok.inj (Prod.mk.inj h2').1).symm

private theorem foldlM_runSingleRule_prefix_attenuation_props (L : Nat) (w : World)
    (rrB : List (ScopedRule × TrustedOrigins))
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hrrB : ∀ p ∈ rrB, ∃ k ≥ L + 1, p.1.origin = .block k)
    (pending : Array TaggedFact) (s : UInt64) (hcap : StepCapOk limits.maxSteps s)
    (out : Array TaggedFact) (s' : UInt64)
    (h : (rrB.foldlM (init := pending) fun acc (sr, trusted) =>
        World.runSingleRule w sr trusted st limits ffi acc).run.run s = (.ok out, s')) :
    prefixSlice L out = prefixSlice L pending ∧
    pending.size ≤ out.size ∧
    StepRel limits.maxSteps s s' :=
  list_foldlM_esM_unary (fun acc (sr, trusted) => World.runSingleRule w sr trusted st limits ffi acc)
    (fun a b t1 t2 =>
      prefixSlice L b = prefixSlice L a ∧
      a.size ≤ b.size ∧ StepRel limits.maxSteps t1 t2)
    (StepCapOk limits.maxSteps)
    (fun _ _ hc => ⟨rfl, Nat.le_refl _, hc⟩)
    (fun _ _ _ _ _ _ hab hbc => ⟨hbc.1.trans hab.1, Nat.le_trans hab.2.1 hbc.2.1, StepRel.trans hab.2.2 hbc.2.2⟩)
    (fun _ _ _ _ h => StepRel.capRight h.2.2)
    rrB
    (fun ⟨sr, tr⟩ hp a t a' t' ht h1 => by
      obtain ⟨k, hk, hsrk⟩ := hrrB (sr, tr) hp
      obtain ⟨extra, rfl, hextra⟩ := runSingleRule_append_provenance w sr tr st limits ffi a t a' t' h1
      have hslice : prefixSlice L (a ++ extra) = prefixSlice L a := by
        unfold prefixSlice
        rw [Array.toList_append, List.filter_append]
        have hnil : extra.toList.filter (fun tf => tf.origins.all (isPrefixOriginBool L)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro tf htf
          have hnot := prefix_not_all_of_block_gt L tf.origins k hk (hsrk ▸ (hextra tf htf).1)
          simp [hnot]
        rw [hnil, List.append_nil]
      exact ⟨hslice, by simp, runSingleRule_monotone w sr tr st limits ffi a t ht (a ++ extra) t' h1⟩)
    pending out s s' hcap h

theorem iterate_provenance (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (rr : Array (ScopedRule × TrustedOrigins)) (fuel : Nat) (cur w' : World)
    (hrun : World.runRules.iterate st limits ffi rr fuel cur = .ok w') :
    (∃ extra, w'.facts = cur.facts ++ extra) ∧
    (∀ tf ∈ w'.facts.toList,
      tf ∈ cur.facts.toList ∨
      ∃ p ∈ rr.toList, p.1.origin ∈ tf.origins.toList ∧
        ∀ o ∈ tf.origins.toList, o = p.1.origin ∨ o ∈ p.2.origins.toList) := by
  induction fuel generalizing cur with
  | zero => simp [World.runRules.iterate] at hrun
  | succ fuel' ih =>
      rw [World.runRules.iterate.eq_2] at hrun
      cases hstep : (rr.foldlM (init := #[]) fun pending (sr, trusted) =>
          World.runSingleRule cur sr trusted st limits ffi pending).run.run cur.steps with
      | mk rstep steps' =>
          rw [hstep] at hrun
          cases rstep with
          | error _ => cases hrun
          | ok newFacts =>
              have hstepList : (rr.toList.foldlM (init := #[]) fun pending (sr, trusted) =>
                  World.runSingleRule cur sr trusted st limits ffi pending).run.run cur.steps =
                  (.ok newFacts, steps') := by simpa [Array.foldlM_toList] using hstep
              have hnew := foldlM_runSingleRule_provenance cur rr.toList st limits ffi #[] cur.steps
                newFacts steps' hstepList
              have hnew' : ∀ tf ∈ newFacts.toList,
                  ∃ p ∈ rr.toList, p.1.origin ∈ tf.origins.toList ∧
                    ∀ o ∈ tf.origins.toList, o = p.1.origin ∨ o ∈ p.2.origins.toList :=
                fun tf htf => (hnew tf htf).elim (fun h => by simp at h) id
              dsimp only at hrun
              split at hrun
              · simp only [Except.ok.injEq] at hrun; subst hrun
                refine ⟨⟨newFacts, rfl⟩, fun tf htf => ?_⟩
                rw [Array.toList_append, List.mem_append] at htf
                exact htf.imp id (hnew' tf)
              · obtain ⟨⟨extra, hextra⟩, hprov⟩ :=
                  ih { facts := cur.facts ++ newFacts, iterations := cur.iterations + 1, steps := steps' } hrun
                refine ⟨⟨newFacts ++ extra, by rw [hextra, Array.append_assoc]⟩, fun tf htf => ?_⟩
                rcases hprov tf htf with h1 | h2
                · rw [Array.toList_append, List.mem_append] at h1
                  exact h1.imp id (hnew' tf)
                · exact .inr h2

/-- **Theorem 2 (Origin Provenance Soundness)**: Every fact in `w'` after `World.runRules`
    either was already a base fact in `w` (with unchanged origins) or was derived by some rule
    `sr ∈ rules` such that `sr.origin ∈ tf.origins` and every other origin in `tf.origins`
    belongs to `sr`'s resolved `TrustedOrigins`. -/
theorem world_runRules_origin_provenance
    (w : World) (rules : Array ScopedRule) (st : SymbolTable)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable) (w' : World)
    (hrun : w.runRules rules st extKeys limits ffi = .ok w') :
    (∃ extra, w'.facts = w.facts ++ extra) ∧
    (∀ tf ∈ w'.facts.toList,
      tf ∈ w.facts.toList ∨
      ∃ sr ∈ rules.toList,
        sr.origin ∈ tf.origins.toList ∧
        ∀ o ∈ tf.origins.toList,
          o = sr.origin ∨
          o ∈ (resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys).origins.toList) := by
  unfold World.runRules at hrun
  by_cases hmax : w.facts.size > limits.maxFacts.toNat
  · simp [hmax, Except.bind, bind] at hrun
  · simp only [hmax, ↓reduceIte] at hrun
    by_cases hempty : rules.isEmpty
    · simp only [hempty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hrun
      subst hrun; exact ⟨⟨#[], by simp⟩, fun _ h => .inl h⟩
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨happend, hprov⟩ := iterate_provenance st limits ffi
        (rules.map fun sr => (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys))
        (if w.iterations ≥ limits.maxIterations then 0 else (limits.maxIterations - w.iterations).toNat)
        w w' hrun
      refine ⟨happend, fun tf htf => (hprov tf htf).imp id fun ⟨p, hp, horig, hall⟩ => ?_⟩
      rw [Array.toList_map, List.mem_map] at hp
      rcases hp with ⟨sr, hsr, rfl⟩
      exact ⟨sr, hsr, horig, hall⟩

/-! ### Section 2: Fact Non-Escalation -/

/-- **Fact Non-Escalation for `(L + 1)`-Block Prefix**:
    No rule in any attenuation block `k ≥ L + 1` (regardless of its `trusting` annotations)
    can ever derive a fact whose origins all lie in `{.authorizer, .block 0, ..., .block L}`. -/
theorem fact_non_escalation_prefix (L : Nat)
    (w : World) (rules : Array ScopedRule) (st : SymbolTable)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable) (w' : World)
    (hatten : ∀ sr ∈ rules.toList, ∃ k ≥ L + 1, sr.origin = .block k)
    (hrun : w.runRules rules st extKeys limits ffi = .ok w')
    (tf : TaggedFact) (hmem : tf ∈ w'.facts.toList) (hnew : tf ∉ w.facts.toList) :
    tf.origins.all (isPrefixOriginBool L) = false := by
  rcases (world_runRules_origin_provenance w rules st extKeys limits ffi w' hrun).2 tf hmem with
    hbase | ⟨sr, hsr, horig, _⟩
  · exact absurd hbase hnew
  · obtain ⟨k, hk, heq⟩ := hatten sr hsr
    exact prefix_not_all_of_block_gt L tf.origins k hk (heq ▸ horig)

/-- Corollary of `fact_non_escalation_prefix`: no rule in block `k ≥ L + 1` can derive a fact
    trusted by any `IsPrefixTrusted L` origin set. -/
theorem fact_non_escalation_prefix_trusts (L : Nat) (t : TrustedOrigins)
    (ht : IsPrefixTrusted L t)
    (w : World) (rules : Array ScopedRule) (st : SymbolTable)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable) (w' : World)
    (hatten : ∀ sr ∈ rules.toList, ∃ k ≥ L + 1, sr.origin = .block k)
    (hrun : w.runRules rules st extKeys limits ffi = .ok w')
    (tf : TaggedFact) (hmem : tf ∈ w'.facts.toList) (hnew : tf ∉ w.facts.toList) :
    t.trusts tf.origins = false := by
  cases h : t.trusts tf.origins with
  | false => rfl
  | true =>
      have hall := trusts_imp_all_isPrefixOriginBool ht h
      rw [fact_non_escalation_prefix L w rules st extKeys limits ffi w' hatten hrun tf hmem hnew] at hall
      cases hall

/-- **Theorem 3 (Fact Non-Escalation for Attenuation Rules)**:
    No rule in any attenuation block `k ≥ 1` (regardless of its `trusting` annotations)
    can ever derive a fact trusted by `authorityTrustedOrigins = {.authorizer, .block 0}`. -/
theorem fact_non_escalation
    (w : World) (rules : Array ScopedRule) (st : SymbolTable)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable) (w' : World)
    (hatten : ∀ sr ∈ rules.toList, ∃ k ≥ 1, sr.origin = .block k)
    (hrun : w.runRules rules st extKeys limits ffi = .ok w')
    (tf : TaggedFact) (hmem : tf ∈ w'.facts.toList) (hnew : tf ∉ w.facts.toList) :
    authorityTrustedOrigins.trusts tf.origins = false :=
  fact_non_escalation_prefix_trusts 0 authorityTrustedOrigins isPrefixTrusted_authority
    w rules st extKeys limits ffi w' hatten hrun tf hmem hnew

/-- Adding a base fact from an attenuation block `k ≥ L + 1` leaves `prefixSlice L` invariant. -/
theorem prefixSlice_addFact_attenuation (L : Nat) (w : World) (k : Nat) (hk : k ≥ L + 1) (f : Fact) :
    prefixSlice L (w.addFact (.block k) f).facts = prefixSlice L w.facts := by
  unfold World.addFact World.addTaggedFact; dsimp only
  split
  · rfl
  · unfold prefixSlice
    rw [Array.toList_push, List.filter_append]
    have hnot : (World.canonicalizeTaggedFact { origins := #[.block k], fact := f }).origins.all
        (isPrefixOriginBool L) = false :=
      prefix_not_all_of_block_gt L _ k hk
        ((mem_canonicalizeOrigins_iff (.block k) #[.block k]).mpr (by simp))
    simp [hnot]

/-- Adding a base fact from an attenuation block `k ≥ 1` leaves the authority-trusted slice invariant. -/
theorem trustedSlice_addFact_attenuation (w : World) (k : Nat) (hk : k ≥ 1) (f : Fact) :
    trustedSlice authorityTrustedOrigins (w.addFact (.block k) f).facts =
    trustedSlice authorityTrustedOrigins w.facts := by
  simpa [prefixSlice_zero_eq_authority] using prefixSlice_addFact_attenuation 0 w k hk f

/-- Adding any array of base facts preserves `World.steps`. -/
theorem addFacts_preserves_steps (w : World) (orig : Origin) (fs : Array Fact) :
    (w.addFacts orig fs).steps = w.steps := by
  unfold World.addFacts; rw [← Array.foldl_toList]
  suffices h : ∀ (l : List Fact) (a : World),
      (l.foldl (fun x f => x.addFact orig f) a).steps = a.steps from h fs.toList w
  intro l; induction l with
  | nil => intro _; rfl
  | cons f rest ih =>
      intro a; simp only [List.foldl_cons]
      have hf : (a.addFact orig f).steps = a.steps := by
        unfold World.addFact World.addTaggedFact; dsimp only; split <;> rfl
      exact (ih _).trans hf

/-- Adding any array of base facts from an attenuation block `k ≥ L + 1` preserves `prefixSlice L`,
    does not shrink `facts.size`, and preserves `steps` and `iterations`. -/
theorem prefixSlice_addFacts_attenuation (L : Nat) (w : World) (k : Nat) (hk : k ≥ L + 1) (fs : Array Fact) :
    prefixSlice L (w.addFacts (.block k) fs).facts = prefixSlice L w.facts ∧
    w.facts.size ≤ (w.addFacts (.block k) fs).facts.size ∧
    (w.addFacts (.block k) fs).steps = w.steps ∧
    (w.addFacts (.block k) fs).iterations = w.iterations := by
  unfold World.addFacts; rw [← Array.foldl_toList]
  suffices h : ∀ (l : List Fact) (acc : World),
      prefixSlice L (l.foldl (fun a f => a.addFact (.block k) f) acc).facts = prefixSlice L acc.facts ∧
      acc.facts.size ≤ (l.foldl (fun a f => a.addFact (.block k) f) acc).facts.size ∧
      (l.foldl (fun a f => a.addFact (.block k) f) acc).steps = acc.steps ∧
      (l.foldl (fun a f => a.addFact (.block k) f) acc).iterations = acc.iterations from
    h fs.toList w
  intro l
  induction l with
  | nil => intro acc; exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | cons f rest ih =>
      intro acc; simp only [List.foldl_cons]
      have h1 := prefixSlice_addFact_attenuation L acc k hk f
      have hstep : acc.facts.size ≤ (acc.addFact (.block k) f).facts.size ∧
          (acc.addFact (.block k) f).steps = acc.steps ∧
          (acc.addFact (.block k) f).iterations = acc.iterations := by
        unfold World.addFact World.addTaggedFact; dsimp only; split <;> simp
      obtain ⟨hslice, hsz, hsteps, hiters⟩ := ih (acc.addFact (.block k) f)
      exact ⟨hslice.trans h1, Nat.le_trans hstep.1 hsz, hsteps.trans hstep.2.1, hiters.trans hstep.2.2⟩

/-- Adding any array of base facts from an attenuation block `k ≥ 1` preserves the authority-trusted slice,
    does not shrink `facts.size`, and preserves `steps` and `iterations`. -/
theorem trustedSlice_addFacts_attenuation (w : World) (k : Nat) (hk : k ≥ 1) (fs : Array Fact) :
    trustedSlice authorityTrustedOrigins (w.addFacts (.block k) fs).facts =
    trustedSlice authorityTrustedOrigins w.facts ∧
    w.facts.size ≤ (w.addFacts (.block k) fs).facts.size ∧
    (w.addFacts (.block k) fs).steps = w.steps ∧
    (w.addFacts (.block k) fs).iterations = w.iterations := by
  simpa [prefixSlice_zero_eq_authority] using prefixSlice_addFacts_attenuation 0 w k hk fs

/-! ### Section 3: Scope Isolation for `World.runRules` & Attenuation Monotonicity -/

/-- Once `rrT` produces no new facts on `cur`, any remaining iterations of `rrT ++ rrB`
    preserve `prefixSlice L` and never decrease `steps`. -/
private theorem iterate_tail_preserves_prefix_slice (L : Nat)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (rrT rrB : Array (ScopedRule × TrustedOrigins))
    (hrrT : ∀ p ∈ rrT.toList, IsPrefixOrigin L p.1.origin ∧ IsPrefixTrusted L p.2)
    (hrrB : ∀ p ∈ rrB.toList, ∃ k ≥ L + 1, p.1.origin = .block k)
    (fuel : Nat) (cur w' : World)
    (hfixed : ∀ s1 s2, StepRel limits.maxSteps s1 s2 →
      ∀ mid s2', (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
        World.runSingleRule cur sr t st limits ffi acc).run.run s2 = (.ok mid, s2') → mid = #[])
    (hcap : StepCapOk limits.maxSteps cur.steps)
    (hrun : World.runRules.iterate st limits ffi (rrT ++ rrB) fuel cur = .ok w') :
    prefixSlice L w'.facts = prefixSlice L cur.facts ∧
    StepRel limits.maxSteps cur.steps w'.steps := by
  induction fuel generalizing cur with
  | zero => simp [World.runRules.iterate] at hrun
  | succ fuel' ih =>
      rw [World.runRules.iterate.eq_2, array_foldlM_append_run] at hrun
      cases hT : (rrT.toList.foldlM (init := #[]) fun pending (sr, t) =>
          World.runSingleRule cur sr t st limits ffi pending).run.run cur.steps with
      | mk rT sA =>
          rw [hT] at hrun
          cases rT with
          | error _ => cases hrun
          | ok mid =>
              have hmidEmpty : mid = #[] := hfixed cur.steps cur.steps hcap mid sA hT
              subst hmidEmpty
              dsimp only at hrun
              have hmonoT := foldlM_runSingleRule_monotone cur rrT.toList st limits ffi #[] cur.steps hcap #[] sA hT
              cases hB : (rrB.toList.foldlM (init := #[]) fun pending (sr, t) =>
                  World.runSingleRule cur sr t st limits ffi pending).run.run sA with
              | mk rB sB =>
                  rw [hB] at hrun
                  cases rB with
                  | error _ => cases hrun
                  | ok newFacts =>
                      obtain ⟨hslB, _, hmonoB⟩ := foldlM_runSingleRule_prefix_attenuation_props L cur rrB.toList st limits ffi
                        hrrB #[] sA (StepRel.capRight hmonoT) newFacts sB hB
                      have hstepAll := StepRel.trans hmonoT hmonoB
                      have hslNext : prefixSlice L (cur.facts ++ newFacts) = prefixSlice L cur.facts := by
                        unfold prefixSlice at hslB ⊢
                        rw [Array.toList_append, List.filter_append, hslB]; simp
                      dsimp only at hrun
                      split at hrun
                      · simp only [Except.ok.injEq] at hrun; subst hrun; exact ⟨hslNext, hstepAll⟩
                      · let next : World := { facts := cur.facts ++ newFacts, iterations := cur.iterations + 1, steps := sB }
                        have hfixedNext : ∀ s1 s2, StepRel limits.maxSteps s1 s2 →
                            ∀ mid' s2', (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
                              World.runSingleRule next sr t st limits ffi acc).run.run s2 = (.ok mid', s2') → mid' = #[] := by
                          intro s1 s2 hrel12 mid' s2' hnextT
                          obtain ⟨s1', hcurT, _⟩ := foldlM_runSingleRule_prefix_shift L cur next rrT.toList st limits ffi
                            hrrT hslNext.symm (by simp [next]) #[] s1 s2 hrel12 mid' s2' hnextT
                          exact hfixed s1 s1 (StepRel.capLeft hrel12) mid' s1' hcurT
                        obtain ⟨hslFin, hstepFin⟩ := ih next hfixedNext (StepRel.capRight hstepAll) hrun
                        exact ⟨hslFin.trans hslNext, StepRel.trans hstepAll hstepFin⟩

/-- **Scope Isolation for `World.runRules` over an `(L + 1)`-Block Prefix**:
    Given a prefix world `wT` with prefix-scoped rules `rulesT`, and an extended world `wTB`
    with the same `prefixSlice L` (`wT.facts.size ≤ wTB.facts.size`, `StepRel wT.steps wTB.steps`,
    `wT.iterations = wTB.iterations`) plus any suffix-block rules `rulesB` (`origin = .block k`, `k ≥ L + 1`),
    whenever `wTB.runRules (rulesT ++ rulesB)` succeeds with `wTB'`, `wT.runRules rulesT` ALSO
    succeeds with some `wT'` having the EXACT SAME `prefixSlice L` and `StepRel wT'.steps wTB'.steps`. -/
theorem runRules_prefix_scope_isolation (L : Nat)
    (wT wTB : World) (rulesT rulesB : Array ScopedRule)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hrulesT : ∀ sr ∈ rulesT.toList,
      IsPrefixOrigin L sr.origin ∧
      IsPrefixScoped L sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys)
    (hrulesB : ∀ sr ∈ rulesB.toList, ∃ k ≥ L + 1, sr.origin = .block k)
    (hslice : prefixSlice L wT.facts = prefixSlice L wTB.facts)
    (hsize : wT.facts.size ≤ wTB.facts.size)
    (hiter : wT.iterations = wTB.iterations)
    (hrel : StepRel limits.maxSteps wT.steps wTB.steps)
    (wTB' : World)
    (hrunTB : wTB.runRules (rulesT ++ rulesB) st extKeys limits ffi = .ok wTB') :
    ∃ wT', wT.runRules rulesT st extKeys limits ffi = .ok wT' ∧
      prefixSlice L wT'.facts = prefixSlice L wTB'.facts ∧
      StepRel limits.maxSteps wT'.steps wTB'.steps := by
  unfold World.runRules at hrunTB ⊢
  by_cases hmaxTB : wTB.facts.size > limits.maxFacts.toNat
  · simp [hmaxTB, Except.bind, bind] at hrunTB
  · have hmaxT : ¬ (wT.facts.size > limits.maxFacts.toNat) := by omega
    simp only [hmaxTB, ↓reduceIte] at hrunTB
    simp only [hmaxT, ↓reduceIte]
    let mapFn := fun sr : ScopedRule =>
      (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys)
    let rrT := rulesT.map mapFn
    let rrB := rulesB.map mapFn
    have hrrT : ∀ p ∈ rrT.toList, IsPrefixOrigin L p.1.origin ∧ IsPrefixTrusted L p.2 := by
      intro p hp; rw [Array.toList_map, List.mem_map] at hp; rcases hp with ⟨sr, hsr, rfl⟩; exact hrulesT sr hsr
    have hrrB : ∀ p ∈ rrB.toList, ∃ k ≥ L + 1, p.1.origin = .block k := by
      intro p hp; rw [Array.toList_map, List.mem_map] at hp; rcases hp with ⟨sr, hsr, rfl⟩; exact hrulesB sr hsr
    by_cases hemptyT : rulesT.isEmpty
    · simp only [hemptyT, ↓reduceIte, pure, Except.pure]
      have hrrTEmpty : rrT = #[] := by
        have : rulesT = #[] := by cases rulesT with | mk l => cases l with | nil => rfl | cons _ _ => simp at hemptyT
        simp [rrT, this]
      by_cases hemptyTB : (rulesT ++ rulesB).isEmpty
      · simp only [hemptyTB, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hrunTB
        subst hrunTB; exact ⟨wT, rfl, hslice, hrel⟩
      · simp only [hemptyTB, Bool.false_eq_true, ↓reduceIte] at hrunTB
        rw [show (rulesT ++ rulesB).map mapFn = rrT ++ rrB from Array.map_append] at hrunTB
        have hfixedEmpty : ∀ s1 s2, StepRel limits.maxSteps s1 s2 →
            ∀ mid s2', (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
              World.runSingleRule wTB sr t st limits ffi acc).run.run s2 = (.ok mid, s2') → mid = #[] := by
          intro _ s2 _ mid s2' hm; simp only [hrrTEmpty, Array.toList_empty, List.foldlM_nil] at hm
          exact (Except.ok.inj (Prod.mk.inj hm).1).symm
        obtain ⟨hsl', hst'⟩ := iterate_tail_preserves_prefix_slice L st limits ffi rrT rrB hrrT hrrB
          (if wTB.iterations ≥ limits.maxIterations then 0 else (limits.maxIterations - wTB.iterations).toNat)
          wTB wTB' hfixedEmpty (StepRel.capRight hrel) hrunTB
        exact ⟨wT, rfl, hslice.trans hsl'.symm, StepRel.trans hrel hst'⟩
    · have hemptyTB : (rulesT ++ rulesB).isEmpty = false := by
        cases rulesT with | mk l => cases l with | nil => simp at hemptyT | cons _ _ => simp
      simp only [hemptyT, Bool.false_eq_true, ↓reduceIte]
      simp only [hemptyTB, Bool.false_eq_true, ↓reduceIte] at hrunTB
      rw [show (rulesT ++ rulesB).map mapFn = rrT ++ rrB from Array.map_append] at hrunTB
      rw [hiter]
      suffices hiterMain : ∀ (fuel : Nat) (cT cTB : World),
          prefixSlice L cT.facts = prefixSlice L cTB.facts →
          cT.facts.size ≤ cTB.facts.size →
          StepRel limits.maxSteps cT.steps cTB.steps →
          World.runRules.iterate st limits ffi (rrT ++ rrB) fuel cTB = .ok wTB' →
          ∃ wT', World.runRules.iterate st limits ffi rrT fuel cT = .ok wT' ∧
            prefixSlice L wT'.facts = prefixSlice L wTB'.facts ∧
            StepRel limits.maxSteps wT'.steps wTB'.steps from
        hiterMain _ wT wTB hslice hsize hrel hrunTB
      intro fuel
      induction fuel with
      | zero => intro _ _ _ _ _ htb; simp [World.runRules.iterate] at htb
      | succ fuel' ih =>
          intro cT cTB hsl hsz hrl htb
          rw [World.runRules.iterate.eq_2, array_foldlM_append_run] at htb
          rw [World.runRules.iterate.eq_2]
          cases hTB_T : (rrT.toList.foldlM (init := #[]) fun pending (sr, t) =>
              World.runSingleRule cTB sr t st limits ffi pending).run.run cTB.steps with
          | mk rT sTB_A =>
              rw [hTB_T] at htb
              cases rT with
              | error _ => cases htb
              | ok newFactsT =>
                  obtain ⟨sT_A, hT_T, hrelA⟩ := foldlM_runSingleRule_prefix_shift L cT cTB rrT.toList st limits ffi
                    hrrT hsl hsz #[] cT.steps cTB.steps hrl newFactsT sTB_A hTB_T
                  have hT_T_arr : (rrT.foldlM (init := #[]) fun pending (sr, t) =>
                      World.runSingleRule cT sr t st limits ffi pending).run.run cT.steps = (.ok newFactsT, sT_A) := by
                    simpa [Array.foldlM_toList] using hT_T
                  rw [hT_T_arr]
                  dsimp only at htb
                  cases hTB_B : (rrB.toList.foldlM (init := newFactsT) fun pending (sr, t) =>
                      World.runSingleRule cTB sr t st limits ffi pending).run.run sTB_A with
                  | mk rB sTB_B =>
                      rw [hTB_B] at htb
                      cases rB with
                      | error _ => cases htb
                      | ok newFactsTB =>
                          obtain ⟨hslB, hszB, hmonoB⟩ := foldlM_runSingleRule_prefix_attenuation_props L cTB rrB.toList st limits ffi
                            hrrB newFactsT sTB_A (StepRel.capRight hrelA) newFactsTB sTB_B hTB_B
                          have hrelB := StepRel.trans hrelA hmonoB
                          have hslNext : prefixSlice L (cT.facts ++ newFactsT) = prefixSlice L (cTB.facts ++ newFactsTB) := by
                            unfold prefixSlice at hsl hslB ⊢
                            rw [Array.toList_append, Array.toList_append, List.filter_append, List.filter_append, hsl, hslB]
                          have hszNext : (cT.facts ++ newFactsT).size ≤ (cTB.facts ++ newFactsTB).size := by
                            simp only [Array.size_append]; omega
                          dsimp only at htb ⊢
                          by_cases hEmptyT : newFactsT.isEmpty
                          · simp only [hEmptyT, ↓reduceIte]
                            have hnfTEmpty : newFactsT = #[] := by
                              cases newFactsT with | mk l => cases l with | nil => rfl | cons _ _ => simp at hEmptyT
                            split at htb
                            · simp only [Except.ok.injEq] at htb; subst htb
                              exact ⟨{ facts := cT.facts ++ newFactsT, iterations := cT.iterations + 1, steps := sT_A },
                                rfl, hslNext, hrelB⟩
                            · let nextT : World := { facts := cT.facts ++ newFactsT, iterations := cT.iterations + 1, steps := sT_A }
                              let nextTB : World := { facts := cTB.facts ++ newFactsTB, iterations := cTB.iterations + 1, steps := sTB_B }
                              have hfixedNext : ∀ s1 s2, StepRel limits.maxSteps s1 s2 →
                                  ∀ mid' s2', (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
                                    World.runSingleRule nextTB sr t st limits ffi acc).run.run s2 = (.ok mid', s2') → mid' = #[] := by
                                intro s1 s2 hrel12 mid' s2' hnextT
                                obtain ⟨s1', hcT1, _⟩ := foldlM_runSingleRule_prefix_shift L cT nextTB rrT.toList st limits ffi
                                  hrrT (by simpa [nextTB, hnfTEmpty] using hslNext)
                                  (by simpa [nextTB, hnfTEmpty] using hszNext) #[] s1 s2 hrel12 mid' s2' hnextT
                                exact (foldlM_runSingleRule_prefix_step_irrel L cT rrT.toList st limits ffi hrrT
                                  s1 cT.steps s1' sT_A mid' newFactsT (StepRel.capLeft hrel12) (StepRel.capLeft hrl)
                                  hcT1 hT_T).trans hnfTEmpty
                              obtain ⟨hslFin, hstFin⟩ := iterate_tail_preserves_prefix_slice L st limits ffi rrT rrB
                                hrrT hrrB fuel' nextTB wTB' hfixedNext (StepRel.capRight hrelB) htb
                              exact ⟨nextT, rfl, hslNext.trans hslFin.symm, StepRel.trans hrelB hstFin⟩
                          · simp only [hEmptyT, Bool.false_eq_true, ↓reduceIte]
                            have hNonEmptyTB : newFactsTB.isEmpty = false := by
                              cases hne : newFactsTB.isEmpty with
                              | false => rfl
                              | true =>
                                  have h0 : newFactsTB.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hne
                                  exact absurd (Array.isEmpty_iff_size_eq_zero.mpr (by omega)) hEmptyT
                            simp only [hNonEmptyTB, Bool.false_eq_true, ↓reduceIte] at htb
                            exact ih
                              { facts := cT.facts ++ newFactsT, iterations := cT.iterations + 1, steps := sT_A }
                              { facts := cTB.facts ++ newFactsTB, iterations := cTB.iterations + 1, steps := sTB_B }
                              hslNext hszNext hrelB htb

/-- **Theorem 4d (Scope Isolation for `World.runRules`)**:
    Given a token world `wT` with authority-scoped rules `rulesT`, and an attenuated world `wTB`
    with the same authority-trusted facts (`wT.facts.size ≤ wTB.facts.size`, `StepRel wT.steps wTB.steps`,
    `wT.iterations = wTB.iterations`) plus any attenuation-block rules `rulesB` (`origin = .block k`, `k ≥ 1`),
    whenever `wTB.runRules (rulesT ++ rulesB)` succeeds with `wTB'`, `wT.runRules rulesT` ALSO
    succeeds with some `wT'` having the EXACT SAME authority-trusted fact slice and `StepRel wT'.steps wTB'.steps`. -/
theorem runRules_authority_scope_isolation
    (wT wTB : World) (rulesT rulesB : Array ScopedRule)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hrulesT : ∀ sr ∈ rulesT.toList,
      (sr.origin = .authorizer ∨ sr.origin = .block 0) ∧
      IsAuthorityScoped sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys)
    (hrulesB : ∀ sr ∈ rulesB.toList, ∃ k ≥ 1, sr.origin = .block k)
    (hslice : trustedSlice authorityTrustedOrigins wT.facts = trustedSlice authorityTrustedOrigins wTB.facts)
    (hsize : wT.facts.size ≤ wTB.facts.size)
    (hiter : wT.iterations = wTB.iterations)
    (hrel : StepRel limits.maxSteps wT.steps wTB.steps)
    (wTB' : World)
    (hrunTB : wTB.runRules (rulesT ++ rulesB) st extKeys limits ffi = .ok wTB') :
    ∃ wT', wT.runRules rulesT st extKeys limits ffi = .ok wT' ∧
      trustedSlice authorityTrustedOrigins wT'.facts = trustedSlice authorityTrustedOrigins wTB'.facts ∧
      StepRel limits.maxSteps wT'.steps wTB'.steps := by
  have hrulesT' : ∀ sr ∈ rulesT.toList,
      IsPrefixOrigin 0 sr.origin ∧
      IsPrefixScoped 0 sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys := by
    intro sr hsr
    obtain ⟨horig, hauth⟩ := hrulesT sr hsr
    exact ⟨(isPrefixOrigin_zero_iff sr.origin).mpr horig, by
      unfold IsPrefixScoped; rw [hauth]; exact isPrefixTrusted_authority⟩
  obtain ⟨wT', hrunT, hslice', hrel'⟩ := runRules_prefix_scope_isolation 0 wT wTB rulesT rulesB
    st extKeys limits ffi hrulesT' hrulesB
    (by simpa [prefixSlice_zero_eq_authority] using hslice)
    hsize hiter hrel wTB' hrunTB
  exact ⟨wT', hrunT, by simpa [prefixSlice_zero_eq_authority] using hslice', hrel'⟩

/-- `evalChecks` over `checksT ++ checksB` returning `#[]` implies `checksT` returns `#[]` on
    any scope-isolated world with `StepRel`, and preserves `StepRel` up to the final step count. -/
theorem evalChecks_attenuation_monotonicity
    (wT wTB : World) (checksT checksB : Array ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hslice : ∀ sc ∈ checksT.toList, ∀ q ∈ sc.check.queries.toList,
      let t := resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys
      trustedSlice t wT.facts = trustedSlice t wTB.facts)
    (hrel : StepRel limits.maxSteps wT.steps wTB.steps)
    (wTBc : World)
    (hTB : wTB.evalChecks (checksT ++ checksB) st extKeys limits ffi = .ok (wTBc, #[])) :
    ∃ wTc, wT.evalChecks checksT st extKeys limits ffi = .ok (wTc, #[]) ∧
      wTc.facts = wT.facts ∧ wTBc.facts = wTB.facts ∧
      StepRel limits.maxSteps wTc.steps wTBc.steps := by
  let stepFn : (World × Array (Origin × Nat)) → ScopedCheck → Except RunError (World × Array (Origin × Nat)) :=
    fun (cw, fl) sc => do
      let (nw, passed) ← cw.evalCheck sc st extKeys limits ffi
      .ok (nw, if passed then fl else fl.push (sc.origin, sc.checkIndex))
  unfold World.evalChecks at hTB ⊢
  rw [← Array.foldlM_toList, Array.toList_append, List.foldlM_append] at hTB
  rw [← Array.foldlM_toList]
  change (checksT.toList.foldlM stepFn (wTB, #[]) >>= fun acc => checksB.toList.foldlM stepFn acc) = .ok (wTBc, #[]) at hTB
  change ∃ wTc, checksT.toList.foldlM stepFn (wT, #[]) = .ok (wTc, #[]) ∧ _
  cases hT2 : checksT.toList.foldlM stepFn (wTB, #[]) with
  | error _ => rw [hT2] at hTB; cases hTB
  | ok mid =>
      rcases mid with ⟨wTB_mid, flMid⟩
      rw [hT2] at hTB
      simp only [bind, Except.bind] at hTB
      obtain ⟨⟨wTc, flTc⟩, hT1, hflEq, hfwTc, hfwTBmid, hrelMid⟩ := list_foldlM_except_shift stepFn
        (fun p1 p2 => p1.2 = p2.2 ∧ p1.1.facts = wT.facts ∧ p2.1.facts = wTB.facts ∧
          StepRel limits.maxSteps p1.1.steps p2.1.steps)
        checksT.toList
        (fun sc hsc ⟨c1, fl1⟩ ⟨c2, fl2⟩ ⟨nw2, fl2'⟩ ⟨hfl, hfc1, hfc2, hr⟩ h2 => by
          dsimp only [stepFn, bind, Except.bind] at h2 ⊢
          cases hc2 : c2.evalCheck sc st extKeys limits ffi with
          | error _ => rw [hc2] at h2; cases h2
          | ok res =>
              rcases res with ⟨nw2', passed⟩; rw [hc2] at h2
              simp only [Except.ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
              have hsl : ∀ q ∈ sc.check.queries.toList,
                  let t := resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys
                  trustedSlice t c1.facts = trustedSlice t c2.facts := by
                intro q hq; rw [hfc1, hfc2]; exact hslice sc hsc q hq
              obtain ⟨nw1, hc1, hfnw1, hrnw⟩ := evalCheck_scope_isolation c1 c2 sc st extKeys limits ffi hsl hr nw2' passed hc2
              have hfnw2 := (evalCheck_monotone c2 sc st extKeys limits ffi (StepRel.capRight hr) nw2' passed hc2).1
              rw [hc1]
              exact ⟨(nw1, if passed then fl1 else fl1.push (sc.origin, sc.checkIndex)), rfl,
                by subst hfl; rfl, hfnw1.trans hfc1, hfnw2.trans hfc2, hrnw⟩)
        (wT, #[]) (wTB, #[]) (wTB_mid, flMid) ⟨rfl, rfl, rfl, hrel⟩ hT2
      obtain ⟨hflSize, hfwTBc, hmonoB⟩ := list_foldlM_except_unary stepFn
        (fun p0 p1 => p0.2.size ≤ p1.2.size ∧ p1.1.facts = p0.1.facts ∧ StepRel limits.maxSteps p0.1.steps p1.1.steps)
        (fun p => StepCapOk limits.maxSteps p.1.steps)
        (fun _ hc => ⟨Nat.le_refl _, rfl, hc⟩)
        (fun _ _ _ hab hbc => ⟨Nat.le_trans hab.1 hbc.1, hbc.2.1.trans hab.2.1, StepRel.trans hab.2.2 hbc.2.2⟩)
        (fun _ _ h => StepRel.capRight h.2.2)
        checksB.toList
        (fun sc _ ⟨c0, fl0⟩ ⟨c1, fl1⟩ hc h1 => by
          dsimp only [stepFn, bind, Except.bind] at h1
          cases hec : c0.evalCheck sc st extKeys limits ffi with
          | error _ => rw [hec] at h1; cases h1
          | ok res =>
              rcases res with ⟨nw, passed⟩; rw [hec] at h1
              simp only [Except.ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
              obtain ⟨hfnw, hmnw⟩ := evalCheck_monotone c0 sc st extKeys limits ffi hc nw passed hec
              exact ⟨by cases passed <;> simp, hfnw, hmnw⟩)
        (wTB_mid, flMid) (wTBc, #[]) (StepRel.capRight hrelMid) hTB
      have hflEmpty : flMid = #[] := by
        cases flMid with | mk l => cases l with | nil => rfl | cons _ _ => simp at hflSize
      subst hflEmpty; subst hflEq
      exact ⟨wTc, hT1, hfwTc, hfwTBc.trans hfwTBmid, StepRel.trans hrelMid hmonoB⟩

/-- Full Datalog authorization pipeline on a world with explicit `authorizerScopes`:
    fixed-point closure, all checks pass, and sequential policies allow with `policyIndex`. -/
def AuthorizesScoped (w : World) (rules : Array ScopedRule) (checks : Array ScopedCheck)
    (policies : Array Policy) (st : SymbolTable) (authorizerScopes : Array Scope)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (policyIndex : Nat) : Prop :=
  ∃ w1 w2 w3,
    w.runRules rules st extKeys limits ffi = .ok w1 ∧
    w1.evalChecks checks st extKeys limits ffi = .ok (w2, #[]) ∧
    w2.evalPolicies policies st authorizerScopes extKeys limits ffi = .ok (w3, .allow policyIndex)

/-- Full Datalog authorization pipeline with default empty authorizer scopes. -/
def Authorizes (w : World) (rules : Array ScopedRule) (checks : Array ScopedCheck)
    (policies : Array Policy) (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable) (policyIndex : Nat) : Prop :=
  AuthorizesScoped w rules checks policies st #[] extKeys limits ffi policyIndex

/-- **`(L + 1)`-Block Prefix Attenuation Monotonicity**:
    Given a prefix-scoped world `wT` and any extended world `wTB` preserving `prefixSlice L`
    (`wT.facts.size ≤ wTB.facts.size`, `wTB.steps = wT.steps`, `wTB.iterations = wT.iterations`)
    together with any suffix-block rules `rulesB` (`origin = .block k`, `k ≥ L + 1`) and
    arbitrary suffix checks `checksB`, if `wTB` authorizes with `policyIndex`, then `wT`
    also authorizes with `policyIndex`. -/
theorem attenuation_monotonicity_prefix (L : Nat)
    (wT wTB : World) (rulesT rulesB : Array ScopedRule)
    (checksT checksB : Array ScopedCheck) (policies : Array Policy)
    (st : SymbolTable) (authorizerScopes : Array Scope)
    (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable) (policyIndex : Nat)
    (hcap : StepCapOk limits.maxSteps wT.steps)
    (hslice0 : prefixSlice L wT.facts = prefixSlice L wTB.facts)
    (hsize0 : wT.facts.size ≤ wTB.facts.size)
    (hsteps0 : wTB.steps = wT.steps)
    (hiter0 : wTB.iterations = wT.iterations)
    (hrulesT : ∀ sr ∈ rulesT.toList,
      IsPrefixOrigin L sr.origin ∧
      IsPrefixScoped L sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys)
    (hchecksT : ∀ sc ∈ checksT.toList, ∀ q ∈ sc.check.queries.toList,
      IsPrefixScoped L sc.origin q.scopes sc.blockScopes st.publicKeys extKeys)
    (hpolicies : ∀ pol ∈ policies.toList, ∀ q ∈ pol.queries.toList,
      IsPrefixScoped L .authorizer q.scopes authorizerScopes st.publicKeys extKeys)
    (hrulesB : ∀ sr ∈ rulesB.toList, ∃ k ≥ L + 1, sr.origin = .block k)
    (hallowTB : AuthorizesScoped wTB (rulesT ++ rulesB) (checksT ++ checksB)
      policies st authorizerScopes extKeys limits ffi policyIndex) :
    AuthorizesScoped wT rulesT checksT policies st authorizerScopes extKeys limits ffi policyIndex := by
  rcases hallowTB with ⟨wTB1, wTB2, wTB3, hrunTB, hchkTB, hpolTB⟩
  have hrel0 : StepRel limits.maxSteps wT.steps wTB.steps := by
    rw [hsteps0]; exact hcap
  obtain ⟨wT1, hrunT, hslice1, hrel1⟩ := runRules_prefix_scope_isolation L wT wTB
    rulesT rulesB st extKeys limits ffi hrulesT hrulesB
    hslice0 hsize0 hiter0.symm hrel0 wTB1 hrunTB
  have hchkSlice : ∀ sc ∈ checksT.toList, ∀ q ∈ sc.check.queries.toList,
      let t := resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys
      trustedSlice t wT1.facts = trustedSlice t wTB1.facts :=
    fun sc hsc q hq => trustedSlice_eq_of_prefixSlice_eq (hchecksT sc hsc q hq) hslice1
  obtain ⟨wT2, hchkT, hfwT2, hfwTB2, hrel2⟩ := evalChecks_attenuation_monotonicity wT1 wTB1 checksT checksB
    st extKeys limits ffi hchkSlice hrel1 wTB2 hchkTB
  have hpolSlice : ∀ pol ∈ policies.toList, ∀ q ∈ pol.queries.toList,
      let t := resolveTrustedOrigins .authorizer q.scopes authorizerScopes st.publicKeys extKeys
      trustedSlice t wT2.facts = trustedSlice t wTB2.facts :=
    fun pol hpol q hq => trustedSlice_eq_of_prefixSlice_eq (hpolicies pol hpol q hq)
      (by rw [hfwT2, hfwTB2]; exact hslice1)
  obtain ⟨wT3, hpolT, _⟩ := evalPolicies_scope_isolation wT2 wTB2 policies st authorizerScopes extKeys limits ffi
    hpolSlice hrel2 wTB3 (.allow policyIndex) hpolTB
  exact ⟨wT1, wT2, wT3, hrunT, hchkT, hpolT⟩

/-- **Multi-Block Attenuation Monotonicity**:
    Given an authority-scoped world `wT` and any attenuated world `wTB` preserving the
    authority-trusted fact slice (`wT.facts.size ≤ wTB.facts.size`, `wT.steps = wTB.steps`,
    `wT.iterations = wTB.iterations`) together with any attenuation-block rules `rulesB`
    (`origin = .block k`, `k ≥ 1`) and arbitrary attenuation checks `checksB`,
    if `wTB` authorizes with `policyIndex`, then `wT` also authorizes with `policyIndex`. -/
theorem attenuation_monotonicity_multi
    (wT wTB : World) (rulesT rulesB : Array ScopedRule)
    (checksT checksB : Array ScopedCheck) (policies : Array Policy)
    (st : SymbolTable) (authorizerScopes : Array Scope)
    (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable) (policyIndex : Nat)
    (hcap : StepCapOk limits.maxSteps wT.steps)
    (hslice0 : trustedSlice authorityTrustedOrigins wT.facts =
      trustedSlice authorityTrustedOrigins wTB.facts)
    (hsize0 : wT.facts.size ≤ wTB.facts.size)
    (hsteps0 : wTB.steps = wT.steps)
    (hiter0 : wTB.iterations = wT.iterations)
    (hrulesT : ∀ sr ∈ rulesT.toList,
      (sr.origin = .authorizer ∨ sr.origin = .block 0) ∧
      IsAuthorityScoped sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys)
    (hchecksT : ∀ sc ∈ checksT.toList, ∀ q ∈ sc.check.queries.toList,
      IsAuthorityScoped sc.origin q.scopes sc.blockScopes st.publicKeys extKeys)
    (hpolicies : ∀ pol ∈ policies.toList, ∀ q ∈ pol.queries.toList,
      IsAuthorityScoped .authorizer q.scopes authorizerScopes st.publicKeys extKeys)
    (hrulesB : ∀ sr ∈ rulesB.toList, ∃ k ≥ 1, sr.origin = .block k)
    (hallowTB : AuthorizesScoped wTB (rulesT ++ rulesB) (checksT ++ checksB)
      policies st authorizerScopes extKeys limits ffi policyIndex) :
    AuthorizesScoped wT rulesT checksT policies st authorizerScopes extKeys limits ffi policyIndex :=
  attenuation_monotonicity_prefix 0 wT wTB rulesT rulesB checksT checksB policies
    st authorizerScopes extKeys limits ffi policyIndex
    hcap (by simpa [prefixSlice_zero_eq_authority] using hslice0) hsize0 hsteps0 hiter0
    (fun sr hsr =>
      let ⟨horig, hauth⟩ := hrulesT sr hsr
      ⟨(isPrefixOrigin_zero_iff sr.origin).mpr horig, by
        unfold IsPrefixScoped; rw [hauth]; exact isPrefixTrusted_authority⟩)
    (fun sc hsc q hq => by
      unfold IsPrefixScoped; rw [hchecksT sc hsc q hq]; exact isPrefixTrusted_authority)
    (fun pol hpol q hq => by
      unfold IsPrefixScoped; rw [hpolicies pol hpol q hq]; exact isPrefixTrusted_authority)
    hrulesB hallowTB

/-- **Theorem 5 (Attenuation Monotonicity)**:
    For any authority-scoped token + authorizer `(wT, rulesT, checksT, policies)` and any
    attenuation block `B = (factsB, rulesB, checksB)` appended at block index `k ≥ 1`
    (carrying arbitrary facts, rules, scopes, and checks of any kind `one`/`all`/`reject`),
    if the attenuated token `(T ++ [B])` is allowed with policy `policyIndex`,
    then the unattenuated token `T` is ALSO allowed with the EXACT SAME `policyIndex`. -/
theorem attenuation_monotonicity
    (wT : World) (rulesT : Array ScopedRule) (checksT : Array ScopedCheck) (policies : Array Policy)
    (k : Nat) (hk : k ≥ 1)
    (factsB : Array Fact) (rulesB : Array ScopedRule) (checksB : Array ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable) (policyIndex : Nat)
    (hcap : StepCapOk limits.maxSteps wT.steps)
    (hrulesT : ∀ sr ∈ rulesT.toList,
      (sr.origin = .authorizer ∨ sr.origin = .block 0) ∧
      IsAuthorityScoped sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys)
    (hchecksT : ∀ sc ∈ checksT.toList, ∀ q ∈ sc.check.queries.toList,
      IsAuthorityScoped sc.origin q.scopes sc.blockScopes st.publicKeys extKeys)
    (hpolicies : ∀ pol ∈ policies.toList, ∀ q ∈ pol.queries.toList,
      IsAuthorityScoped .authorizer q.scopes #[] st.publicKeys extKeys)
    (hrulesB : ∀ sr ∈ rulesB.toList, sr.origin = .block k)
    (hallowTB : Authorizes (wT.addFacts (.block k) factsB) (rulesT ++ rulesB) (checksT ++ checksB)
      policies st extKeys limits ffi policyIndex) :
    Authorizes wT rulesT checksT policies st extKeys limits ffi policyIndex := by
  obtain ⟨hslice0, hsize0, hsteps0, hiter0⟩ := trustedSlice_addFacts_attenuation wT k hk factsB
  exact attenuation_monotonicity_multi wT (wT.addFacts (.block k) factsB) rulesT rulesB
    checksT checksB policies st #[] extKeys limits ffi policyIndex
    hcap hslice0.symm hsize0 hsteps0 hiter0 hrulesT hchecksT hpolicies
    (fun sr hsr => ⟨k, hk, hrulesB sr hsr⟩) hallowTB

end BiscuitProofs.Datalog
