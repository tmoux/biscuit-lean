import BiscuitProofs.Datalog.Common
import BiscuitProofs.Datalog.ExprSoundness

/-! World-level isolation, provenance, and step-monotonicity proofs:
- Unified unary (`foldBodyMatches_unary`) and binary (`foldBodyMatches_shift_of_origins`)
  `foldBodyMatches` inductions, yielding `foldBodyMatches_invariant`, `foldBodyMatches_monotone`,
  `foldBodyMatches_shift`, and origin-aware authority shift without duplication.
- Unified `runSingleRule_unary` yielding both `runSingleRule_append_provenance` / `runSingleRule_provenance`
  and `runSingleRule_monotone`.
- Shared `matchQuery_fold_shift`, `matchQuery_fold_monotone`, `matchAnyQuery_shift`, and
  `matchAnyQuery_monotone` yielding compact proofs for `matchQueryOne_*`, `matchQueryAll_*`,
  `evalCheck_*`, `evalPolicies_scope_isolation`, and `query_scope_isolation`.
-/

namespace BiscuitProofs.Datalog

open Biscuit.Datalog
open Biscuit.Datalog.Expr
open Biscuit.Format
open Biscuit.Crypto

/-! ### 1. Unified `foldBodyMatches` Unary & Shift Inductions -/

/-- Extract the accumulator carried by a `MatchControl`. -/
def matchCtrlVal {α : Type} : MatchControl α → α
  | .cont a => a
  | .stop a => a

/-- Every candidate fact returned by `computeCandidates` has all its origins inside `trusted`. -/
theorem computeCandidates_origins_trusted (facts : Array TaggedFact) (body : Array Predicate)
    (trusted : TrustedOrigins) :
    ∀ pair ∈ computeCandidates facts body trusted,
      ∀ tf ∈ pair.2, ∀ o ∈ tf.origins.toList, o ∈ trusted.origins.toList := by
  intro pair hpair tf htf o ho
  unfold computeCandidates at hpair
  rcases List.mem_map.mp hpair with ⟨pred, _, hpeq⟩
  subst hpeq
  simp only [List.mem_filter, Bool.and_eq_true] at htf
  exact (trusts_iff trusted tf.origins).mp htf.2.2 o ho

/-- Unified unary induction over `foldBodyMatches`, parameterized by a step/accumulator
    predicate `P : α → UInt64 → UInt64 → Prop` and an origin predicate `Q : Origin → Prop`.
    Instantiating `P` yields both `foldBodyMatches_invariant` and `foldBodyMatches_monotone`. -/
theorem foldBodyMatches_unary {α : Type}
    (P : α → UInt64 → UInt64 → Prop) (Q : Origin → Prop)
    (hright : ∀ a t1 t2, P a t1 t2 → P a t2 t2)
    (htrans : ∀ a b t1 t2 t3, P a t1 t2 → P b t2 t3 → P b t1 t3)
    (cands : List (Predicate × List TaggedFact))
    (bindings : Bindings) (premiseOrigins : Array Origin)
    (maxSteps : Option UInt64) (acc : α)
    (onMatch : Bindings → Array Origin → α → WorldM (MatchControl α))
    (s : UInt64) (ctrl : MatchControl α) (s' : UInt64)
    (htick : ∀ a t ta, P a t t → (tickWorldStep maxSteps).run.run t = (.ok (), ta) → P a t ta)
    (hacc : P acc s s)
    (hprem : ∀ o ∈ premiseOrigins.toList, Q o)
    (hcands : ∀ pair ∈ cands, ∀ tf ∈ pair.2, ∀ o ∈ tf.origins.toList, Q o)
    (hon : ∀ b origs a s0 c s1, P a s0 s0 → (∀ o ∈ origs.toList, Q o) →
      (onMatch b origs a).run.run s0 = (.ok c, s1) → P (matchCtrlVal c) s0 s1)
    (hfb : (foldBodyMatches cands bindings premiseOrigins maxSteps acc onMatch).run.run s = (.ok ctrl, s')) :
    P (matchCtrlVal ctrl) s s' := by
  induction cands generalizing bindings premiseOrigins acc s ctrl s' with
  | nil =>
      unfold foldBodyMatches at hfb
      exact hon bindings premiseOrigins acc s ctrl s' hacc hprem hfb
  | cons pair rest ih =>
      rcases pair with ⟨pred, predCands⟩
      have hpairQ := hcands (pred, predCands) (.head _)
      have hrestQ : ∀ p ∈ rest, ∀ tf ∈ p.2, ∀ o ∈ tf.origins.toList, Q o :=
        fun p hp => hcands p (.tail _ hp)
      unfold foldBodyMatches at hfb
      suffices htry : ∀ (cs : List TaggedFact) (cur : α) (s0 : UInt64) (c : MatchControl α) (s1 : UInt64),
          P cur s0 s0 → (∀ tf ∈ cs, ∀ o ∈ tf.origins.toList, Q o) →
          (foldBodyMatches.tryCands bindings premiseOrigins maxSteps onMatch pred rest cs cur).run.run s0 = (.ok c, s1) →
          P (matchCtrlVal c) s0 s1 from
        htry predCands acc s ctrl s' hacc hpairQ hfb
      intro cs
      induction cs with
      | nil =>
          intro cur s0 c s1 hcur _ hcs
          simp only [foldBodyMatches.tryCands, esM_pure_run] at hcs
          rcases Prod.mk.inj hcs with ⟨hc, rfl⟩; cases hc; exact hcur
      | cons tf more ihcs =>
          intro cur s0 c s1 hcur hcsQ hcs
          unfold foldBodyMatches.tryCands at hcs
          obtain ⟨_, sa, htk, hcs⟩ := esM_bind_elim _ _ s0 c s1 hcs
          have h1 := htick cur s0 sa hcur htk
          have hcura := hright cur s0 sa h1
          cases hu : unifyPredicate pred tf.fact.predicate bindings with
          | none =>
              rw [hu] at hcs
              exact htrans cur _ s0 sa s1 h1
                (ihcs cur sa c s1 hcura (fun t ht => hcsQ t (.tail _ ht)) hcs)
          | some bindings' =>
              rw [hu] at hcs
              have horig' : ∀ o ∈ (unionOrigins premiseOrigins tf.origins).toList, Q o := fun o ho =>
                match (mem_unionOrigins_iff o premiseOrigins tf.origins).mp ho with
                | .inl h => hprem o h
                | .inr h => hcsQ tf (.head _) o h
              obtain ⟨csub, sb, hrec, hcs⟩ := esM_bind_elim _ _ sa c s1 hcs
              have hsub := ih bindings' (unionOrigins premiseOrigins tf.origins) cur sa csub sb
                hcura horig' hrestQ hrec
              cases csub with
              | stop final =>
                  simp only [esM_pure_run] at hcs
                  rcases Prod.mk.inj hcs with ⟨hc, rfl⟩; cases hc
                  exact htrans cur final s0 sa sb h1 hsub
              | cont next =>
                  have h3 := ihcs next sb c s1 (hright next sa sb hsub)
                    (fun t ht => hcsQ t (.tail _ ht)) hcs
                  exact htrans cur _ s0 sa s1 h1 (htrans next _ sa sb s1 hsub h3)

/-- Generic invariant preservation over `foldBodyMatches`. -/
theorem foldBodyMatches_invariant {α : Type}
    (P : α → Prop) (Q : Origin → Prop)
    (cands : List (Predicate × List TaggedFact))
    (bindings : Bindings) (premiseOrigins : Array Origin)
    (maxSteps : Option UInt64) (acc : α)
    (onMatch : Bindings → Array Origin → α → WorldM (MatchControl α))
    (s : UInt64) (ctrl : MatchControl α) (s' : UInt64)
    (hacc : P acc)
    (hprem : ∀ o ∈ premiseOrigins.toList, Q o)
    (hcands : ∀ pair ∈ cands, ∀ tf ∈ pair.2, ∀ o ∈ tf.origins.toList, Q o)
    (hon : ∀ b origs a s0 c s1, P a → (∀ o ∈ origs.toList, Q o) →
      (onMatch b origs a).run.run s0 = (.ok c, s1) → P (matchCtrlVal c))
    (hfb : (foldBodyMatches cands bindings premiseOrigins maxSteps acc onMatch).run.run s = (.ok ctrl, s')) :
    P (matchCtrlVal ctrl) :=
  foldBodyMatches_unary (fun a _ _ => P a) Q (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    cands bindings premiseOrigins maxSteps acc onMatch s ctrl s'
    (fun _ _ _ h _ => h) hacc hprem hcands hon hfb

/-- Step-monotonicity of `foldBodyMatches` when `onMatch` is step-monotone. -/
theorem foldBodyMatches_monotone {α : Type}
    (cands : List (Predicate × List TaggedFact))
    (bindings : Bindings) (premiseOrigins : Array Origin)
    (maxSteps : Option UInt64) (acc : α)
    (onMatch : Bindings → Array Origin → α → WorldM (MatchControl α))
    (s : UInt64) (hcap : StepCapOk maxSteps s)
    (ctrl : MatchControl α) (s' : UInt64)
    (hon : ∀ b origs a t c t', StepCapOk maxSteps t →
      (onMatch b origs a).run.run t = (.ok c, t') → StepRel maxSteps t t')
    (h : (foldBodyMatches cands bindings premiseOrigins maxSteps acc onMatch).run.run s = (.ok ctrl, s')) :
    StepRel maxSteps s s' :=
  foldBodyMatches_unary (fun _ t1 t2 => StepRel maxSteps t1 t2) (fun _ => True)
    (fun _ _ _ => StepRel.capRight) (fun _ _ _ _ _ => StepRel.trans)
    cands bindings premiseOrigins maxSteps acc onMatch s ctrl s'
    (fun _ t ta ht => tickWorldStep_monotone maxSteps t ta ht)
    hcap (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun b origs a t c t' ht _ => hon b origs a t c t' ht) h

/-- Unified origin-aware binary step-shift induction over `foldBodyMatches`.
    Yields both `foldBodyMatches_shift` (`Q := fun _ => True`) and the authority-origin
    shift needed inside `runSingleRule_authority_shift`. -/
theorem foldBodyMatches_shift_of_origins {α : Type}
    (Q : Origin → Prop)
    (cands : List (Predicate × List TaggedFact))
    (bindings : Bindings) (premiseOrigins : Array Origin)
    (maxSteps : Option UInt64) (acc : α)
    (onMatch1 onMatch2 : Bindings → Array Origin → α → WorldM (MatchControl α))
    (s1 s2 : UInt64) (hrel : StepRel maxSteps s1 s2)
    (ctrl : MatchControl α) (s2' : UInt64)
    (hprem : ∀ o ∈ premiseOrigins.toList, Q o)
    (hcands : ∀ pair ∈ cands, ∀ tf ∈ pair.2, ∀ o ∈ tf.origins.toList, Q o)
    (hon : ∀ b origs a t1 t2 c t2', (∀ o ∈ origs.toList, Q o) → StepRel maxSteps t1 t2 →
      (onMatch2 b origs a).run.run t2 = (.ok c, t2') →
      ∃ t1', (onMatch1 b origs a).run.run t1 = (.ok c, t1') ∧ StepRel maxSteps t1' t2')
    (h2 : (foldBodyMatches cands bindings premiseOrigins maxSteps acc onMatch2).run.run s2 = (.ok ctrl, s2')) :
    ∃ s1', (foldBodyMatches cands bindings premiseOrigins maxSteps acc onMatch1).run.run s1 = (.ok ctrl, s1') ∧
      StepRel maxSteps s1' s2' := by
  induction cands generalizing bindings premiseOrigins acc s1 s2 ctrl s2' with
  | nil =>
      unfold foldBodyMatches at h2 ⊢
      exact hon bindings premiseOrigins acc s1 s2 ctrl s2' hprem hrel h2
  | cons pair rest ih =>
      rcases pair with ⟨pred, predCands⟩
      have hpairQ := hcands (pred, predCands) (.head _)
      have hrestQ : ∀ p ∈ rest, ∀ tf ∈ p.2, ∀ o ∈ tf.origins.toList, Q o :=
        fun p hp => hcands p (.tail _ hp)
      unfold foldBodyMatches at h2 ⊢
      suffices htry : ∀ (cs : List TaggedFact) (cur : α) (t1 t2 : UInt64) (c : MatchControl α) (t2' : UInt64),
          (∀ tf ∈ cs, ∀ o ∈ tf.origins.toList, Q o) → StepRel maxSteps t1 t2 →
          (foldBodyMatches.tryCands bindings premiseOrigins maxSteps onMatch2 pred rest cs cur).run.run t2 = (.ok c, t2') →
          ∃ t1', (foldBodyMatches.tryCands bindings premiseOrigins maxSteps onMatch1 pred rest cs cur).run.run t1 = (.ok c, t1') ∧
            StepRel maxSteps t1' t2' from
        htry predCands acc s1 s2 ctrl s2' hpairQ hrel h2
      intro cs
      induction cs with
      | nil =>
          intro cur t1 t2 c t2' _ hrt hcs2
          simp only [foldBodyMatches.tryCands, esM_pure_run] at hcs2 ⊢
          rcases Prod.mk.inj hcs2 with ⟨hc, rfl⟩; cases hc; exact ⟨t1, rfl, hrt⟩
      | cons tf more ihcs =>
          intro cur t1 t2 c t2' hcsQ hrt hcs2
          unfold foldBodyMatches.tryCands at hcs2 ⊢
          rw [esM_bind_run] at hcs2 ⊢
          have htk := tickWorldStep_shift maxSteps t1 t2 hrt
          cases ht2 : (tickWorldStep maxSteps).run.run t2 with
          | mk rt2 t2a =>
              rw [ht2] at hcs2 htk
              cases rt2 with
              | error _ => cases hcs2
              | ok _ =>
                  cases ht1 : (tickWorldStep maxSteps).run.run t1 with
                  | mk rt1 t1a =>
                      rw [ht1] at htk
                      cases rt1 with
                      | error _ => exact False.elim htk
                      | ok _ =>
                          dsimp only at hcs2 ⊢
                          cases hu : unifyPredicate pred tf.fact.predicate bindings with
                          | none =>
                              rw [hu] at hcs2
                              exact ihcs cur t1a t2a c t2' (fun t ht => hcsQ t (.tail _ ht)) htk hcs2
                          | some bindings' =>
                              rw [hu] at hcs2
                              have horig' : ∀ o ∈ (unionOrigins premiseOrigins tf.origins).toList, Q o := fun o ho =>
                                match (mem_unionOrigins_iff o premiseOrigins tf.origins).mp ho with
                                | .inl h => hprem o h
                                | .inr h => hcsQ tf (.head _) o h
                              obtain ⟨csub, t2b, hsub2, hcs2⟩ := esM_bind_elim _ _ t2a c t2' hcs2
                              obtain ⟨t1b, hsub1, hrelb⟩ :=
                                ih bindings' (unionOrigins premiseOrigins tf.origins) cur t1a t2a htk csub t2b horig' hrestQ hsub2
                              rw [esM_bind_run, hsub1]
                              cases csub with
                              | stop final =>
                                  simp only [esM_pure_run] at hcs2 ⊢
                                  rcases Prod.mk.inj hcs2 with ⟨hc, rfl⟩; cases hc
                                  exact ⟨t1b, rfl, hrelb⟩
                              | cont next =>
                                  exact ihcs next t1b t2b c t2' (fun t ht => hcsQ t (.tail _ ht)) hrelb hcs2

/-- Step-shift preservation across `foldBodyMatches` when `onMatch1` agrees with `onMatch2`. -/
theorem foldBodyMatches_shift {α : Type}
    (cands : List (Predicate × List TaggedFact))
    (bindings : Bindings) (premiseOrigins : Array Origin)
    (maxSteps : Option UInt64) (acc : α)
    (onMatch1 onMatch2 : Bindings → Array Origin → α → WorldM (MatchControl α))
    (s1 s2 : UInt64) (hrel : StepRel maxSteps s1 s2)
    (ctrl : MatchControl α) (s2' : UInt64)
    (hon : ∀ b origs a t1 t2 c t2', StepRel maxSteps t1 t2 →
      (onMatch2 b origs a).run.run t2 = (.ok c, t2') →
      ∃ t1', (onMatch1 b origs a).run.run t1 = (.ok c, t1') ∧ StepRel maxSteps t1' t2')
    (h2 : (foldBodyMatches cands bindings premiseOrigins maxSteps acc onMatch2).run.run s2 = (.ok ctrl, s2')) :
    ∃ s1', (foldBodyMatches cands bindings premiseOrigins maxSteps acc onMatch1).run.run s1 = (.ok ctrl, s1') ∧
      StepRel maxSteps s1' s2' :=
  foldBodyMatches_shift_of_origins (fun _ => True) cands bindings premiseOrigins maxSteps acc
    onMatch1 onMatch2 s1 s2 hrel ctrl s2'
    (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun b origs a t1 t2 c t2' _ => hon b origs a t1 t2 c t2') h2

/-! ### 2. `runSingleRule`: Provenance, Monotonicity, & Authority Shift -/

/-- Unified unary induction over `World.runSingleRule`, yielding both provenance and step monotonicity. -/
private theorem runSingleRule_unary (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (P : Array TaggedFact → UInt64 → UInt64 → Prop)
    (hright : ∀ a t1 t2, P a t1 t2 → P a t2 t2)
    (htrans : ∀ a b t1 t2 t3, P a t1 t2 → P b t2 t3 → P b t1 t3)
    (htick : ∀ a t ta, P a t t → (tickWorldStep limits.maxSteps).run.run t = (.ok (), ta) → P a t ta)
    (hexpr : ∀ b a t eb ta, P a t t →
      (evalRuleExpressions sr.rule.expressions.toList b st ffi limits.maxSteps).run.run t = (.ok eb, ta) →
      P a t ta)
    (hpush : ∀ a origs headFact t ta, P a t ta → (∀ o ∈ origs.toList, o ∈ trusted.origins.toList) →
      P (a.push { origins := insertOrigin sr.origin origs, fact := headFact }) t ta)
    (pending out : Array TaggedFact) (s s' : UInt64)
    (hinit : P pending s s)
    (hrun : (World.runSingleRule w sr trusted st limits ffi pending).run.run s = (.ok out, s')) :
    P out s s' := by
  unfold World.runSingleRule at hrun
  obtain ⟨ctrl, sa, hfb, hpost⟩ := esM_bind_elim _ _ s out s' hrun
  have hinv := foldBodyMatches_unary P (fun o => o ∈ trusted.origins.toList) hright htrans
    (computeCandidates w.facts sr.rule.body trusted) #[] #[] limits.maxSteps pending _ s ctrl sa
    htick hinit (by simp) (computeCandidates_origins_trusted w.facts sr.rule.body trusted)
    (by
      intro b origs a s0 c s1 ha horigs hm
      obtain ⟨ok, sb, he, hm⟩ := esM_bind_elim _ _ s0 c s1 hm
      have hea := hexpr b a s0 ok sb ha he
      cases ok with
      | false =>
          simp only [Bool.not_false, ↓reduceIte, esM_pure_run] at hm
          rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc; exact hea
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
          cases hinst : instantiateHead sr.rule.head b with
          | error e => rw [hinst, esM_throw_bind] at hm; cases hm
          | ok headFact =>
              rw [hinst, esM_pure_bind] at hm
              let tf : TaggedFact := { origins := insertOrigin sr.origin origs, fact := headFact }
              by_cases hcont : w.facts.contains tf || a.contains tf
              · simp only [tf, hcont, ↓reduceIte, esM_pure_run] at hm
                rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc; exact hea
              · simp only [tf, hcont, Bool.false_eq_true, ↓reduceIte] at hm
                by_cases hlim : w.facts.size + a.size ≥ limits.maxFacts.toNat
                · simp only [hlim, ↓reduceIte, esM_throw_run] at hm; cases hm
                · simp only [hlim, ↓reduceIte, esM_pure_run] at hm
                  rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc
                  exact hpush a origs headFact s0 sb hea horigs)
    hfb
  cases ctrl <;> (simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨hf, rfl⟩; cases hf; exact hinv)

/-- `runSingleRule` only appends facts carrying `sr.origin` with all other origins in `trusted`. -/
theorem runSingleRule_append_provenance (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable) (pending : Array TaggedFact) (s : UInt64)
    (out : Array TaggedFact) (s' : UInt64)
    (hrun : (World.runSingleRule w sr trusted st limits ffi pending).run.run s = (.ok out, s')) :
    ∃ extra, out = pending ++ extra ∧
      ∀ tf ∈ extra.toList,
        sr.origin ∈ tf.origins.toList ∧
        ∀ o ∈ tf.origins.toList, o = sr.origin ∨ o ∈ trusted.origins.toList :=
  runSingleRule_unary w sr trusted st limits ffi
    (fun acc _ _ => ∃ extra, acc = pending ++ extra ∧
      ∀ tf ∈ extra.toList, sr.origin ∈ tf.origins.toList ∧
        ∀ o ∈ tf.origins.toList, o = sr.origin ∨ o ∈ trusted.origins.toList)
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ h _ => h) (fun _ _ _ _ _ h _ => h)
    (fun a origs headFact _ _ ⟨extra, ha, hextra⟩ horigs => by
      subst ha
      refine ⟨extra.push { origins := insertOrigin sr.origin origs, fact := headFact },
        Array.append_push.symm, fun t ht => ?_⟩
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
      rcases ht with h1 | rfl
      · exact hextra t h1
      · exact ⟨mem_insertOrigin_self sr.origin origs, fun o ho =>
          ((mem_insertOrigin_iff sr.origin o origs).mp ho).imp id (horigs o)⟩)
    pending out s s' ⟨#[], by simp, by simp⟩ hrun

/-- Every fact added by `runSingleRule` either came from `pending` or carries `sr.origin` and
    has all other origins inside `trusted`. -/
theorem runSingleRule_provenance (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable) (pending : Array TaggedFact) (s : UInt64)
    (out : Array TaggedFact) (s' : UInt64)
    (hrun : (World.runSingleRule w sr trusted st limits ffi pending).run.run s = (.ok out, s')) :
    (∀ tf ∈ pending.toList, tf ∈ out.toList) ∧
    (∀ tf ∈ out.toList,
      tf ∈ pending.toList ∨
      (sr.origin ∈ tf.origins.toList ∧
       ∀ o ∈ tf.origins.toList, o = sr.origin ∨ o ∈ trusted.origins.toList)) := by
  obtain ⟨extra, rfl, hextra⟩ := runSingleRule_append_provenance w sr trusted st limits ffi pending s out s' hrun
  refine ⟨fun tf htf => by rw [Array.toList_append, List.mem_append]; exact .inl htf, fun tf htf => ?_⟩
  rw [Array.toList_append, List.mem_append] at htf
  exact htf.imp id (hextra tf)

theorem runSingleRule_monotone (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable) (pending : Array TaggedFact)
    (s : UInt64) (hcap : StepCapOk limits.maxSteps s) (out : Array TaggedFact) (s' : UInt64)
    (h : (World.runSingleRule w sr trusted st limits ffi pending).run.run s = (.ok out, s')) :
    StepRel limits.maxSteps s s' :=
  runSingleRule_unary w sr trusted st limits ffi
    (fun _ t1 t2 => StepRel limits.maxSteps t1 t2)
    (fun _ _ _ => StepRel.capRight) (fun _ _ _ _ _ => StepRel.trans)
    (fun _ t ta ht => tickWorldStep_monotone limits.maxSteps t ta ht)
    (fun b _ t eb ta ht => evalRuleExpressions_monotone sr.rule.expressions.toList b st ffi limits.maxSteps t ht eb ta)
    (fun _ _ _ _ _ h _ => h)
    pending out s s' hcap h

/-- Scope-isolated `runSingleRule` for an `(L + 1)`-block prefix: a prefix-scoped rule
    (`IsPrefixOrigin L sr.origin`, `IsPrefixTrusted L trusted`) derives the EXACT same facts
    on `w1` and `w2` when their prefix slices agree and `w1.facts.size ≤ w2.facts.size`. -/
theorem runSingleRule_prefix_shift (L : Nat) (w1 w2 : World) (sr : ScopedRule)
    (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable) (pending : Array TaggedFact)
    (hsrorig : IsPrefixOrigin L sr.origin)
    (htrusted : IsPrefixTrusted L trusted)
    (hslice : prefixSlice L w1.facts = prefixSlice L w2.facts)
    (hsize : w1.facts.size ≤ w2.facts.size)
    (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2)
    (out : Array TaggedFact) (s2' : UInt64)
    (h2 : (World.runSingleRule w2 sr trusted st limits ffi pending).run.run s2 = (.ok out, s2')) :
    ∃ s1', (World.runSingleRule w1 sr trusted st limits ffi pending).run.run s1 = (.ok out, s1') ∧
      StepRel limits.maxSteps s1' s2' := by
  have htrSlice := trustedSlice_eq_of_prefixSlice_eq htrusted hslice
  let ruleStep (w : World) : Bindings → Array Origin → Array TaggedFact → WorldM (MatchControl (Array TaggedFact)) :=
    fun binds origs acc => do
      let ok ← evalRuleExpressions sr.rule.expressions.toList binds st ffi limits.maxSteps
      if !ok then pure (.cont acc)
      else
        let headFact ← match instantiateHead sr.rule.head binds with
          | .ok f => pure f
          | .error e => throw (.exprError e)
        let tf : TaggedFact := { origins := insertOrigin sr.origin origs, fact := headFact }
        if w.facts.contains tf || acc.contains tf then pure (.cont acc)
        else if w.facts.size + acc.size ≥ limits.maxFacts.toNat then throw .tooManyFacts
        else pure (.cont (acc.push tf))
  unfold World.runSingleRule at h2 ⊢
  dsimp only at h2 ⊢
  rw [computeCandidates_eq_of_trustedSlice_eq w1.facts w2.facts sr.rule.body trusted htrSlice]
  obtain ⟨ctrl, s2a, hf2, hpost⟩ := esM_bind_elim _ _ s2 out s2' h2
  obtain ⟨s1a, hf1, hrel''⟩ := foldBodyMatches_shift_of_origins
    (IsPrefixOrigin L)
    (computeCandidates w2.facts sr.rule.body trusted) #[] #[] limits.maxSteps pending
    (ruleStep w1) (ruleStep w2) s1 s2 hrel ctrl s2a (by simp)
    (fun pair hp tf htf o ho => htrusted o (computeCandidates_origins_trusted w2.facts sr.rule.body trusted pair hp tf htf o ho))
    (by
      intro binds origs acc t1 t2 c t2' horig hrt hm2
      obtain ⟨ok, ta2, he2, hm2⟩ := esM_bind_elim _ _ t2 c t2' hm2
      obtain ⟨ta1, he1, hrela⟩ :=
        evalRuleExpressions_shift sr.rule.expressions.toList binds st ffi limits.maxSteps t1 t2 hrt ok ta2 he2
      rw [esM_bind_run, he1]; dsimp only at hm2 ⊢
      cases ok with
      | false =>
          simp only [Bool.not_false, ↓reduceIte, esM_pure_run] at hm2 ⊢
          rcases Prod.mk.inj hm2 with ⟨hc, rfl⟩; cases hc; exact ⟨ta1, rfl, hrela⟩
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
          cases hinst : instantiateHead sr.rule.head binds with
          | error e => rw [hinst, esM_throw_bind] at hm2; cases hm2
          | ok headFact =>
              rw [hinst] at hm2; dsimp only at hm2 ⊢; rw [esM_pure_bind] at hm2 ⊢
              have hall : (insertOrigin sr.origin origs).all (isPrefixOriginBool L) = true :=
                (all_isPrefixOriginBool_iff L _).mpr fun o ho =>
                  ((mem_insertOrigin_iff sr.origin o origs).mp ho).elim (fun h => h ▸ hsrorig) (horig o)
              rw [contains_eq_of_prefixSlice_eq hslice hall]
              split at hm2
              · rename_i hc; simp only [hc, ↓reduceIte, esM_pure_run] at hm2 ⊢
                rcases Prod.mk.inj hm2 with ⟨hc', rfl⟩; cases hc'; exact ⟨ta1, rfl, hrela⟩
              · rename_i hc; simp only [hc]
                split at hm2
                · rw [esM_throw_run] at hm2; cases hm2
                · rename_i hlt2
                  have hlt1 : ¬ (w1.facts.size + acc.size ≥ limits.maxFacts.toNat) := by omega
                  simp only [hlt1, ↓reduceIte, esM_pure_run] at hm2 ⊢
                  rcases Prod.mk.inj hm2 with ⟨hc', rfl⟩; cases hc'; exact ⟨ta1, rfl, hrela⟩)
    hf2
  cases ctrl <;>
    (simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨hf, rfl⟩; cases hf
     exact ⟨s1a, esM_bind_intro _ _ s1 s1a s1a _ out hf1 rfl, hrel''⟩)

/-- Scope-isolated `runSingleRule`: an authority-scoped rule (`origin ∈ {.authorizer, .block 0}`,
    `trusted = authorityTrustedOrigins`) derives the EXACT same facts on `w1` and `w2` when
    their authority-trusted slices agree and `w1.facts.size ≤ w2.facts.size`. -/
theorem runSingleRule_authority_shift (w1 w2 : World) (sr : ScopedRule)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable) (pending : Array TaggedFact)
    (hsrorig : sr.origin = .authorizer ∨ sr.origin = .block 0)
    (hslice : trustedSlice authorityTrustedOrigins w1.facts = trustedSlice authorityTrustedOrigins w2.facts)
    (hsize : w1.facts.size ≤ w2.facts.size)
    (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2)
    (out : Array TaggedFact) (s2' : UInt64)
    (h2 : (World.runSingleRule w2 sr authorityTrustedOrigins st limits ffi pending).run.run s2 = (.ok out, s2')) :
    ∃ s1', (World.runSingleRule w1 sr authorityTrustedOrigins st limits ffi pending).run.run s1 = (.ok out, s1') ∧
      StepRel limits.maxSteps s1' s2' :=
  runSingleRule_prefix_shift 0 w1 w2 sr authorityTrustedOrigins st limits ffi pending
    ((isPrefixOrigin_zero_iff sr.origin).mpr hsrorig)
    isPrefixTrusted_authority
    (by simpa [prefixSlice_zero_eq_authority] using hslice)
    hsize s1 s2 hrel out s2' h2

/-! ### 3. Query & Check Scope Isolation (`matchQueryOne`, `matchQueryAll`, `matchAnyQuery`, `evalCheck`, `evalPolicies`, `query`) -/

private theorem matchQuery_fold_shift {α : Type} (cands : List (Predicate × List TaggedFact))
    (exprs : List Expression) (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (init : α) (cT cF : MatchControl α) (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2)
    (ctrl : MatchControl α) (s2' : UInt64)
    (h2 : (foldBodyMatches cands #[] #[] limits.maxSteps init fun bindings _ _ => do
        let ok ← evalRuleExpressions exprs bindings st ffi limits.maxSteps
        if ok then pure cT else pure cF).run.run s2 = (.ok ctrl, s2')) :
    ∃ s1', (foldBodyMatches cands #[] #[] limits.maxSteps init fun bindings _ _ => do
        let ok ← evalRuleExpressions exprs bindings st ffi limits.maxSteps
        if ok then pure cT else pure cF).run.run s1 = (.ok ctrl, s1') ∧
      StepRel limits.maxSteps s1' s2' :=
  foldBodyMatches_shift cands #[] #[] limits.maxSteps init _ _ s1 s2 hrel ctrl s2'
    (fun bind _ _ t1 t2 c t2' hrt hm2 => by
      obtain ⟨ok, ta2, he2, hm2⟩ := esM_bind_elim _ _ t2 c t2' hm2
      obtain ⟨ta1, he1, hrela⟩ := evalRuleExpressions_shift exprs bind st ffi limits.maxSteps t1 t2 hrt ok ta2 he2
      rw [esM_bind_run, he1]
      cases ok <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, esM_pure_run] at hm2 ⊢
         rcases Prod.mk.inj hm2 with ⟨hc, rfl⟩; cases hc; exact ⟨ta1, rfl, hrela⟩))
    h2

private theorem matchQuery_fold_monotone {α : Type} (cands : List (Predicate × List TaggedFact))
    (exprs : List Expression) (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (init : α) (cT cF : MatchControl α) (s : UInt64) (hcap : StepCapOk limits.maxSteps s)
    (ctrl : MatchControl α) (s' : UInt64)
    (h : (foldBodyMatches cands #[] #[] limits.maxSteps init fun bindings _ _ => do
        let ok ← evalRuleExpressions exprs bindings st ffi limits.maxSteps
        if ok then pure cT else pure cF).run.run s = (.ok ctrl, s')) :
    StepRel limits.maxSteps s s' :=
  foldBodyMatches_monotone cands #[] #[] limits.maxSteps init _ s hcap ctrl s'
    (fun bind _ _ t c t' ht hm => by
      obtain ⟨ok, ta, he, hm⟩ := esM_bind_elim _ _ t c t' hm
      have hmono := evalRuleExpressions_monotone exprs bind st ffi limits.maxSteps t ht ok ta he
      cases ok <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, esM_pure_run] at hm
         rcases Prod.mk.inj hm with ⟨_, rfl⟩; exact hmono))
    h

/-- Step-shift preservation for `matchQueryOne`. -/
theorem matchQueryOne_shift (w1 w2 : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hslice : trustedSlice trusted w1.facts = trustedSlice trusted w2.facts)
    (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2) (b : Bool) (s2' : UInt64)
    (h2 : (World.matchQueryOne w2 q trusted st limits ffi).run.run s2 = (.ok b, s2')) :
    ∃ s1', (World.matchQueryOne w1 q trusted st limits ffi).run.run s1 = (.ok b, s1') ∧
      StepRel limits.maxSteps s1' s2' := by
  unfold World.matchQueryOne at h2 ⊢; dsimp only at h2 ⊢
  rw [computeCandidates_eq_of_trustedSlice_eq w1.facts w2.facts q.body trusted hslice]
  obtain ⟨ctrl, s2'', hf2, hpost⟩ := esM_bind_elim _ _ s2 b s2' h2
  obtain ⟨s1'', hf1, hrel''⟩ := matchQuery_fold_shift _ _ st limits ffi false (.stop true) (.cont false) s1 s2 hrel ctrl s2'' hf2
  rw [esM_bind_run, hf1]
  cases ctrl <;> (simp only [esM_pure_run] at hpost ⊢; rcases Prod.mk.inj hpost with ⟨hb, rfl⟩; cases hb; exact ⟨s1'', rfl, hrel''⟩)

/-- Step-shift preservation for `matchQueryAll`. -/
theorem matchQueryAll_shift (w1 w2 : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hslice : trustedSlice trusted w1.facts = trustedSlice trusted w2.facts)
    (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2) (b : Bool) (s2' : UInt64)
    (h2 : (World.matchQueryAll w2 q trusted st limits ffi).run.run s2 = (.ok b, s2')) :
    ∃ s1', (World.matchQueryAll w1 q trusted st limits ffi).run.run s1 = (.ok b, s1') ∧
      StepRel limits.maxSteps s1' s2' := by
  unfold World.matchQueryAll at h2 ⊢; dsimp only at h2 ⊢
  rw [computeCandidates_eq_of_trustedSlice_eq w1.facts w2.facts q.body trusted hslice]
  obtain ⟨ctrl, s2'', hf2, hpost⟩ := esM_bind_elim _ _ s2 b s2' h2
  obtain ⟨s1'', hf1, hrel''⟩ := matchQuery_fold_shift _ _ st limits ffi (false, true) (.cont (true, true)) (.stop (true, false)) s1 s2 hrel ctrl s2'' hf2
  rw [esM_bind_run, hf1]
  cases ctrl with
  | stop p | cont p =>
      rcases p with ⟨saw, ok⟩
      simp only [esM_pure_run] at hpost ⊢
      rcases Prod.mk.inj hpost with ⟨hb, rfl⟩; cases hb; exact ⟨s1'', rfl, hrel''⟩

theorem matchQueryOne_monotone (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (s : UInt64) (hcap : StepCapOk limits.maxSteps s) (b : Bool) (s' : UInt64)
    (h : (World.matchQueryOne w q trusted st limits ffi).run.run s = (.ok b, s')) :
    StepRel limits.maxSteps s s' := by
  unfold World.matchQueryOne at h
  obtain ⟨ctrl, s'', hf, hpost⟩ := esM_bind_elim _ _ s b s' h
  have hm := matchQuery_fold_monotone _ _ st limits ffi false (.stop true) (.cont false) s hcap ctrl s'' hf
  cases ctrl <;> (simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨_, rfl⟩; exact hm)

theorem matchQueryAll_monotone (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (s : UInt64) (hcap : StepCapOk limits.maxSteps s) (b : Bool) (s' : UInt64)
    (h : (World.matchQueryAll w q trusted st limits ffi).run.run s = (.ok b, s')) :
    StepRel limits.maxSteps s s' := by
  unfold World.matchQueryAll at h
  obtain ⟨ctrl, s'', hf, hpost⟩ := esM_bind_elim _ _ s b s' h
  have hm := matchQuery_fold_monotone _ _ st limits ffi (false, true) (.cont (true, true)) (.stop (true, false)) s hcap ctrl s'' hf
  cases ctrl with
  | stop p | cont p =>
      rcases p with ⟨saw, ok⟩
      simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨_, rfl⟩; exact hm

/-- Shared step-shift lemma for `World.matchAnyQuery`. -/
theorem matchAnyQuery_shift (origin : Origin) (blockScopes : Array Scope)
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey))
    (maxSteps : Option UInt64) (m1 m2 : Rule → TrustedOrigins → WorldM Bool) (qs : List Rule)
    (hms : ∀ q ∈ qs, ∀ s1 s2 b s2',
      let t := resolveTrustedOrigins origin q.scopes blockScopes pkTable extKeys
      StepRel maxSteps s1 s2 → (m2 q t).run.run s2 = (.ok b, s2') →
      ∃ s1', (m1 q t).run.run s1 = (.ok b, s1') ∧ StepRel maxSteps s1' s2')
    (s1 s2 : UInt64) (b : Bool) (s2' : UInt64) (hrs : StepRel maxSteps s1 s2)
    (hq2 : (World.matchAnyQuery origin blockScopes pkTable extKeys m2 qs).run.run s2 = (.ok b, s2')) :
    ∃ s1', (World.matchAnyQuery origin blockScopes pkTable extKeys m1 qs).run.run s1 = (.ok b, s1') ∧
      StepRel maxSteps s1' s2' := by
  induction qs generalizing s1 s2 with
  | nil =>
      simp only [World.matchAnyQuery, esM_pure_run] at hq2 ⊢
      rcases Prod.mk.inj hq2 with ⟨hb, rfl⟩; cases hb; exact ⟨s1, rfl, hrs⟩
  | cons q rest ih =>
      unfold World.matchAnyQuery at hq2 ⊢
      obtain ⟨matched, s2a, hm2, hq2⟩ := esM_bind_elim _ _ s2 b s2' hq2
      obtain ⟨s1a, hm1, hrela⟩ := hms q (.head _) s1 s2 matched s2a hrs hm2
      rw [esM_bind_run, hm1]
      cases matched with
      | true =>
          simp only [↓reduceIte, esM_pure_run] at hq2 ⊢
          rcases Prod.mk.inj hq2 with ⟨hb, rfl⟩; cases hb; exact ⟨s1a, rfl, hrela⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hq2 ⊢
          exact ih (fun q' hq' => hms q' (.tail _ hq')) s1a s2a hrela hq2

/-- Shared step-monotonicity lemma for `World.matchAnyQuery`. -/
theorem matchAnyQuery_monotone (origin : Origin) (blockScopes : Array Scope)
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey))
    (maxSteps : Option UInt64) (m : Rule → TrustedOrigins → WorldM Bool) (qs : List Rule)
    (hm : ∀ q t s b s', StepCapOk maxSteps s → (m q t).run.run s = (.ok b, s') → StepRel maxSteps s s')
    (s : UInt64) (b : Bool) (s' : UInt64) (hs : StepCapOk maxSteps s)
    (hq : (World.matchAnyQuery origin blockScopes pkTable extKeys m qs).run.run s = (.ok b, s')) :
    StepRel maxSteps s s' := by
  induction qs generalizing s with
  | nil =>
      simp only [World.matchAnyQuery, esM_pure_run] at hq
      rcases Prod.mk.inj hq with ⟨_, rfl⟩; exact hs
  | cons q rest ih =>
      unfold World.matchAnyQuery at hq
      obtain ⟨matched, sa, h1, hq⟩ := esM_bind_elim _ _ s b s' hq
      have hr1 := hm q _ s matched sa hs h1
      cases matched with
      | true =>
          simp only [↓reduceIte, esM_pure_run] at hq
          rcases Prod.mk.inj hq with ⟨_, rfl⟩; exact hr1
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hq
          exact StepRel.trans hr1 (ih sa (StepRel.capRight hr1) hq)

/-- **Theorem 4a (Scope Isolation for `evalCheck`)**: if every query in `sc` sees the same
    trusted slice in `w1` and `w2` and `StepRel limits.maxSteps w1.steps w2.steps`, then
    whenever `w2.evalCheck` succeeds with `passed`, `w1.evalCheck` succeeds with the identical
    `passed` and preserves `StepRel`. -/
theorem evalCheck_scope_isolation (w1 w2 : World) (sc : ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hslice : ∀ q ∈ sc.check.queries.toList,
      let t := resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys
      trustedSlice t w1.facts = trustedSlice t w2.facts)
    (hrel : StepRel limits.maxSteps w1.steps w2.steps)
    (w2' : World) (passed : Bool)
    (h2 : w2.evalCheck sc st extKeys limits ffi = .ok (w2', passed)) :
    ∃ w1', w1.evalCheck sc st extKeys limits ffi = .ok (w1', passed) ∧
      w1'.facts = w1.facts ∧ StepRel limits.maxSteps w1'.steps w2'.steps := by
  have hone := fun p s2' => matchAnyQuery_shift sc.origin sc.blockScopes st.publicKeys extKeys limits.maxSteps
    (fun q t => World.matchQueryOne w1 q t st limits ffi) (fun q t => World.matchQueryOne w2 q t st limits ffi)
    sc.check.queries.toList
    (fun q hq s1 s2 b s2a hrs => matchQueryOne_shift w1 w2 q _ st limits ffi (hslice q hq) s1 s2 hrs b s2a)
    w1.steps w2.steps p s2' hrel
  have hall := fun p s2' => matchAnyQuery_shift sc.origin sc.blockScopes st.publicKeys extKeys limits.maxSteps
    (fun q t => World.matchQueryAll w1 q t st limits ffi) (fun q t => World.matchQueryAll w2 q t st limits ffi)
    sc.check.queries.toList
    (fun q hq s1 s2 b s2a hrs => matchQueryAll_shift w1 w2 q _ st limits ffi (hslice q hq) s1 s2 hrs b s2a)
    w1.steps w2.steps p s2' hrel
  unfold World.evalCheck at h2 ⊢; dsimp only at h2 ⊢
  cases hkind : sc.check.kind <;> simp only [hkind] at h2 ⊢
  all_goals
    try rw [esM_map_run] at h2 ⊢
    cases ha2 : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys _ sc.check.queries.toList).run.run w2.steps with
    | mk ra2 s2' =>
        rw [ha2] at h2; cases ra2 with
        | error _ => cases h2
        | ok p =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
            obtain ⟨s1', ha1, hrel'⟩ : ∃ s1', _ ∧ StepRel limits.maxSteps s1' s2' := by
              first | exact hone p s2' ha2 | exact hall p s2' ha2
            rw [ha1]; exact ⟨{ w1 with steps := s1' }, rfl, rfl, hrel'⟩

theorem evalCheck_monotone (w : World) (sc : ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hcap : StepCapOk limits.maxSteps w.steps) (w' : World) (passed : Bool)
    (h : w.evalCheck sc st extKeys limits ffi = .ok (w', passed)) :
    w'.facts = w.facts ∧ StepRel limits.maxSteps w.steps w'.steps := by
  have hone := fun p s' => matchAnyQuery_monotone sc.origin sc.blockScopes st.publicKeys extKeys limits.maxSteps
    (fun q t => World.matchQueryOne w q t st limits ffi) sc.check.queries.toList
    (fun q t s b s' hs => matchQueryOne_monotone w q t st limits ffi s hs b s') w.steps p s' hcap
  have hall := fun p s' => matchAnyQuery_monotone sc.origin sc.blockScopes st.publicKeys extKeys limits.maxSteps
    (fun q t => World.matchQueryAll w q t st limits ffi) sc.check.queries.toList
    (fun q t s b s' hs => matchQueryAll_monotone w q t st limits ffi s hs b s') w.steps p s' hcap
  unfold World.evalCheck at h; dsimp only at h
  cases hkind : sc.check.kind <;> simp only [hkind] at h
  all_goals
    try rw [esM_map_run] at h
    cases ha : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys _ sc.check.queries.toList).run.run w.steps with
    | mk ra s' =>
        rw [ha] at h; cases ra with
        | error _ => cases h
        | ok p =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            first | exact ⟨rfl, hone p s' ha⟩ | exact ⟨rfl, hall p s' ha⟩

/-- **Theorem 4b (Scope Isolation for `evalPolicies`)**: if every policy query sees the same
    trusted slice in `w1` and `w2` and `StepRel limits.maxSteps w1.steps w2.steps`, then
    whenever `w2.evalPolicies` succeeds with `outcome`, `w1.evalPolicies` succeeds with the
    EXACT SAME `outcome` and preserves `StepRel`. -/
theorem evalPolicies_scope_isolation (w1 w2 : World) (policies : Array Policy)
    (st : SymbolTable) (authorizerScopes : Array Scope)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hslice : ∀ pol ∈ policies.toList, ∀ q ∈ pol.queries.toList,
      let t := resolveTrustedOrigins .authorizer q.scopes authorizerScopes st.publicKeys extKeys
      trustedSlice t w1.facts = trustedSlice t w2.facts)
    (hrel : StepRel limits.maxSteps w1.steps w2.steps)
    (w2' : World) (outcome : PolicyOutcome)
    (h2 : w2.evalPolicies policies st authorizerScopes extKeys limits ffi = .ok (w2', outcome)) :
    ∃ w1', w1.evalPolicies policies st authorizerScopes extKeys limits ffi = .ok (w1', outcome) ∧
      StepRel limits.maxSteps w1'.steps w2'.steps := by
  unfold World.evalPolicies at h2 ⊢; dsimp only at h2 ⊢
  suffices hloop : ∀ (idx : Nat) (ps : List Policy) (s1 s2 : UInt64) (out : PolicyOutcome) (s2' : UInt64),
      (∀ pol ∈ ps, ∀ q ∈ pol.queries.toList,
        let t := resolveTrustedOrigins .authorizer q.scopes authorizerScopes st.publicKeys extKeys
        trustedSlice t w1.facts = trustedSlice t w2.facts) →
      StepRel limits.maxSteps s1 s2 →
      (World.evalPolicies.loop w2 st authorizerScopes extKeys limits ffi idx ps).run.run s2 = (.ok out, s2') →
      ∃ s1', (World.evalPolicies.loop w1 st authorizerScopes extKeys limits ffi idx ps).run.run s1 = (.ok out, s1') ∧
        StepRel limits.maxSteps s1' s2' by
    cases ha2 : (World.evalPolicies.loop w2 st authorizerScopes extKeys limits ffi 0 policies.toList).run.run w2.steps with
    | mk ra2 s2' =>
        rw [ha2] at h2; cases ra2 with
        | error _ => cases h2
        | ok out =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
            obtain ⟨s1', ha1, hrel'⟩ := hloop 0 policies.toList w1.steps w2.steps out s2' hslice hrel ha2
            rw [ha1]; exact ⟨{ w1 with steps := s1' }, rfl, hrel'⟩
  intro idx ps
  induction ps generalizing idx with
  | nil =>
      intro s1 s2 out s2' _ hrs hl2
      simp only [World.evalPolicies.loop, esM_pure_run] at hl2 ⊢
      rcases Prod.mk.inj hl2 with ⟨ho, rfl⟩; cases ho; exact ⟨s1, rfl, hrs⟩
  | cons pol rest ih =>
      intro s1 s2 out s2' hps hrs hl2
      unfold World.evalPolicies.loop at hl2 ⊢
      obtain ⟨matched, s2a, hm2, hl2⟩ := esM_bind_elim _ _ s2 out s2' hl2
      obtain ⟨s1a, hm1, hrela⟩ := matchAnyQuery_shift .authorizer authorizerScopes st.publicKeys extKeys
        limits.maxSteps (fun q t => World.matchQueryOne w1 q t st limits ffi) _ pol.queries.toList
        (fun q hq s1 s2 b s2a hrs => matchQueryOne_shift w1 w2 q _ st limits ffi (hps pol (.head _) q hq) s1 s2 hrs b s2a)
        s1 s2 matched s2a hrs hm2
      rw [esM_bind_run, hm1]
      cases matched with
      | true =>
          simp only [↓reduceIte] at hl2 ⊢
          cases hpk : pol.kind <;>
            (simp only [hpk, esM_pure_run] at hl2 ⊢; rcases Prod.mk.inj hl2 with ⟨ho, rfl⟩; cases ho; exact ⟨s1a, rfl, hrela⟩)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hl2 ⊢
          exact ih (idx + 1) s1a s2a out s2' (fun p hp => hps p (.tail _ hp)) hrela hl2

/-- **Theorem 4c (Scope Isolation for `World.query`)**: if `w1` and `w2` agree on the query's
    trusted slice and `StepRel`, `World.query` returns the exact same matched facts. -/
theorem query_scope_isolation (w1 w2 : World) (q : Rule)
    (st : SymbolTable) (origin : Origin) (blockScopes : Array Scope)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hslice :
      let t := resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys extKeys
      trustedSlice t w1.facts = trustedSlice t w2.facts)
    (hrel : StepRel limits.maxSteps w1.steps w2.steps)
    (w2' : World) (res : Array Fact)
    (h2 : w2.query q st origin blockScopes extKeys limits ffi = .ok (w2', res)) :
    ∃ w1', w1.query q st origin blockScopes extKeys limits ffi = .ok (w1', res) ∧
      StepRel limits.maxSteps w1'.steps w2'.steps := by
  unfold World.query at h2 ⊢; dsimp only at h2 ⊢
  rw [computeCandidates_eq_of_trustedSlice_eq w1.facts w2.facts q.body _ hslice]
  split at h2
  · cases h2
  · rename_i facts steps' hact2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
    obtain ⟨ctrl, s2a, hf2, hpost⟩ := esM_bind_elim _ _ w2.steps facts steps' hact2
    have hshift : ∀ (f : Bindings → Array Origin → Array Fact → WorldM (MatchControl (Array Fact))),
        (∀ bind origs acc t1 t2 c t2', StepRel limits.maxSteps t1 t2 →
          (f bind origs acc).run.run t2 = (.ok c, t2') →
          ∃ t1', (f bind origs acc).run.run t1 = (.ok c, t1') ∧ StepRel limits.maxSteps t1' t2') →
        (foldBodyMatches (computeCandidates w2.facts q.body (resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys extKeys))
          #[] #[] limits.maxSteps #[] f).run.run w2.steps = (.ok ctrl, s2a) →
        ∃ s1a, (foldBodyMatches (computeCandidates w2.facts q.body (resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys extKeys))
          #[] #[] limits.maxSteps #[] f).run.run w1.steps = (.ok ctrl, s1a) ∧ StepRel limits.maxSteps s1a s2a :=
      fun f hf => foldBodyMatches_shift _ #[] #[] limits.maxSteps #[] f f w1.steps w2.steps hrel ctrl s2a hf
    obtain ⟨s1a, hf1, hrel'⟩ := hshift _
      (fun bind _ acc t1 t2 c t2' hrt hm2 => by
        obtain ⟨ok, ta2, he2, hm2⟩ := esM_bind_elim _ _ t2 c t2' hm2
        obtain ⟨ta1, he1, hrela⟩ :=
          evalRuleExpressions_shift q.expressions.toList bind st ffi limits.maxSteps t1 t2 hrt ok ta2 he2
        rw [esM_bind_run, he1]; dsimp only at hm2 ⊢
        cases ok with
        | false =>
            simp only [Bool.not_false, ↓reduceIte, esM_pure_run] at hm2 ⊢
            rcases Prod.mk.inj hm2 with ⟨hc, rfl⟩; cases hc; exact ⟨ta1, rfl, hrela⟩
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
            cases hinst : instantiateHead q.head bind with
            | error e => rw [hinst, esM_throw_bind] at hm2; cases hm2
            | ok headFact =>
                rw [hinst] at hm2; dsimp only at hm2 ⊢; rw [esM_pure_bind] at hm2 ⊢
                simp only [esM_pure_run] at hm2 ⊢
                rcases Prod.mk.inj hm2 with ⟨hc, rfl⟩; cases hc; exact ⟨ta1, rfl, hrela⟩)
      hf2
    cases ctrl <;>
      (simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨hf, rfl⟩; cases hf
       exact ⟨{ w1 with steps := s1a }, by rw [esM_bind_run, hf1]; rfl, hrel'⟩)

/-! ### 4. Fact-Set Permutation Invariance -/

/-- Two worlds contain the exact same set of tagged facts (ignoring array ordering/duplicates). -/
def WorldFactSetEq (w₁ w₂ : World) : Prop :=
  ∀ tf, tf ∈ w₁.facts.toList ↔ tf ∈ w₂.facts.toList

/-- Declarative body-matching relation over a precomputed candidate list. -/
inductive CandsMatchRel :
    List (Predicate × List TaggedFact) → Bindings → Array Origin → Bindings → Array Origin → Prop where
  | nil (b : Bindings) (o : Array Origin) :
      CandsMatchRel [] b o b o
  | cons {pred : Predicate} {predCands : List TaggedFact}
      {rest : List (Predicate × List TaggedFact)}
      {b b' bFin : Bindings} {o oFin : Array Origin} {tf : TaggedFact}
      (hmem : tf ∈ predCands)
      (hunify : unifyPredicate pred tf.fact.predicate b = some b')
      (hrest : CandsMatchRel rest b' (unionOrigins o tf.origins) bFin oFin) :
      CandsMatchRel ((pred, predCands) :: rest) b o bFin oFin

/-- Declarative body-matching relation depending on `facts` ONLY via `tf ∈ facts.toList`. -/
inductive BodyMatchRel (facts : Array TaggedFact) (trusted : TrustedOrigins) :
    List Predicate → Bindings → Array Origin → Bindings → Array Origin → Prop where
  | nil (b : Bindings) (o : Array Origin) :
      BodyMatchRel facts trusted [] b o b o
  | cons {pred : Predicate} {rest : List Predicate}
      {b b' bFin : Bindings} {o oFin : Array Origin} {tf : TaggedFact}
      (hmem : tf ∈ facts.toList)
      (hname : tf.fact.predicate.name = pred.name)
      (hsize : tf.fact.predicate.terms.size = pred.terms.size)
      (htrust : trusted.trusts tf.origins = true)
      (hunify : unifyPredicate pred tf.fact.predicate b = some b')
      (hrest : BodyMatchRel facts trusted rest b' (unionOrigins o tf.origins) bFin oFin) :
      BodyMatchRel facts trusted (pred :: rest) b o bFin oFin

theorem candsMatchRel_computeCandidates_iff (facts : Array TaggedFact) (trusted : TrustedOrigins)
    (body : List Predicate) (b : Bindings) (o : Array Origin) (bFin : Bindings) (oFin : Array Origin) :
    CandsMatchRel (computeCandidates facts body.toArray trusted) b o bFin oFin ↔
    BodyMatchRel facts trusted body b o bFin oFin := by
  induction body generalizing b o with
  | nil =>
      constructor
      · intro h; cases h; exact .nil _ _
      · intro h; cases h; exact .nil _ _
  | cons pred rest ih =>
      have hcc : computeCandidates facts (pred :: rest).toArray trusted =
          (pred, facts.toList.filter fun tf =>
            tf.fact.predicate.name == pred.name &&
            tf.fact.predicate.terms.size == pred.terms.size &&
            trusted.trusts tf.origins) ::
          computeCandidates facts rest.toArray trusted := rfl
      rw [hcc]
      constructor
      · intro h
        cases h with
        | cons hmem hunify hrest =>
            simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hmem
            exact .cons hmem.1 hmem.2.1.1 hmem.2.1.2 hmem.2.2 hunify ((ih _ _).mp hrest)
      · intro h
        cases h with
        | cons hmem hname hsize htrust hunify hrest =>
            refine .cons ?_ hunify ((ih _ _).mpr hrest)
            simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq]
            exact ⟨hmem, ⟨hname, hsize⟩, htrust⟩

theorem bodyMatchRel_congr_factSet {w₁ w₂ : World} (hset : WorldFactSetEq w₁ w₂)
    (trusted : TrustedOrigins) (body : List Predicate) (b : Bindings) (o : Array Origin) (bFin : Bindings) (oFin : Array Origin) :
    BodyMatchRel w₁.facts trusted body b o bFin oFin ↔
    BodyMatchRel w₂.facts trusted body b o bFin oFin := by
  have hdir : ∀ {f₁ f₂ : Array TaggedFact}, (∀ tf, tf ∈ f₁.toList → tf ∈ f₂.toList) →
      BodyMatchRel f₁ trusted body b o bFin oFin → BodyMatchRel f₂ trusted body b o bFin oFin := by
    intro f₁ f₂ hsub h
    induction h with
    | nil b o => exact .nil b o
    | cons hmem hname hsize htrust hunify _ ih =>
        exact .cons (hsub _ hmem) hname hsize htrust hunify ih
  exact ⟨hdir (fun tf h => (hset tf).mp h), hdir (fun tf h => (hset tf).mpr h)⟩

/-- From any two `StepCapOk` step counters, `evalRuleExpressions` returns the same boolean
    whenever both executions succeed. -/
theorem evalRuleExpressions_step_eq (exprs : List Expression) (bindings : Bindings)
    (st : SymbolTable) (ffi : FfiTable) (maxSteps : Option UInt64)
    (s₁ s₂ s₁' s₂' : UInt64) (b₁ b₂ : Bool)
    (hc₁ : StepCapOk maxSteps s₁) (hc₂ : StepCapOk maxSteps s₂)
    (h₁ : (evalRuleExpressions exprs bindings st ffi maxSteps).run.run s₁ = (.ok b₁, s₁'))
    (h₂ : (evalRuleExpressions exprs bindings st ffi maxSteps).run.run s₂ = (.ok b₂, s₂')) :
    b₁ = b₂ := by
  rcases StepCapOk.total hc₁ hc₂ with hrel | hrel
  · obtain ⟨_, h₁', _⟩ := evalRuleExpressions_shift exprs bindings st ffi maxSteps s₁ s₂ hrel b₂ s₂' h₂
    rw [h₁] at h₁'
    exact Except.ok.inj (Prod.mk.inj h₁').1
  · obtain ⟨_, h₂', _⟩ := evalRuleExpressions_shift exprs bindings st ffi maxSteps s₂ s₁ hrel b₁ s₁' h₁
    rw [h₂] at h₂'
    exact (Except.ok.inj (Prod.mk.inj h₂').1).symm

/-- Soundness and completeness characterization of `foldBodyMatches` with respect to
    `CandsMatchRel`, handling short-circuiting `.stop` and step-limit monotonicity. -/
private theorem foldBodyMatches_onMatch_rel {α : Type}
    (cands : List (Predicate × List TaggedFact))
    (bindings : Bindings) (premiseOrigins : Array Origin)
    (maxSteps : Option UInt64) (acc : α)
    (onMatch : Bindings → Array Origin → α → WorldM (MatchControl α))
    (s : UInt64) (hcap : StepCapOk maxSteps s)
    (ctrl : MatchControl α) (s' : UInt64)
    (Q : Bindings → Array Origin → Prop)
    (hQ : ∀ b o, CandsMatchRel cands bindings premiseOrigins b o → Q b o)
    (P : α → Prop) (Ext : α → α → Prop)
    (Done : Bindings → Array Origin → α → Prop)
    (Stop : Bindings → Array Origin → α → Prop)
    (hExt_refl : ∀ a, Ext a a)
    (hExt_trans : ∀ a b c, Ext a b → Ext b c → Ext a c)
    (hDone_mono : ∀ b o a a', Done b o a → Ext a a' → Done b o a')
    (hon_cont : ∀ b o a t a' t', Q b o → StepCapOk maxSteps t → P a →
      (onMatch b o a).run.run t = (.ok (.cont a'), t') →
      StepRel maxSteps t t' ∧ P a' ∧ Ext a a' ∧ Done b o a')
    (hon_stop : ∀ b o a t a' t', Q b o → StepCapOk maxSteps t → P a →
      (onMatch b o a).run.run t = (.ok (.stop a'), t') →
      StepRel maxSteps t t' ∧ Stop b o a')
    (hacc : P acc)
    (hfb : (foldBodyMatches cands bindings premiseOrigins maxSteps acc onMatch).run.run s = (.ok ctrl, s')) :
    StepRel maxSteps s s' ∧
    match ctrl with
    | .stop final => ∃ b o, CandsMatchRel cands bindings premiseOrigins b o ∧ Stop b o final
    | .cont final => P final ∧ Ext acc final ∧
        ∀ b o, CandsMatchRel cands bindings premiseOrigins b o → Done b o final := by
  induction cands generalizing bindings premiseOrigins acc s ctrl s' with
  | nil =>
      unfold foldBodyMatches at hfb
      have hq0 := hQ bindings premiseOrigins (.nil _ _)
      cases ctrl with
      | cont final =>
          obtain ⟨hr, hp, hext, hd⟩ := hon_cont bindings premiseOrigins acc s final s' hq0 hcap hacc hfb
          refine ⟨hr, hp, hext, fun b o hm => ?_⟩
          cases hm; exact hd
      | stop final =>
          obtain ⟨hr, hst⟩ := hon_stop bindings premiseOrigins acc s final s' hq0 hcap hacc hfb
          exact ⟨hr, bindings, premiseOrigins, .nil _ _, hst⟩
  | cons pair rest ih =>
      rcases pair with ⟨pred, predCands⟩
      unfold foldBodyMatches at hfb
      suffices htry : ∀ (cs : List TaggedFact) (cur : α) (s0 : UInt64) (c : MatchControl α) (s1 : UInt64),
          (∀ tf ∈ cs, tf ∈ predCands) →
          StepCapOk maxSteps s0 → P cur →
          (foldBodyMatches.tryCands bindings premiseOrigins maxSteps onMatch pred rest cs cur).run.run s0 = (.ok c, s1) →
          StepRel maxSteps s0 s1 ∧
          match c with
          | .stop final => ∃ b o, CandsMatchRel ((pred, predCands) :: rest) bindings premiseOrigins b o ∧ Stop b o final
          | .cont final => P final ∧ Ext cur final ∧
              ∀ tf ∈ cs, ∀ b' b o, unifyPredicate pred tf.fact.predicate bindings = some b' →
                CandsMatchRel rest b' (unionOrigins premiseOrigins tf.origins) b o → Done b o final by
        have hres := htry predCands acc s ctrl s' (fun _ h => h) hcap hacc hfb
        refine ⟨hres.1, ?_⟩
        cases ctrl with
        | stop final => exact hres.2
        | cont final =>
            refine ⟨hres.2.1, hres.2.2.1, fun b o hm => ?_⟩
            cases hm with
            | cons hmem hunify hrest => exact hres.2.2.2 _ hmem _ b o hunify hrest
      intro cs
      induction cs with
      | nil =>
          intro cur s0 c s1 _ hcap0 hcur hcs
          simp only [foldBodyMatches.tryCands, esM_pure_run] at hcs
          rcases Prod.mk.inj hcs with ⟨hc, rfl⟩; cases hc
          exact ⟨hcap0, hcur, hExt_refl cur, fun _ hmem => by cases hmem⟩
      | cons tf more ihcs =>
          intro cur s0 c s1 hsub hcap0 hcur hcs
          unfold foldBodyMatches.tryCands at hcs
          obtain ⟨_, sa, htk, hcs⟩ := esM_bind_elim _ _ s0 c s1 hcs
          have h1 := tickWorldStep_monotone maxSteps s0 sa hcap0 htk
          have hcapa := StepRel.capRight h1
          have htfMem : tf ∈ predCands := hsub tf (List.mem_cons_self ..)
          have hmoreSub : ∀ t ∈ more, t ∈ predCands := fun t ht => hsub t (List.mem_cons_of_mem _ ht)
          cases hu : unifyPredicate pred tf.fact.predicate bindings with
          | none =>
              rw [hu] at hcs
              obtain ⟨h2, hpost⟩ := ihcs cur sa c s1 hmoreSub hcapa hcur hcs
              refine ⟨StepRel.trans h1 h2, ?_⟩
              cases c with
              | stop final => exact hpost
              | cont final =>
                  refine ⟨hpost.1, hpost.2.1, fun t ht b' b o hun hr => ?_⟩
                  rcases List.mem_cons.mp ht with rfl | htm
                  · rw [hu] at hun; cases hun
                  · exact hpost.2.2 t htm b' b o hun hr
          | some bindings' =>
              rw [hu] at hcs
              obtain ⟨csub, sb, hrec, hcs⟩ := esM_bind_elim _ _ sa c s1 hcs
              have hQsub : ∀ b o, CandsMatchRel rest bindings' (unionOrigins premiseOrigins tf.origins) b o → Q b o :=
                fun b o hr => hQ b o (.cons htfMem hu hr)
              obtain ⟨hsubRel, hsubPost⟩ := ih bindings' (unionOrigins premiseOrigins tf.origins) cur sa hcapa csub sb
                hQsub hcur hrec
              cases csub with
              | stop final =>
                  simp only [esM_pure_run] at hcs
                  rcases Prod.mk.inj hcs with ⟨hc, rfl⟩; cases hc
                  obtain ⟨b, o, hr, hst⟩ := hsubPost
                  exact ⟨StepRel.trans h1 hsubRel, b, o, .cons htfMem hu hr, hst⟩
              | cont next =>
                  obtain ⟨hnextP, hnextExt, hnextDone⟩ := hsubPost
                  obtain ⟨hrestRel, hrestPost⟩ := ihcs next sb c s1 hmoreSub (StepRel.capRight hsubRel) hnextP hcs
                  refine ⟨StepRel.trans h1 (StepRel.trans hsubRel hrestRel), ?_⟩
                  cases c with
                  | stop final => exact hrestPost
                  | cont final =>
                      refine ⟨hrestPost.1, hExt_trans cur next final hnextExt hrestPost.2.1,
                        fun t ht b' b o hun hr => ?_⟩
                      rcases List.mem_cons.mp ht with rfl | htm
                      · rw [hu] at hun; cases hun
                        exact hDone_mono b o next final (hnextDone b o hr) hrestPost.2.1
                      · exact hrestPost.2.2 t htm b' b o hun hr

/-- Existential soundness-and-completeness characterization of `matchQueryOne`. -/
theorem matchQueryOne_iff (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (s : UInt64) (hcap : StepCapOk limits.maxSteps s) (b : Bool) (s' : UInt64)
    (h : (w.matchQueryOne q trusted st limits ffi).run.run s = (.ok b, s')) :
    b = true ↔
      ∃ binds origs, BodyMatchRel w.facts trusted q.body.toList #[] #[] binds origs ∧
        ∃ t t', StepCapOk limits.maxSteps t ∧
          (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok true, t') := by
  unfold World.matchQueryOne at h
  obtain ⟨ctrl, sa, hf, hpost⟩ := esM_bind_elim _ _ s b s' h
  have hrel := foldBodyMatches_onMatch_rel
    (computeCandidates w.facts q.body trusted) #[] #[] limits.maxSteps false _ s hcap ctrl sa
    (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ => True) (fun a a' => a = false → a' = false)
    (fun binds _ _ => ∃ t t', StepCapOk limits.maxSteps t ∧
      (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok false, t'))
    (fun binds _ a => a = true ∧ ∃ t t', StepCapOk limits.maxSteps t ∧
      (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok true, t'))
    (fun _ h => h) (fun _ _ _ h1 h2 h => h2 (h1 h)) (fun _ _ _ _ h _ => h)
    (fun binds origs a t a' t' _ ht _ hm => by
      obtain ⟨ok, ta, he, hm⟩ := esM_bind_elim _ _ t (MatchControl.cont a') t' hm
      have hmono := evalRuleExpressions_monotone q.expressions.toList binds st ffi limits.maxSteps t ht ok ta he
      cases ok with
      | true => simp only [↓reduceIte, esM_pure_run] at hm; cases hm
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, esM_pure_run] at hm
          rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc
          exact ⟨hmono, trivial, fun _ => rfl, t, ta, ht, he⟩)
    (fun binds origs a t a' t' _ ht _ hm => by
      obtain ⟨ok, ta, he, hm⟩ := esM_bind_elim _ _ t (MatchControl.stop a') t' hm
      have hmono := evalRuleExpressions_monotone q.expressions.toList binds st ffi limits.maxSteps t ht ok ta he
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, esM_pure_run] at hm; cases hm
      | true =>
          simp only [↓reduceIte, esM_pure_run] at hm
          rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc
          exact ⟨hmono, rfl, t, ta, ht, he⟩)
    trivial hf
  have hciff := candsMatchRel_computeCandidates_iff w.facts trusted q.body.toList #[] #[]
  cases ctrl with
  | stop final =>
      simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨hb, rfl⟩
      have hb' : final = b := Except.ok.inj hb
      obtain ⟨binds, origs, hcm, hfin, ht⟩ := hrel.2
      have hbt : b = true := hb'.symm.trans hfin
      exact ⟨fun _ => ⟨binds, origs, (hciff _ _).mp hcm, ht⟩, fun _ => hbt⟩
  | cont final =>
      simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨hb, rfl⟩
      have hb' : final = b := Except.ok.inj hb
      obtain ⟨_, hext, hdone⟩ := hrel.2
      have hfalse : b = false := hb'.symm.trans (hext rfl)
      subst hfalse
      constructor
      · intro htf; cases htf
      · rintro ⟨binds, origs, hbm, t1, t1', hc1, he1⟩
        obtain ⟨t2, t2', hc2, he2⟩ := hdone binds origs ((hciff _ _).mpr hbm)
        have heq := evalRuleExpressions_step_eq q.expressions.toList binds st ffi limits.maxSteps
          t1 t2 t1' t2' true false hc1 hc2 he1 he2
        cases heq

/-- Universal soundness-and-completeness characterization of `matchQueryAll`. -/
theorem matchQueryAll_iff (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (s : UInt64) (hcap : StepCapOk limits.maxSteps s) (b : Bool) (s' : UInt64)
    (h : (w.matchQueryAll q trusted st limits ffi).run.run s = (.ok b, s')) :
    b = true ↔
      (∃ binds origs, BodyMatchRel w.facts trusted q.body.toList #[] #[] binds origs) ∧
      (∀ binds origs, BodyMatchRel w.facts trusted q.body.toList #[] #[] binds origs →
        ∃ t t', StepCapOk limits.maxSteps t ∧
          (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok true, t')) := by
  unfold World.matchQueryAll at h
  obtain ⟨ctrl, sa, hf, hpost⟩ := esM_bind_elim _ _ s b s' h
  have hciff := candsMatchRel_computeCandidates_iff w.facts trusted q.body.toList #[] #[]
  have hrel := foldBodyMatches_onMatch_rel
    (computeCandidates w.facts q.body trusted) #[] #[] limits.maxSteps (false, true) _ s hcap ctrl sa
    (fun binds origs => BodyMatchRel w.facts trusted q.body.toList #[] #[] binds origs)
    (fun binds origs hcm => (hciff binds origs).mp hcm)
    (fun p => p.2 = true ∧ (p.1 = true → ∃ binds origs, BodyMatchRel w.facts trusted q.body.toList #[] #[] binds origs))
    (fun p p' => p.1 = true → p'.1 = true)
    (fun binds _ p => p.1 = true ∧ ∃ t t', StepCapOk limits.maxSteps t ∧
      (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok true, t'))
    (fun binds _ p => p = (true, false) ∧ ∃ t t', StepCapOk limits.maxSteps t ∧
      (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok false, t'))
    (fun _ h => h) (fun _ _ _ h1 h2 h => h2 (h1 h)) (fun _ _ _ _ h hext => ⟨hext h.1, h.2⟩)
    (fun binds origs a t a' t' hbm ht _ hm => by
      obtain ⟨ok, ta, he, hm⟩ := esM_bind_elim _ _ t (MatchControl.cont a') t' hm
      have hmono := evalRuleExpressions_monotone q.expressions.toList binds st ffi limits.maxSteps t ht ok ta he
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, esM_pure_run] at hm; cases hm
      | true =>
          simp only [↓reduceIte, esM_pure_run] at hm
          rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc
          exact ⟨hmono, ⟨rfl, fun _ => ⟨binds, origs, hbm⟩⟩, fun _ => rfl, rfl, t, ta, ht, he⟩)
    (fun binds origs a t a' t' _ ht _ hm => by
      obtain ⟨ok, ta, he, hm⟩ := esM_bind_elim _ _ t (MatchControl.stop a') t' hm
      have hmono := evalRuleExpressions_monotone q.expressions.toList binds st ffi limits.maxSteps t ht ok ta he
      cases ok with
      | true => simp only [↓reduceIte, esM_pure_run] at hm; cases hm
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, esM_pure_run] at hm
          rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc
          exact ⟨hmono, rfl, t, ta, ht, he⟩)
    ⟨rfl, fun h => by cases h⟩ hf
  cases ctrl with
  | stop p =>
      rcases p with ⟨saw, ok⟩
      simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨hb, rfl⟩
      have hb' : (saw && ok) = b := Except.ok.inj hb
      obtain ⟨binds, origs, hcm, hp, t1, t1', hc1, he1⟩ := hrel.2
      cases hp
      have hbf : b = false := hb'.symm
      subst hbf
      constructor
      · intro hf'; cases hf'
      · rintro ⟨_, hall⟩
        obtain ⟨t2, t2', hc2, he2⟩ := hall binds origs ((hciff binds origs).mp hcm)
        have heq := evalRuleExpressions_step_eq q.expressions.toList binds st ffi limits.maxSteps
          t1 t2 t1' t2' false true hc1 hc2 he1 he2
        cases heq
  | cont p =>
      rcases p with ⟨saw, ok⟩
      simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨hb, rfl⟩
      have hb' : (saw && ok) = b := Except.ok.inj hb
      obtain ⟨⟨hok, hex⟩, _, hdone⟩ := hrel.2
      subst hok
      have hsb : b = saw := by simpa using hb'.symm
      subst hsb
      cases b with
      | true =>
          exact ⟨fun _ => ⟨hex rfl, fun binds origs hbm => (hdone binds origs ((hciff binds origs).mpr hbm)).2⟩,
            fun _ => rfl⟩
      | false =>
          constructor
          · intro hf'; cases hf'
          · rintro ⟨⟨binds, origs, hbm⟩, _⟩
            have := (hdone binds origs ((hciff binds origs).mpr hbm)).1
            cases this

/-- **Fact-set permutation invariance for `matchQueryOne`.** -/
theorem matchQueryOne_factSet_eq {w₁ w₂ : World} (hset : WorldFactSetEq w₁ w₂)
    (q : Rule) (trusted : TrustedOrigins) (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (s₁ s₂ s₁' s₂' : UInt64) (b₁ b₂ : Bool)
    (hc₁ : StepCapOk limits.maxSteps s₁) (hc₂ : StepCapOk limits.maxSteps s₂)
    (h₁ : (w₁.matchQueryOne q trusted st limits ffi).run.run s₁ = (.ok b₁, s₁'))
    (h₂ : (w₂.matchQueryOne q trusted st limits ffi).run.run s₂ = (.ok b₂, s₂')) :
    b₁ = b₂ := by
  have hi₁ := matchQueryOne_iff w₁ q trusted st limits ffi s₁ hc₁ b₁ s₁' h₁
  have hi₂ := matchQueryOne_iff w₂ q trusted st limits ffi s₂ hc₂ b₂ s₂' h₂
  apply Bool.eq_iff_iff.mpr
  rw [hi₁, hi₂]
  constructor
  · rintro ⟨binds, origs, hbm, ht⟩
    exact ⟨binds, origs, (bodyMatchRel_congr_factSet hset trusted q.body.toList #[] #[] binds origs).mp hbm, ht⟩
  · rintro ⟨binds, origs, hbm, ht⟩
    exact ⟨binds, origs, (bodyMatchRel_congr_factSet hset trusted q.body.toList #[] #[] binds origs).mpr hbm, ht⟩

/-- **Fact-set permutation invariance for `matchQueryAll`.** -/
theorem matchQueryAll_factSet_eq {w₁ w₂ : World} (hset : WorldFactSetEq w₁ w₂)
    (q : Rule) (trusted : TrustedOrigins) (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (s₁ s₂ s₁' s₂' : UInt64) (b₁ b₂ : Bool)
    (hc₁ : StepCapOk limits.maxSteps s₁) (hc₂ : StepCapOk limits.maxSteps s₂)
    (h₁ : (w₁.matchQueryAll q trusted st limits ffi).run.run s₁ = (.ok b₁, s₁'))
    (h₂ : (w₂.matchQueryAll q trusted st limits ffi).run.run s₂ = (.ok b₂, s₂')) :
    b₁ = b₂ := by
  have hi₁ := matchQueryAll_iff w₁ q trusted st limits ffi s₁ hc₁ b₁ s₁' h₁
  have hi₂ := matchQueryAll_iff w₂ q trusted st limits ffi s₂ hc₂ b₂ s₂' h₂
  apply Bool.eq_iff_iff.mpr
  rw [hi₁, hi₂]
  constructor
  · rintro ⟨⟨binds, origs, hbm⟩, hall⟩
    exact ⟨⟨binds, origs, (bodyMatchRel_congr_factSet hset trusted q.body.toList #[] #[] binds origs).mp hbm⟩,
      fun b' o' hb' => hall b' o' ((bodyMatchRel_congr_factSet hset trusted q.body.toList #[] #[] b' o').mpr hb')⟩
  · rintro ⟨⟨binds, origs, hbm⟩, hall⟩
    exact ⟨⟨binds, origs, (bodyMatchRel_congr_factSet hset trusted q.body.toList #[] #[] binds origs).mpr hbm⟩,
      fun b' o' hb' => hall b' o' ((bodyMatchRel_congr_factSet hset trusted q.body.toList #[] #[] b' o').mp hb')⟩

private theorem matchAnyQuery_factSet_eq (origin : Origin) (blockScopes : Array Scope)
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey))
    (maxSteps : Option UInt64) (m₁ m₂ : Rule → TrustedOrigins → WorldM Bool) (qs : List Rule)
    (hmono₁ : ∀ q t s b s', StepCapOk maxSteps s → (m₁ q t).run.run s = (.ok b, s') → StepRel maxSteps s s')
    (hmono₂ : ∀ q t s b s', StepCapOk maxSteps s → (m₂ q t).run.run s = (.ok b, s') → StepRel maxSteps s s')
    (heq : ∀ q ∈ qs, ∀ t s₁ s₂ s₁' s₂' b₁ b₂,
      StepCapOk maxSteps s₁ → StepCapOk maxSteps s₂ →
      (m₁ q t).run.run s₁ = (.ok b₁, s₁') → (m₂ q t).run.run s₂ = (.ok b₂, s₂') → b₁ = b₂)
    (s₁ s₂ s₁' s₂' : UInt64) (b₁ b₂ : Bool)
    (hc₁ : StepCapOk maxSteps s₁) (hc₂ : StepCapOk maxSteps s₂)
    (h₁ : (World.matchAnyQuery origin blockScopes pkTable extKeys m₁ qs).run.run s₁ = (.ok b₁, s₁'))
    (h₂ : (World.matchAnyQuery origin blockScopes pkTable extKeys m₂ qs).run.run s₂ = (.ok b₂, s₂')) :
    b₁ = b₂ := by
  induction qs generalizing s₁ s₂ with
  | nil =>
      simp only [World.matchAnyQuery, esM_pure_run] at h₁ h₂
      have hb₁ := Except.ok.inj (Prod.mk.inj h₁).1
      have hb₂ := Except.ok.inj (Prod.mk.inj h₂).1
      rw [← hb₁, ← hb₂]
  | cons q rest ih =>
      unfold World.matchAnyQuery at h₁ h₂
      obtain ⟨m1, s1a, hm1, h₁⟩ := esM_bind_elim _ _ s₁ b₁ s₁' h₁
      obtain ⟨m2, s2a, hm2, h₂⟩ := esM_bind_elim _ _ s₂ b₂ s₂' h₂
      have hr₁ := hmono₁ q _ s₁ m1 s1a hc₁ hm1
      have hr₂ := hmono₂ q _ s₂ m2 s2a hc₂ hm2
      have hmeq : m1 = m2 := heq q (.head _) _ s₁ s₂ s1a s2a m1 m2 hc₁ hc₂ hm1 hm2
      subst hmeq
      cases m1 with
      | true =>
          simp only [↓reduceIte, esM_pure_run] at h₁ h₂
          have hb₁ := Except.ok.inj (Prod.mk.inj h₁).1
          have hb₂ := Except.ok.inj (Prod.mk.inj h₂).1
          rw [← hb₁, ← hb₂]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
          exact ih (fun q' hq' => heq q' (.tail _ hq')) s1a s2a (StepRel.capRight hr₁) (StepRel.capRight hr₂) h₁ h₂

/-- **Fact-set permutation invariance for `World.evalCheck`.** -/
theorem evalCheck_factSet_eq {w₁ w₂ : World} (hset : WorldFactSetEq w₁ w₂) (sc : ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hc₁ : StepCapOk limits.maxSteps w₁.steps) (hc₂ : StepCapOk limits.maxSteps w₂.steps)
    (w₁' w₂' : World) (passed₁ passed₂ : Bool)
    (h₁ : w₁.evalCheck sc st extKeys limits ffi = .ok (w₁', passed₁))
    (h₂ : w₂.evalCheck sc st extKeys limits ffi = .ok (w₂', passed₂)) :
    passed₁ = passed₂ := by
  have hone := fun s1' s2' b1 b2 => matchAnyQuery_factSet_eq sc.origin sc.blockScopes st.publicKeys extKeys
    limits.maxSteps (fun q t => w₁.matchQueryOne q t st limits ffi) (fun q t => w₂.matchQueryOne q t st limits ffi)
    sc.check.queries.toList
    (fun q t s b s' hs => matchQueryOne_monotone w₁ q t st limits ffi s hs b s')
    (fun q t s b s' hs => matchQueryOne_monotone w₂ q t st limits ffi s hs b s')
    (fun q _ t s1 s2 s1a s2a b1 b2 c1 c2 => matchQueryOne_factSet_eq hset q t st limits ffi s1 s2 s1a s2a b1 b2 c1 c2)
    w₁.steps w₂.steps s1' s2' b1 b2 hc₁ hc₂
  have hall := fun s1' s2' b1 b2 => matchAnyQuery_factSet_eq sc.origin sc.blockScopes st.publicKeys extKeys
    limits.maxSteps (fun q t => w₁.matchQueryAll q t st limits ffi) (fun q t => w₂.matchQueryAll q t st limits ffi)
    sc.check.queries.toList
    (fun q t s b s' hs => matchQueryAll_monotone w₁ q t st limits ffi s hs b s')
    (fun q t s b s' hs => matchQueryAll_monotone w₂ q t st limits ffi s hs b s')
    (fun q _ t s1 s2 s1a s2a b1 b2 c1 c2 => matchQueryAll_factSet_eq hset q t st limits ffi s1 s2 s1a s2a b1 b2 c1 c2)
    w₁.steps w₂.steps s1' s2' b1 b2 hc₁ hc₂
  unfold World.evalCheck at h₁ h₂; dsimp only at h₁ h₂
  cases hkind : sc.check.kind <;> simp only [hkind] at h₁ h₂
  all_goals
    try rw [esM_map_run] at h₁ h₂
    cases ha₁ : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys _ sc.check.queries.toList).run.run w₁.steps with
    | mk ra₁ s₁' =>
      cases ha₂ : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys _ sc.check.queries.toList).run.run w₂.steps with
      | mk ra₂ s₂' =>
          rw [ha₁] at h₁; rw [ha₂] at h₂
          cases ra₁ with
          | error _ => cases h₁
          | ok b₁ =>
            cases ra₂ with
            | error _ => cases h₂
            | ok b₂ =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at h₁ h₂
                have hb : b₁ = b₂ := by first | exact hone s₁' s₂' b₁ b₂ ha₁ ha₂ | exact hall s₁' s₂' b₁ b₂ ha₁ ha₂
                rw [← h₁.2, ← h₂.2, hb]

/-- **Fact-set permutation invariance for `World.evalChecks`.** -/
theorem evalChecks_factSet_eq {w₁ w₂ : World} (hset : WorldFactSetEq w₁ w₂) (checks : Array ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hc₁ : StepCapOk limits.maxSteps w₁.steps) (hc₂ : StepCapOk limits.maxSteps w₂.steps)
    (w₁' w₂' : World) (failed₁ failed₂ : Array (Origin × Nat))
    (h₁ : w₁.evalChecks checks st extKeys limits ffi = .ok (w₁', failed₁))
    (h₂ : w₂.evalChecks checks st extKeys limits ffi = .ok (w₂', failed₂)) :
    failed₁ = failed₂ := by
  unfold World.evalChecks at h₁ h₂
  rw [← Array.foldlM_toList] at h₁ h₂
  suffices hfold : ∀ (cs : List ScopedCheck) (a₁ a₂ : World) (f : Array (Origin × Nat))
      (o₁ o₂ : World × Array (Origin × Nat)),
      WorldFactSetEq a₁ a₂ → StepCapOk limits.maxSteps a₁.steps → StepCapOk limits.maxSteps a₂.steps →
      cs.foldlM (init := (a₁, f)) (fun (cw, fl) sc => do
        let (nw, p) ← cw.evalCheck sc st extKeys limits ffi
        .ok (nw, if p then fl else fl.push (sc.origin, sc.checkIndex))) = .ok o₁ →
      cs.foldlM (init := (a₂, f)) (fun (cw, fl) sc => do
        let (nw, p) ← cw.evalCheck sc st extKeys limits ffi
        .ok (nw, if p then fl else fl.push (sc.origin, sc.checkIndex))) = .ok o₂ →
      o₁.2 = o₂.2 from
    hfold checks.toList w₁ w₂ #[] (w₁', failed₁) (w₂', failed₂) hset hc₁ hc₂ h₁ h₂
  intro cs
  induction cs with
  | nil =>
      intro _ _ _ o₁ o₂ _ _ _ h1 h2
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h1 h2
      rw [← h1, ← h2]
  | cons sc rest ih =>
      intro a₁ a₂ f o₁ o₂ hs c1 c2 h1 h2
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at h1 h2
      cases hk1 : a₁.evalCheck sc st extKeys limits ffi with
      | error _ => rw [hk1] at h1; cases h1
      | ok r1 =>
        cases hk2 : a₂.evalCheck sc st extKeys limits ffi with
        | error _ => rw [hk2] at h2; cases h2
        | ok r2 =>
            rw [hk1] at h1; rw [hk2] at h2
            rcases r1 with ⟨n1, p1⟩; rcases r2 with ⟨n2, p2⟩
            have hp : p1 = p2 := evalCheck_factSet_eq hs sc st extKeys limits ffi c1 c2 n1 n2 p1 p2 hk1 hk2
            subst hp
            obtain ⟨hf1, hm1⟩ := evalCheck_monotone a₁ sc st extKeys limits ffi c1 n1 p1 hk1
            obtain ⟨hf2, hm2⟩ := evalCheck_monotone a₂ sc st extKeys limits ffi c2 n2 p1 hk2
            have hs' : WorldFactSetEq n1 n2 := fun tf => by rw [hf1, hf2]; exact hs tf
            exact ih n1 n2 _ o₁ o₂ hs' (StepRel.capRight hm1) (StepRel.capRight hm2) h1 h2

/-- **Fact-set permutation invariance for `World.evalPolicies`.** -/
theorem evalPolicies_factSet_eq {w₁ w₂ : World} (hset : WorldFactSetEq w₁ w₂) (policies : Array Policy)
    (st : SymbolTable) (authorizerScopes : Array Scope) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hc₁ : StepCapOk limits.maxSteps w₁.steps) (hc₂ : StepCapOk limits.maxSteps w₂.steps)
    (w₁' w₂' : World) (outcome₁ outcome₂ : PolicyOutcome)
    (h₁ : w₁.evalPolicies policies st authorizerScopes extKeys limits ffi = .ok (w₁', outcome₁))
    (h₂ : w₂.evalPolicies policies st authorizerScopes extKeys limits ffi = .ok (w₂', outcome₂)) :
    outcome₁ = outcome₂ := by
  unfold World.evalPolicies at h₁ h₂; dsimp only at h₁ h₂
  suffices hloop : ∀ (idx : Nat) (ps : List Policy) (s₁ s₂ s₁' s₂' : UInt64) (o₁ o₂ : PolicyOutcome),
      StepCapOk limits.maxSteps s₁ → StepCapOk limits.maxSteps s₂ →
      (World.evalPolicies.loop w₁ st authorizerScopes extKeys limits ffi idx ps).run.run s₁ = (.ok o₁, s₁') →
      (World.evalPolicies.loop w₂ st authorizerScopes extKeys limits ffi idx ps).run.run s₂ = (.ok o₂, s₂') →
      o₁ = o₂ by
    cases ha₁ : (World.evalPolicies.loop w₁ st authorizerScopes extKeys limits ffi 0 policies.toList).run.run w₁.steps with
    | mk r1 s1' =>
      cases ha₂ : (World.evalPolicies.loop w₂ st authorizerScopes extKeys limits ffi 0 policies.toList).run.run w₂.steps with
      | mk r2 s2' =>
          rw [ha₁] at h₁; rw [ha₂] at h₂
          cases r1 with
          | error _ => cases h₁
          | ok o1 =>
            cases r2 with
            | error _ => cases h₂
            | ok o2 =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at h₁ h₂
                rw [← h₁.2, ← h₂.2]
                exact hloop 0 policies.toList w₁.steps w₂.steps s1' s2' o1 o2 hc₁ hc₂ ha₁ ha₂
  intro idx ps
  induction ps generalizing idx with
  | nil =>
      intro _ _ _ _ o₁ o₂ _ _ hl1 hl2
      simp only [World.evalPolicies.loop, esM_pure_run] at hl1 hl2
      rw [← Except.ok.inj (Prod.mk.inj hl1).1, ← Except.ok.inj (Prod.mk.inj hl2).1]
  | cons pol rest ih =>
      intro s₁ s₂ s₁' s₂' o₁ o₂ c1 c2 hl1 hl2
      unfold World.evalPolicies.loop at hl1 hl2
      obtain ⟨m1, s1a, hm1, hl1⟩ := esM_bind_elim _ _ s₁ o₁ s₁' hl1
      obtain ⟨m2, s2a, hm2, hl2⟩ := esM_bind_elim _ _ s₂ o₂ s₂' hl2
      have hr₁ := matchAnyQuery_monotone .authorizer authorizerScopes st.publicKeys extKeys limits.maxSteps
        (fun q t => w₁.matchQueryOne q t st limits ffi) pol.queries.toList
        (fun q t s b s' hs => matchQueryOne_monotone w₁ q t st limits ffi s hs b s') s₁ m1 s1a c1 hm1
      have hr₂ := matchAnyQuery_monotone .authorizer authorizerScopes st.publicKeys extKeys limits.maxSteps
        (fun q t => w₂.matchQueryOne q t st limits ffi) pol.queries.toList
        (fun q t s b s' hs => matchQueryOne_monotone w₂ q t st limits ffi s hs b s') s₂ m2 s2a c2 hm2
      have hmeq : m1 = m2 := matchAnyQuery_factSet_eq .authorizer authorizerScopes st.publicKeys extKeys
        limits.maxSteps (fun q t => w₁.matchQueryOne q t st limits ffi) (fun q t => w₂.matchQueryOne q t st limits ffi)
        pol.queries.toList
        (fun q t s b s' hs => matchQueryOne_monotone w₁ q t st limits ffi s hs b s')
        (fun q t s b s' hs => matchQueryOne_monotone w₂ q t st limits ffi s hs b s')
        (fun q _ t ta tb ta' tb' ba bb ca cb => matchQueryOne_factSet_eq hset q t st limits ffi ta tb ta' tb' ba bb ca cb)
        s₁ s₂ s1a s2a m1 m2 c1 c2 hm1 hm2
      subst hmeq
      cases m1 with
      | true =>
          simp only [↓reduceIte] at hl1 hl2
          cases hpk : pol.kind <;>
            (simp only [hpk, esM_pure_run] at hl1 hl2
             rw [← Except.ok.inj (Prod.mk.inj hl1).1, ← Except.ok.inj (Prod.mk.inj hl2).1])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hl1 hl2
          exact ih (idx + 1) s1a s2a s₁' s₂' o₁ o₂ (StepRel.capRight hr₁) (StepRel.capRight hr₂) hl1 hl2

private theorem mapKey_beq_eq_true_iff (a b : MapKey) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqMapKey.beq]

private theorem fact_beq_eq_true_iff (a b : Fact) : (a == b) = true ↔ a = b :=
  beq_iff_eq

private theorem array_contains_fact_iff (xs : Array Fact) (f : Fact) :
    xs.contains f = true ↔ f ∈ xs.toList :=
  array_contains_iff_mem xs f

private theorem query_mem_iff (w : World) (q : Rule) (st : SymbolTable)
    (origin : Origin) (blockScopes : Array Scope) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hcap : StepCapOk limits.maxSteps w.steps)
    (w' : World) (res : Array Fact)
    (h : w.query q st origin blockScopes extKeys limits ffi = .ok (w', res)) :
    res.toList.Nodup ∧
    ∀ f, f ∈ res.toList ↔
      ∃ binds origs,
        BodyMatchRel w.facts (resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys extKeys)
          q.body.toList #[] #[] binds origs ∧
        instantiateHead q.head binds = .ok f ∧
        ∃ t t', StepCapOk limits.maxSteps t ∧
          (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok true, t') := by
  let trusted := resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys extKeys
  unfold World.query at h; dsimp only at h
  split at h
  · cases h
  · rename_i out s' hact
    simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    obtain ⟨ctrl, sa, hf, hpost⟩ := esM_bind_elim _ _ w.steps out s' hact
    have hciff := candsMatchRel_computeCandidates_iff w.facts trusted q.body.toList #[] #[]
    let MatchOk (f : Fact) : Prop :=
      ∃ binds origs,
        BodyMatchRel w.facts trusted q.body.toList #[] #[] binds origs ∧
        instantiateHead q.head binds = .ok f ∧
        ∃ t t', StepCapOk limits.maxSteps t ∧
          (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok true, t')
    have hrel := foldBodyMatches_onMatch_rel
      (computeCandidates w.facts q.body trusted) #[] #[] limits.maxSteps #[] _ w.steps hcap ctrl sa
      (fun binds origs => BodyMatchRel w.facts trusted q.body.toList #[] #[] binds origs)
      (fun binds origs hcm => (hciff binds origs).mp hcm)
      (fun a => a.toList.Nodup ∧ ∀ f ∈ a.toList, MatchOk f)
      (fun a a' => ∀ f ∈ a.toList, f ∈ a'.toList)
      (fun binds _ a => ∀ f, instantiateHead q.head binds = .ok f →
        (∃ t t', StepCapOk limits.maxSteps t ∧
          (evalRuleExpressions q.expressions.toList binds st ffi limits.maxSteps).run.run t = (.ok true, t')) →
        f ∈ a.toList)
      (fun _ _ _ => False)
      (fun _ _ h => h) (fun _ _ _ h1 h2 f hf => h2 f (h1 f hf))
      (fun _ _ _ _ hd hext f hi he => hext f (hd f hi he))
      (fun binds origs a t a' t' hbm ht ⟨hnd, hsound⟩ hm => by
        obtain ⟨ok, ta, he, hm⟩ := esM_bind_elim _ _ t (MatchControl.cont a') t' hm
        have hmono := evalRuleExpressions_monotone q.expressions.toList binds st ffi limits.maxSteps t ht ok ta he
        cases ok with
        | false =>
            simp only [Bool.not_false, ↓reduceIte, esM_pure_run] at hm
            rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc
            refine ⟨hmono, ⟨hnd, hsound⟩, fun _ hf => hf, fun f _ ⟨t2, t2', hc2, he2⟩ => ?_⟩
            have heq := evalRuleExpressions_step_eq q.expressions.toList binds st ffi limits.maxSteps
              t t2 ta t2' false true ht hc2 he he2
            cases heq
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
            cases hi : instantiateHead q.head binds with
            | error _ => rw [hi, esM_throw_bind] at hm; cases hm
            | ok headFact =>
                rw [hi, esM_pure_bind, esM_pure_run] at hm
                rcases Prod.mk.inj hm with ⟨hc, rfl⟩; cases hc
                by_cases hcont : a.contains headFact = true
                · simp only [hcont, ↓reduceIte]
                  have hmem : headFact ∈ a.toList := (array_contains_fact_iff a headFact).mp hcont
                  refine ⟨hmono, ⟨hnd, hsound⟩, fun _ hf' => hf', fun f hfi _ => ?_⟩
                  cases hfi; exact hmem
                · have hnot : headFact ∉ a.toList := fun hm' =>
                    hcont ((array_contains_fact_iff a headFact).mpr hm')
                  simp only [hcont, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨hmono, ⟨?_, ?_⟩, ?_, fun f hfi _ => ?_⟩
                  · rw [Array.toList_push]
                    exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy => by
                      simp at hy; subst hy; exact fun heq => hnot (heq ▸ hx)⟩
                  · intro f hf'
                    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf'
                    rcases hf' with hf' | rfl
                    · exact hsound f hf'
                    · exact ⟨binds, origs, hbm, hi, t, ta, ht, he⟩
                  · intro f hf'
                    rw [Array.toList_push, List.mem_append]
                    exact .inl hf'
                  · cases hfi
                    rw [Array.toList_push, List.mem_append, List.mem_singleton]
                    exact .inr rfl)
      (fun binds origs a t a' t' _ _ _ hm => by
        obtain ⟨ok, ta, _, hm⟩ := esM_bind_elim _ _ t (MatchControl.stop a') t' hm
        cases ok with
        | false => simp only [Bool.not_false, ↓reduceIte, esM_pure_run] at hm; cases hm
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
            cases hi : instantiateHead q.head binds with
            | error _ => rw [hi, esM_throw_bind] at hm; cases hm
            | ok _ =>
                rw [hi, esM_pure_bind, esM_pure_run] at hm
                split at hm <;> cases hm)
      ⟨by simp, by simp⟩ hf
    cases ctrl with
    | stop final => exact False.elim (by obtain ⟨_, _, _, hfalse⟩ := hrel.2; exact hfalse)
    | cont final =>
        simp only [esM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨hout, rfl⟩; cases hout
        obtain ⟨⟨hnd, hsound⟩, _, hdone⟩ := hrel.2
        refine ⟨hnd, fun f => ⟨hsound f, fun ⟨binds, origs, hbm, hi, he⟩ =>
          hdone binds origs ((hciff binds origs).mpr hbm) f hi he⟩⟩

/-- **Fact-set permutation invariance for `World.query`**: results are duplicate-free,
    have identical membership sets, and are permutations of one another. -/
theorem query_factSet_perm {w₁ w₂ : World} (hset : WorldFactSetEq w₁ w₂) (q : Rule)
    (st : SymbolTable) (origin : Origin) (scopes : Array Scope)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hc₁ : StepCapOk limits.maxSteps w₁.steps) (hc₂ : StepCapOk limits.maxSteps w₂.steps)
    (w₁' w₂' : World) (res₁ res₂ : Array Fact)
    (h₁ : w₁.query q st origin scopes extKeys limits ffi = .ok (w₁', res₁))
    (h₂ : w₂.query q st origin scopes extKeys limits ffi = .ok (w₂', res₂)) :
    res₁.toList.Nodup ∧ res₂.toList.Nodup ∧
    (∀ f, f ∈ res₁.toList ↔ f ∈ res₂.toList) ∧
    res₁.toList.Perm res₂.toList := by
  obtain ⟨hnd₁, hiff₁⟩ := query_mem_iff w₁ q st origin scopes extKeys limits ffi hc₁ w₁' res₁ h₁
  obtain ⟨hnd₂, hiff₂⟩ := query_mem_iff w₂ q st origin scopes extKeys limits ffi hc₂ w₂' res₂ h₂
  have hmem : ∀ f, f ∈ res₁.toList ↔ f ∈ res₂.toList := fun f => by
    rw [hiff₁ f, hiff₂ f]
    constructor
    · rintro ⟨binds, origs, hbm, hi, he⟩
      exact ⟨binds, origs, (bodyMatchRel_congr_factSet hset _ q.body.toList #[] #[] binds origs).mp hbm, hi, he⟩
    · rintro ⟨binds, origs, hbm, hi, he⟩
      exact ⟨binds, origs, (bodyMatchRel_congr_factSet hset _ q.body.toList #[] #[] binds origs).mpr hbm, hi, he⟩
  exact ⟨hnd₁, hnd₂, hmem, (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr hmem⟩

/-! ### 5. Canonicalization, Validation, & Base-Fact Insertion Invariants -/

/-- Strict weak ordering axioms for `sortDedupBy` sortedness and idempotence. -/
private structure LawfulWeakOrd {α : Type} (cmp : α → α → Ordering) : Prop where
  swap : ∀ a b, cmp a b = (cmp b a).swap
  lt_trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  eq_lt_trans : ∀ a b c, cmp a b = .eq → cmp b c = .lt → cmp a c = .lt

/-- Strict total linear ordering axioms (weak ordering with equality reflection). -/
private structure LawfulLinearOrd {α : Type} (cmp : α → α → Ordering) : Prop extends LawfulWeakOrd cmp where
  eq_iff : ∀ a b, cmp a b = .eq ↔ a = b

private theorem LawfulLinearOrd.mk' {α : Type} (cmp : α → α → Ordering)
    (heq : ∀ a b, cmp a b = .eq ↔ a = b)
    (hswap : ∀ a b, cmp a b = (cmp b a).swap)
    (htrans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt) :
    LawfulLinearOrd cmp where
  eq_iff := heq
  swap := hswap
  lt_trans := htrans
  eq_lt_trans a b c hab hbc := by rw [(heq a b).mp hab]; exact hbc

private theorem LawfulWeakOrd.refl {α : Type} {cmp : α → α → Ordering} (h : LawfulWeakOrd cmp) (a : α) :
    cmp a a = .eq := by
  have hs := h.swap a a
  cases hc : cmp a a <;> simp [hc, Ordering.swap] at hs ⊢

private theorem LawfulWeakOrd.gt_iff_lt {α : Type} {cmp : α → α → Ordering} (h : LawfulWeakOrd cmp) (a b : α) :
    cmp a b = .gt ↔ cmp b a = .lt := by
  rw [h.swap a b]; cases cmp b a <;> simp [Ordering.swap]

private theorem mem_insertSortedBy_subset' {α : Type} (cmp : α → α → Ordering) (rep : Bool)
    (x : α) (l : List α) {z : α} (hz : z ∈ insertSortedBy cmp rep x l) :
    z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSortedBy] at hz; exact .inl hz
  | cons y ys ih =>
      simp only [insertSortedBy] at hz
      cases hc : cmp x y with
      | lt => simp only [hc, List.mem_cons] at hz; rcases hz with rfl | rfl | h <;> simp [*]
      | eq =>
          simp only [hc] at hz
          cases rep <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hz
          · rcases hz with rfl | h <;> simp [*]
          · rcases hz with rfl | h <;> simp [*]
      | gt =>
          simp only [hc, List.mem_cons] at hz
          rcases hz with rfl | h
          · exact .inr (List.mem_cons_self ..)
          · exact (ih h).imp id (List.mem_cons_of_mem _)

private theorem mem_sortDedupBy_subset' {α : Type} (cmp : α → α → Ordering) (rep : Bool)
    (xs : Array α) {z : α} (hz : z ∈ (sortDedupBy cmp xs rep).toList) :
    z ∈ xs.toList := by
  unfold sortDedupBy at hz
  rw [← Array.foldl_toList] at hz
  have hfold : ∀ (l acc : List α),
      z ∈ l.foldl (fun a x => insertSortedBy cmp rep x a) acc → z ∈ l ∨ z ∈ acc := by
    intro l; induction l with
    | nil => intro acc h; exact .inr h
    | cons x rest ih =>
        intro acc h; simp only [List.foldl_cons] at h
        rcases ih _ h with hr | ha
        · exact .inl (List.mem_cons_of_mem _ hr)
        · rcases mem_insertSortedBy_subset' cmp rep x acc ha with rfl | hb
          · exact .inl (List.mem_cons_self ..)
          · exact .inr hb
  simpa using hfold xs.toList [] hz

private theorem insertSortedBy_sorted {α : Type} {cmp : α → α → Ordering}
    (hcmp : LawfulWeakOrd cmp) (rep : Bool) (x : α) {l : List α}
    (hs : l.Pairwise (fun a b => cmp a b = .lt)) :
    (insertSortedBy cmp rep x l).Pairwise (fun a b => cmp a b = .lt) := by
  induction l with
  | nil => simp [insertSortedBy]
  | cons y ys ih =>
      rw [List.pairwise_cons] at hs
      rcases hs with ⟨hy, hys⟩
      unfold insertSortedBy
      cases hc : cmp x y with
      | lt =>
          refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzy
          · exact hc
          · exact hcmp.lt_trans x y z hc (hy z hzy)
      | eq =>
          cases rep with
          | false => exact List.pairwise_cons.mpr ⟨hy, hys⟩
          | true =>
              refine List.pairwise_cons.mpr ⟨?_, hys⟩
              intro z hz
              exact hcmp.eq_lt_trans x y z hc (hy z hz)
      | gt =>
          refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
          intro z hz
          rcases mem_insertSortedBy_subset' cmp rep x ys hz with rfl | hzy
          · exact (hcmp.gt_iff_lt z y).mp hc
          · exact hy z hzy

private theorem sortDedupBy_sorted {α : Type} {cmp : α → α → Ordering}
    (hcmp : LawfulWeakOrd cmp) (xs : Array α) (rep : Bool) :
    (sortDedupBy cmp xs rep).toList.Pairwise (fun a b => cmp a b = .lt) := by
  unfold sortDedupBy
  rw [← Array.foldl_toList]
  suffices h : ∀ (l acc : List α), acc.Pairwise (fun a b => cmp a b = .lt) →
      (l.foldl (fun a x => insertSortedBy cmp rep x a) acc).Pairwise (fun a b => cmp a b = .lt) from
    h xs.toList [] List.Pairwise.nil
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x rest ih =>
      intro acc h
      exact ih _ (insertSortedBy_sorted hcmp rep x h)

private theorem insertSortedBy_append_of_gt {α : Type} (cmp : α → α → Ordering) (rep : Bool)
    (x : α) (acc : List α) (hgt : ∀ y ∈ acc, cmp x y = .gt) :
    insertSortedBy cmp rep x acc = acc ++ [x] := by
  induction acc with
  | nil => rfl
  | cons y ys ih =>
      simp only [insertSortedBy, hgt y (List.mem_cons_self ..)]
      rw [ih (fun z hz => hgt z (List.mem_cons_of_mem _ hz))]
      rfl

private theorem sortDedupBy_of_sorted {α : Type} {cmp : α → α → Ordering}
    (hcmp : LawfulWeakOrd cmp) {xs : Array α} (rep : Bool)
    (hs : xs.toList.Pairwise (fun a b => cmp a b = .lt)) :
    sortDedupBy cmp xs rep = xs := by
  unfold sortDedupBy
  rw [← Array.foldl_toList]
  suffices h : ∀ (l acc : List α), (acc ++ l).Pairwise (fun a b => cmp a b = .lt) →
      l.foldl (fun a x => insertSortedBy cmp rep x a) acc = acc ++ l by
    have := h xs.toList [] (by simpa using hs)
    cases xs; simpa using this
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons x rest ih =>
      intro acc hpw
      have hgt : ∀ y ∈ acc, cmp x y = .gt := by
        intro y hy
        exact (hcmp.gt_iff_lt x y).mpr ((List.pairwise_append.mp hpw).2.2 y hy x (List.mem_cons_self ..))
      simp only [List.foldl_cons, insertSortedBy_append_of_gt cmp rep x acc hgt]
      rw [ih (acc ++ [x]) (by simpa [List.append_assoc] using hpw)]
      simp [List.append_assoc]

private theorem sortDedupBy_idempotent {α : Type} {cmp : α → α → Ordering}
    (hcmp : LawfulWeakOrd cmp) (xs : Array α) (rep : Bool) :
    sortDedupBy cmp (sortDedupBy cmp xs rep) rep = sortDedupBy cmp xs rep :=
  sortDedupBy_of_sorted hcmp rep (sortDedupBy_sorted hcmp xs rep)

private theorem compare_nat_lawful : LawfulLinearOrd (fun a b : Nat => compare a b) :=
  LawfulLinearOrd.mk' _
    (fun a b => by
      simp only [compare, compareOfLessAndEq]
      split <;> rename_i h1
      · simp; omega
      · split <;> rename_i h2
        · simp [h2]
        · simp; omega)
    (fun a b => by
      simp only [compare, compareOfLessAndEq]
      by_cases h1 : a < b
      · have h2 : ¬ b < a := by omega
        have h3 : ¬ b = a := by omega
        simp [h1, h2, h3, Ordering.swap]
      · by_cases h2 : a = b
        · subst h2; simp [Ordering.swap]
        · have h3 : b < a := by omega
          simp [h1, h2, h3, Ordering.swap])
    (fun a b c hab hbc => by
      simp only [compare, compareOfLessAndEq] at hab hbc ⊢
      split at hab
      · split at hbc
        · rename_i h1 h2; have h3 : a < c := Nat.lt_trans h1 h2; simp [h3]
        · split at hbc <;> cases hbc
      · split at hab <;> cases hab)

private theorem compare_int_lawful : LawfulLinearOrd (fun a b : Int => compare a b) :=
  LawfulLinearOrd.mk' _
    (fun a b => by
      simp only [compare, compareOfLessAndEq]
      split <;> rename_i h1
      · simp; omega
      · split <;> rename_i h2
        · simp [h2]
        · simp; omega)
    (fun a b => by
      simp only [compare, compareOfLessAndEq]
      by_cases h1 : a < b
      · have h2 : ¬ b < a := by omega
        have h3 : ¬ b = a := by omega
        simp [h1, h2, h3, Ordering.swap]
      · by_cases h2 : a = b
        · subst h2; simp [Ordering.swap]
        · have h3 : b < a := by omega
          simp [h1, h2, h3, Ordering.swap])
    (fun a b c hab hbc => by
      simp only [compare, compareOfLessAndEq] at hab hbc ⊢
      split at hab
      · split at hbc
        · rename_i h1 h2; have h3 : a < c := Int.lt_trans h1 h2; simp [h3]
        · split at hbc <;> cases hbc
      · split at hab <;> cases hab)

private theorem lawfulLinearOrd_comap {α β : Type} {cmp : β → β → Ordering}
    (h : LawfulLinearOrd cmp) (f : α → β) (hinj : Function.Injective f) :
    LawfulLinearOrd (fun a b => cmp (f a) (f b)) :=
  LawfulLinearOrd.mk' _
    (fun a b => by rw [h.eq_iff]; exact ⟨fun heq => hinj heq, congrArg f⟩)
    (fun a b => h.swap (f a) (f b))
    (fun a b c => h.lt_trans (f a) (f b) (f c))

private theorem compare_uint8_lawful : LawfulLinearOrd (fun a b : UInt8 => compare a b) := by
  have heq : (fun a b : UInt8 => compare a b) = (fun a b => compare a.toNat b.toNat) := by
    funext a b
    simp [compare, compareOfLessAndEq, UInt8.lt_iff_toNat_lt, UInt8.toNat_inj]
  rw [heq]
  exact lawfulLinearOrd_comap compare_nat_lawful UInt8.toNat (fun _ _ h => UInt8.toNat_inj.mp h)

private theorem compare_uint32_lawful : LawfulLinearOrd (fun a b : UInt32 => compare a b) := by
  have heq : (fun a b : UInt32 => compare a b) = (fun a b => compare a.toNat b.toNat) := by
    funext a b
    simp [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, UInt32.toNat_inj]
  rw [heq]
  exact lawfulLinearOrd_comap compare_nat_lawful UInt32.toNat (fun _ _ h => UInt32.toNat_inj.mp h)

private theorem compare_uint64_lawful : LawfulLinearOrd (fun a b : UInt64 => compare a b) := by
  have heq : (fun a b : UInt64 => compare a b) = (fun a b => compare a.toNat b.toNat) := by
    funext a b
    simp [compare, compareOfLessAndEq, UInt64.lt_iff_toNat_lt, UInt64.toNat_inj]
  rw [heq]
  exact lawfulLinearOrd_comap compare_nat_lawful UInt64.toNat (fun _ _ h => UInt64.toNat_inj.mp h)

private theorem compare_bool_lawful : LawfulLinearOrd (fun a b : Bool => compare a b) :=
  LawfulLinearOrd.mk' _
    (fun a b => by cases a <;> cases b <;> decide)
    (fun a b => by cases a <;> cases b <;> decide)
    (fun a b c hab hbc => by cases a <;> cases b <;> cases c <;> simp_all [compare])

private def lexUInt8 : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match compare x y with
      | .eq => lexUInt8 xs ys
      | ord => ord

private theorem compareByteArray_eq_lex (a b : ByteArray) :
    compareByteArray a b = lexUInt8 a.data.toList b.data.toList := by
  cases a with | mk da =>
  cases b with | mk db =>
  suffices hgo : ∀ (fuel i : Nat),
      i + fuel = min da.size db.size →
      compareByteArray.go ⟨da⟩ ⟨db⟩ i fuel = lexUInt8 (da.toList.drop i) (db.toList.drop i) by
    unfold compareByteArray
    simpa [ByteArray.size] using hgo (min da.size db.size) 0 (by omega)
  intro fuel
  induction fuel with
  | zero =>
      intro i hsum
      unfold compareByteArray.go
      change compare da.size db.size = lexUInt8 (da.toList.drop i) (db.toList.drop i)
      by_cases hle : da.size ≤ db.size
      · have hi : i = da.size := by omega
        subst hi
        have ha : da.toList.drop da.size = [] := by
          rw [List.drop_eq_nil_iff]; simp
        rw [ha]
        by_cases heq : da.size = db.size
        · have hb : db.toList.drop da.size = [] := by
            rw [List.drop_eq_nil_iff]; simp; omega
          rw [hb]; simp [lexUInt8, heq]
        · have hlt : da.size < db.size := by omega
          cases hb : db.toList.drop da.size with
          | nil =>
              have := List.drop_eq_nil_iff.mp hb
              simp at this; omega
          | cons y ys =>
              simp only [lexUInt8, compare, compareOfLessAndEq, hlt, ↓reduceIte]
      · have hgt : db.size < da.size := by omega
        have hi : i = db.size := by omega
        subst hi
        have hb : db.toList.drop db.size = [] := by
          rw [List.drop_eq_nil_iff]; simp
        rw [hb]
        cases ha : da.toList.drop db.size with
        | nil =>
            have := List.drop_eq_nil_iff.mp ha
            simp at this; omega
        | cons x xs =>
            have h1 : ¬ da.size < db.size := by omega
            have h2 : ¬ da.size = db.size := by omega
            simp only [lexUInt8, compare, compareOfLessAndEq, h1, h2, ↓reduceIte]
  | succ fuel' ih =>
      intro i hsum
      have haSz : i < da.size := by omega
      have hbSz : i < db.size := by omega
      have haLt : i < da.toList.length := by simpa using haSz
      have hbLt : i < db.toList.length := by simpa using hbSz
      have hda : da.toList.drop i = da.toList[i] :: da.toList.drop (i + 1) :=
        List.drop_eq_getElem_cons haLt
      have hdb : db.toList.drop i = db.toList[i] :: db.toList.drop (i + 1) :=
        List.drop_eq_getElem_cons hbLt
      have hga : (ByteArray.mk da).get! i = da.toList[i] := by
        change da[i]! = da.toList[i]
        rw [getElem!_pos da i haSz, Array.getElem_toList]
      have hgb : (ByteArray.mk db).get! i = db.toList[i] := by
        change db[i]! = db.toList[i]
        rw [getElem!_pos db i hbSz, Array.getElem_toList]
      unfold compareByteArray.go
      rw [hda, hdb, hga, hgb]
      dsimp only [lexUInt8]
      cases compare da.toList[i] db.toList[i] with
      | eq => exact ih (i + 1) (by omega)
      | lt => rfl
      | gt => rfl

private theorem compareByteArray_lawful : LawfulLinearOrd compareByteArray := by
  have hlex : LawfulLinearOrd lexUInt8 :=
    LawfulLinearOrd.mk' _
      (by
        intro l1 l2
        induction l1 generalizing l2 with
        | nil => cases l2 <;> simp [lexUInt8]
        | cons x xs ih =>
            cases l2 with
            | nil => simp [lexUInt8]
            | cons y ys =>
                simp only [lexUInt8]
                cases hc : compare x y with
                | eq => rw [ih ys, (compare_uint8_lawful.eq_iff x y).mp hc]; simp
                | lt =>
                    simp only [reduceCtorEq, false_iff, List.cons.injEq, not_and]
                    intro hxy; subst hxy; rw [compare_uint8_lawful.refl] at hc; cases hc
                | gt =>
                    simp only [reduceCtorEq, false_iff, List.cons.injEq, not_and]
                    intro hxy; subst hxy; rw [compare_uint8_lawful.refl] at hc; cases hc)
      (by
        intro l1 l2
        induction l1 generalizing l2 with
        | nil => cases l2 <;> simp [lexUInt8, Ordering.swap]
        | cons x xs ih =>
            cases l2 with
            | nil => simp [lexUInt8, Ordering.swap]
            | cons y ys =>
                simp only [lexUInt8]
                rw [compare_uint8_lawful.swap x y]
                cases compare y x <;> simp [Ordering.swap, ih ys])
      (by
        intro l1 l2 l3
        induction l1 generalizing l2 l3 with
        | nil =>
            cases l2 <;> cases l3 <;> simp [lexUInt8]
        | cons x xs ih =>
            cases l2 with
            | nil => simp [lexUInt8]
            | cons y ys =>
                cases l3 with
                | nil => simp [lexUInt8]
                | cons z zs =>
                    simp only [lexUInt8]
                    cases hxy : compare x y with
                    | gt => simp
                    | eq =>
                        have := (compare_uint8_lawful.eq_iff x y).mp hxy; subst this
                        cases hyz : compare x z with
                        | gt => simp
                        | eq => intro h1 h2; exact ih ys zs h1 h2
                        | lt => simp
                    | lt =>
                        cases hyz : compare y z with
                        | gt => simp
                        | eq =>
                            have := (compare_uint8_lawful.eq_iff y z).mp hyz; subst this
                            simp [hxy]
                        | lt =>
                            have hxz := compare_uint8_lawful.lt_trans x y z hxy hyz
                            simp [hxz])
  have hl := lawfulLinearOrd_comap hlex (fun b : ByteArray => b.data.toList)
    (fun a b h => by cases a; cases b; exact congrArg ByteArray.mk (Array.ext' h))
  exact {
    eq_iff := fun a b => by rw [compareByteArray_eq_lex]; exact hl.eq_iff a b
    swap := fun a b => by rw [compareByteArray_eq_lex, compareByteArray_eq_lex]; exact hl.swap a b
    lt_trans := fun a b c => by
      rw [compareByteArray_eq_lex, compareByteArray_eq_lex, compareByteArray_eq_lex]
      exact hl.lt_trans a b c
    eq_lt_trans := fun a b c => by
      rw [compareByteArray_eq_lex, compareByteArray_eq_lex, compareByteArray_eq_lex]
      exact hl.eq_lt_trans a b c }

private theorem compareMapKey_lawful : LawfulLinearOrd compareMapKey :=
  LawfulLinearOrd.mk' _
    (fun a b => by
      cases a <;> cases b <;> simp only [compareMapKey, reduceCtorEq, MapKey.integer.injEq, MapKey.string.injEq]
      · rw [compare_int_lawful.eq_iff]; exact Int64.toInt_inj
      · exact compare_uint64_lawful.eq_iff _ _)
    (fun a b => by
      cases a <;> cases b <;> simp only [compareMapKey, Ordering.swap]
      · exact compare_int_lawful.swap _ _
      · exact compare_uint64_lawful.swap _ _)
    (fun a b c hab hbc => by
      cases a <;> cases b <;> cases c <;> simp_all [compareMapKey]
      · exact compare_int_lawful.lt_trans _ _ _ hab hbc
      · exact compare_uint64_lawful.lt_trans _ _ _ hab hbc)

private theorem compareTerm_tagRank_ne {a b : Term} (hne : a.tagRank ≠ b.tagRank) :
    compareTerm a b = compare a.tagRank b.tagRank := by
  rw [compareTerm.eq_def]
  cases a <;> cases b <;> first | exact absurd rfl hne | rfl

private theorem compareTerm_lt_tagRank_le {a b : Term} (h : compareTerm a b = .lt) :
    a.tagRank ≤ b.tagRank := by
  by_cases heq : a.tagRank = b.tagRank
  · omega
  · rw [compareTerm_tagRank_ne heq] at h
    simp only [compare, compareOfLessAndEq] at h
    by_cases h1 : a.tagRank < b.tagRank
    · omega
    · simp only [h1, ↓reduceIte] at h
      split at h <;> cases h

mutual
  private theorem compareTerm_eq_iff (a b : Term) : compareTerm a b = .eq ↔ a = b := by
    by_cases ht : a.tagRank = b.tagRank
    · cases a <;> cases b <;> try (simp [Term.tagRank] at ht)
      · rw [compareTerm.eq_def]; simp [compare_uint32_lawful.eq_iff]
      · rw [compareTerm.eq_def]; simp [compare_int_lawful.eq_iff, Int64.toInt_inj]
      · rw [compareTerm.eq_def]; simp [compare_uint64_lawful.eq_iff]
      · rw [compareTerm.eq_def]; simp [compare_uint64_lawful.eq_iff]
      · rw [compareTerm.eq_def]; simp [compareByteArray_lawful.eq_iff]
      · rw [compareTerm.eq_def]; simp [compare_bool_lawful.eq_iff]
      · rename_i xs ys; cases xs; cases ys
        rw [compareTerm.eq_def]; simpa using compareTermList_eq_iff _ _
      · rw [compareTerm.eq_def]; simp
      · rename_i xs ys; cases xs; cases ys
        rw [compareTerm.eq_def]; simpa using compareTermList_eq_iff _ _
      · rename_i xs ys; cases xs; cases ys
        rw [compareTerm.eq_def]; simpa using compareMapEntryList_eq_iff _ _
    · rw [compareTerm_tagRank_ne ht, compare_nat_lawful.eq_iff]
      exact ⟨fun h => absurd h ht, fun h => absurd (congrArg Term.tagRank h) ht⟩
  termination_by sizeOf a

  private theorem compareTermList_eq_iff : ∀ (l1 l2 : List Term), compareTermList l1 l2 = .eq ↔ l1 = l2
    | [], [] => by simp [compareTermList]
    | [], _ :: _ => by simp [compareTermList]
    | _ :: _, [] => by simp [compareTermList]
    | x :: xs, y :: ys => by
        simp only [compareTermList]
        cases hc : compareTerm x y with
        | eq => rw [compareTermList_eq_iff xs ys, (compareTerm_eq_iff x y).mp hc]; simp
        | lt =>
            constructor
            · intro h; cases h
            · intro h; cases h; rw [(compareTerm_eq_iff x x).mpr rfl] at hc; cases hc
        | gt =>
            constructor
            · intro h; cases h
            · intro h; cases h; rw [(compareTerm_eq_iff x x).mpr rfl] at hc; cases hc
  termination_by l1 _ => sizeOf l1

  private theorem compareMapEntryList_eq_iff :
      ∀ (l1 l2 : List (MapKey × Term)), compareMapEntryList l1 l2 = .eq ↔ l1 = l2
    | [], [] => by simp [compareMapEntryList]
    | [], _ :: _ => by simp [compareMapEntryList]
    | _ :: _, [] => by simp [compareMapEntryList]
    | (kx, vx) :: xs, (ky, vy) :: ys => by
        simp only [compareMapEntryList]
        cases hk : compareMapKey kx ky with
        | lt =>
            constructor
            · intro h; cases h
            · intro h; cases h; rw [compareMapKey_lawful.refl] at hk; cases hk
        | gt =>
            constructor
            · intro h; cases h
            · intro h; cases h; rw [compareMapKey_lawful.refl] at hk; cases hk
        | eq =>
            have hke := (compareMapKey_lawful.eq_iff kx ky).mp hk; subst hke
            cases hv : compareTerm vx vy with
            | eq => rw [compareMapEntryList_eq_iff xs ys, (compareTerm_eq_iff vx vy).mp hv]; simp
            | lt =>
                constructor
                · intro h; cases h
                · intro h; cases h; rw [(compareTerm_eq_iff vx vx).mpr rfl] at hv; cases hv
            | gt =>
                constructor
                · intro h; cases h
                · intro h; cases h; rw [(compareTerm_eq_iff vx vx).mpr rfl] at hv; cases hv
  termination_by l1 _ => sizeOf l1
end

mutual
  private theorem compareTerm_lawful (a : Term) :
      (∀ b, compareTerm a b = (compareTerm b a).swap) ∧
      (∀ b c, compareTerm a b = .lt → compareTerm b c = .lt → compareTerm a c = .lt) := by
    refine ⟨fun b => ?_, fun b c hab hbc => ?_⟩
    · by_cases ht : a.tagRank = b.tagRank
      · cases a <;> cases b <;> try (simp [Term.tagRank] at ht)
        · rw [compareTerm.eq_def, compareTerm.eq_def]; exact compare_uint32_lawful.swap _ _
        · rw [compareTerm.eq_def, compareTerm.eq_def]; exact compare_int_lawful.swap _ _
        · rw [compareTerm.eq_def, compareTerm.eq_def]; exact compare_uint64_lawful.swap _ _
        · rw [compareTerm.eq_def, compareTerm.eq_def]; exact compare_uint64_lawful.swap _ _
        · rw [compareTerm.eq_def, compareTerm.eq_def]; exact compareByteArray_lawful.swap _ _
        · rw [compareTerm.eq_def, compareTerm.eq_def]; exact compare_bool_lawful.swap _ _
        · rename_i xs ys; cases xs; cases ys
          rw [compareTerm.eq_def, compareTerm.eq_def]; exact (compareTermList_lawful _).1 _
        · rw [compareTerm.eq_def]; rfl
        · rename_i xs ys; cases xs; cases ys
          rw [compareTerm.eq_def, compareTerm.eq_def]; exact (compareTermList_lawful _).1 _
        · rename_i xs ys; cases xs; cases ys
          rw [compareTerm.eq_def, compareTerm.eq_def]; exact (compareMapEntryList_lawful _).1 _
      · rw [compareTerm_tagRank_ne ht, compareTerm_tagRank_ne (Ne.symm ht)]
        exact compare_nat_lawful.swap _ _
    · have h1 := compareTerm_lt_tagRank_le hab
      have h2 := compareTerm_lt_tagRank_le hbc
      by_cases heq : a.tagRank = c.tagRank
      · have habT : a.tagRank = b.tagRank := by omega
        have hbcT : b.tagRank = c.tagRank := by omega
        cases a <;> cases b <;> cases c <;> try (simp [Term.tagRank] at habT hbcT)
        · rw [compareTerm.eq_def] at hab hbc ⊢; exact compare_uint32_lawful.lt_trans _ _ _ hab hbc
        · rw [compareTerm.eq_def] at hab hbc ⊢; exact compare_int_lawful.lt_trans _ _ _ hab hbc
        · rw [compareTerm.eq_def] at hab hbc ⊢; exact compare_uint64_lawful.lt_trans _ _ _ hab hbc
        · rw [compareTerm.eq_def] at hab hbc ⊢; exact compare_uint64_lawful.lt_trans _ _ _ hab hbc
        · rw [compareTerm.eq_def] at hab hbc ⊢; exact compareByteArray_lawful.lt_trans _ _ _ hab hbc
        · rw [compareTerm.eq_def] at hab hbc ⊢; exact compare_bool_lawful.lt_trans _ _ _ hab hbc
        · rename_i xs ys zs; cases xs; cases ys; cases zs
          rw [compareTerm.eq_def] at hab hbc ⊢; exact (compareTermList_lawful _).2 _ _ hab hbc
        · rw [compareTerm.eq_def] at hab; cases hab
        · rename_i xs ys zs; cases xs; cases ys; cases zs
          rw [compareTerm.eq_def] at hab hbc ⊢; exact (compareTermList_lawful _).2 _ _ hab hbc
        · rename_i xs ys zs; cases xs; cases ys; cases zs
          rw [compareTerm.eq_def] at hab hbc ⊢; exact (compareMapEntryList_lawful _).2 _ _ hab hbc
      · have hlt : a.tagRank < c.tagRank := by omega
        rw [compareTerm_tagRank_ne heq]
        simp only [compare, compareOfLessAndEq, hlt, ↓reduceIte]
  termination_by sizeOf a

  private theorem compareTermList_lawful :
      ∀ (l1 : List Term),
        (∀ l2, compareTermList l1 l2 = (compareTermList l2 l1).swap) ∧
        (∀ l2 l3, compareTermList l1 l2 = .lt → compareTermList l2 l3 = .lt → compareTermList l1 l3 = .lt)
    | [] =>
        ⟨fun l2 => by cases l2 <;> simp [compareTermList, Ordering.swap],
         fun l2 l3 h1 h2 => by cases l2 <;> cases l3 <;> simp_all [compareTermList]⟩
    | x :: xs => by
        have hx := compareTerm_lawful x
        have hxs := compareTermList_lawful xs
        refine ⟨fun l2 => ?_, fun l2 l3 h1 h2 => ?_⟩
        · cases l2 with
          | nil => simp [compareTermList, Ordering.swap]
          | cons y ys =>
              simp only [compareTermList]
              rw [hx.1 y]
              cases compareTerm y x <;> simp [Ordering.swap, hxs.1 ys]
        · cases l2 with
          | nil => simp [compareTermList] at h1
          | cons y ys =>
              cases l3 with
              | nil => simp [compareTermList] at h2
              | cons z zs =>
                  simp only [compareTermList] at h1 h2 ⊢
                  cases hxy : compareTerm x y with
                  | gt => simp [hxy] at h1
                  | eq =>
                      have := (compareTerm_eq_iff x y).mp hxy; subst this
                      rw [hxy] at h1
                      cases hyz : compareTerm x z with
                      | gt => simp [hyz] at h2
                      | eq => rw [hyz] at h2; exact hxs.2 ys zs h1 h2
                      | lt => rfl
                  | lt =>
                      cases hyz : compareTerm y z with
                      | gt => simp [hyz] at h2
                      | eq => have := (compareTerm_eq_iff y z).mp hyz; subst this; simp [hxy]
                      | lt => rw [hx.2 y z hxy hyz]
  termination_by l1 => sizeOf l1

  private theorem compareMapEntryList_lawful :
      ∀ (l1 : List (MapKey × Term)),
        (∀ l2, compareMapEntryList l1 l2 = (compareMapEntryList l2 l1).swap) ∧
        (∀ l2 l3, compareMapEntryList l1 l2 = .lt → compareMapEntryList l2 l3 = .lt → compareMapEntryList l1 l3 = .lt)
    | [] =>
        ⟨fun l2 => by cases l2 <;> simp [compareMapEntryList, Ordering.swap],
         fun l2 l3 h1 h2 => by cases l2 <;> cases l3 <;> simp_all [compareMapEntryList]⟩
    | (kx, vx) :: xs => by
        have hv := compareTerm_lawful vx
        have hxs := compareMapEntryList_lawful xs
        refine ⟨fun l2 => ?_, fun l2 l3 h1 h2 => ?_⟩
        · cases l2 with
          | nil => simp [compareMapEntryList, Ordering.swap]
          | cons p ys =>
              rcases p with ⟨ky, vy⟩
              simp only [compareMapEntryList]
              rw [compareMapKey_lawful.swap kx ky]
              cases compareMapKey ky kx with
              | lt => rfl
              | gt => rfl
              | eq =>
                  dsimp only [Ordering.swap]
                  rw [hv.1 vy]
                  cases compareTerm vy vx <;> simp [Ordering.swap, hxs.1 ys]
        · cases l2 with
          | nil => simp [compareMapEntryList] at h1
          | cons p ys =>
              rcases p with ⟨ky, vy⟩
              cases l3 with
              | nil => simp [compareMapEntryList] at h2
              | cons q zs =>
                  rcases q with ⟨kz, vz⟩
                  simp only [compareMapEntryList] at h1 h2 ⊢
                  cases hk1 : compareMapKey kx ky with
                  | gt => simp [hk1] at h1
                  | lt =>
                      cases hk2 : compareMapKey ky kz with
                      | gt => simp [hk2] at h2
                      | eq => have := (compareMapKey_lawful.eq_iff ky kz).mp hk2; subst this; simp [hk1]
                      | lt => rw [compareMapKey_lawful.lt_trans kx ky kz hk1 hk2]
                  | eq =>
                      have := (compareMapKey_lawful.eq_iff kx ky).mp hk1; subst this
                      rw [hk1] at h1
                      cases hk2 : compareMapKey kx kz with
                      | gt => simp [hk2] at h2
                      | lt => rfl
                      | eq =>
                          have := (compareMapKey_lawful.eq_iff kx kz).mp hk2; subst this
                          rw [hk2] at h2
                          cases hv1 : compareTerm vx vy with
                          | gt => simp [hv1] at h1
                          | eq =>
                              have := (compareTerm_eq_iff vx vy).mp hv1; subst this
                              rw [hv1] at h1
                              cases hv2 : compareTerm vx vz with
                              | gt => simp [hv2] at h2
                              | eq => rw [hv2] at h2; exact hxs.2 ys zs h1 h2
                              | lt => rfl
                          | lt =>
                              cases hv2 : compareTerm vy vz with
                              | gt => simp [hv2] at h2
                              | eq => have := (compareTerm_eq_iff vy vz).mp hv2; subst this; simp [hv1]
                              | lt => rw [hv.2 vy vz hv1 hv2]
  termination_by l1 => sizeOf l1
end

private theorem compareTerm_weakOrd : LawfulWeakOrd compareTerm :=
  { swap := fun a b => (compareTerm_lawful a).1 b
    lt_trans := fun a b c => (compareTerm_lawful a).2 b c
    eq_lt_trans := fun a b c hab hbc => by rw [(compareTerm_eq_iff a b).mp hab]; exact hbc }

private theorem compareMapKey_entry_weakOrd :
    LawfulWeakOrd (fun a b : MapKey × Term => compareMapKey a.1 b.1) :=
  { swap := fun a b => compareMapKey_lawful.swap a.1 b.1
    lt_trans := fun a b c => compareMapKey_lawful.lt_trans a.1 b.1 c.1
    eq_lt_trans := fun a b c => compareMapKey_lawful.eq_lt_trans a.1 b.1 c.1 }

private theorem compareOrigin_lawful : LawfulLinearOrd compareOrigin :=
  LawfulLinearOrd.mk' _
    compareOrigin_eq_iff
    (fun a b => by
      cases a <;> cases b <;> simp only [compareOrigin, Ordering.swap]
      exact compare_nat_lawful.swap _ _)
    (fun a b c hab hbc => by
      cases a <;> cases b <;> cases c <;> simp_all [compareOrigin]
      exact compare_nat_lawful.lt_trans _ _ _ hab hbc)

private theorem canonicalizeTermList_eq_of_fix :
    ∀ (l : List Term), (∀ x ∈ l, canonicalizeTerm x = x) → canonicalizeTermList l = l
  | [], _ => by simp [canonicalizeTermList]
  | x :: xs, h => by
      rw [canonicalizeTermList.eq_def]; dsimp only
      rw [h x (List.mem_cons_self ..),
        canonicalizeTermList_eq_of_fix xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem canonicalizeMapEntryList_eq_of_fix :
    ∀ (l : List (MapKey × Term)), (∀ p ∈ l, canonicalizeTerm p.2 = p.2) → canonicalizeMapEntryList l = l
  | [], _ => by simp [canonicalizeMapEntryList]
  | (k, v) :: xs, h => by
      rw [canonicalizeMapEntryList.eq_def]; dsimp only
      rw [h (k, v) (List.mem_cons_self ..),
        canonicalizeMapEntryList_eq_of_fix xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

mutual
  theorem canonicalizeTerm_idempotent : ∀ (t : Term), canonicalizeTerm (canonicalizeTerm t) = canonicalizeTerm t
    | .variable _ | .integer _ | .string _ | .date _ | .bytes _ | .bool _ | .null => by simp [canonicalizeTerm]
    | .set (.mk elems) => by
        rw [canonicalizeTerm.eq_def]; dsimp only
        rw [canonicalizeTerm.eq_def]; dsimp only
        have hfix : ∀ x ∈ (sortDedupBy compareTerm (canonicalizeTermList elems).toArray false).toList,
            canonicalizeTerm x = x := by
          intro x hx
          have hmem := mem_sortDedupBy_subset' compareTerm false (canonicalizeTermList elems).toArray hx
          exact canonicalizeTermList_fix elems x (by simpa using hmem)
        have hlist : canonicalizeTermList (sortDedupBy compareTerm (canonicalizeTermList elems).toArray false).toList =
            (sortDedupBy compareTerm (canonicalizeTermList elems).toArray false).toList :=
          canonicalizeTermList_eq_of_fix _ hfix
        change Term.set (sortDedupBy compareTerm (canonicalizeTermList (sortDedupBy compareTerm (canonicalizeTermList elems).toArray false).toList).toArray false) = _
        rw [hlist, Array.toArray_toList]
        exact congrArg Term.set (sortDedupBy_idempotent compareTerm_weakOrd _ false)
    | .array (.mk elems) => by
        rw [canonicalizeTerm.eq_def]; dsimp only
        rw [canonicalizeTerm.eq_def]; dsimp only
        exact congrArg (fun (l : List Term) => Term.array l.toArray) (canonicalizeTermList_idempotent elems)
    | .map (.mk entries) => by
        rw [canonicalizeTerm.eq_def]; dsimp only
        rw [canonicalizeTerm.eq_def]; dsimp only
        let keyCmp : MapKey × Term → MapKey × Term → Ordering := fun a b => compareMapKey a.1 b.1
        have hfix : ∀ p ∈ (sortDedupBy keyCmp (canonicalizeMapEntryList entries).toArray true).toList,
            canonicalizeTerm p.2 = p.2 := by
          intro p hp
          have hmem := mem_sortDedupBy_subset' keyCmp true (canonicalizeMapEntryList entries).toArray hp
          exact canonicalizeMapEntryList_fix entries p (by simpa using hmem)
        have hlist : canonicalizeMapEntryList (sortDedupBy keyCmp (canonicalizeMapEntryList entries).toArray true).toList =
            (sortDedupBy keyCmp (canonicalizeMapEntryList entries).toArray true).toList :=
          canonicalizeMapEntryList_eq_of_fix _ hfix
        change Term.map (sortDedupBy keyCmp (canonicalizeMapEntryList (sortDedupBy keyCmp (canonicalizeMapEntryList entries).toArray true).toList).toArray true) = _
        rw [hlist, Array.toArray_toList]
        exact congrArg Term.map (sortDedupBy_idempotent compareMapKey_entry_weakOrd _ true)
  termination_by t => sizeOf t

  private theorem canonicalizeTermList_idempotent :
      ∀ (l : List Term), canonicalizeTermList (canonicalizeTermList l) = canonicalizeTermList l
    | [] => by simp [canonicalizeTermList]
    | x :: xs => by
        simp only [canonicalizeTermList, canonicalizeTerm_idempotent x, canonicalizeTermList_idempotent xs]
  termination_by l => sizeOf l

  private theorem canonicalizeTermList_fix :
      ∀ (l : List Term), ∀ x ∈ canonicalizeTermList l, canonicalizeTerm x = x
    | [], _, hx => by simp [canonicalizeTermList] at hx
    | a :: as, x, hx => by
        simp only [canonicalizeTermList, List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact canonicalizeTerm_idempotent a
        · exact canonicalizeTermList_fix as x hm
  termination_by l => sizeOf l

  private theorem canonicalizeMapEntryList_fix :
      ∀ (l : List (MapKey × Term)), ∀ p ∈ canonicalizeMapEntryList l, canonicalizeTerm p.2 = p.2
    | [], _, hp => by simp [canonicalizeMapEntryList] at hp
    | (k, v) :: as, p, hp => by
        simp only [canonicalizeMapEntryList, List.mem_cons] at hp
        rcases hp with rfl | hm
        · exact canonicalizeTerm_idempotent v
        · exact canonicalizeMapEntryList_fix as p hm
  termination_by l => sizeOf l
end

theorem canonicalizeFact_idempotent (f : Fact) :
    canonicalizeFact (canonicalizeFact f) = canonicalizeFact f := by
  cases f with | mk p =>
  cases p with | mk n ts =>
  simp only [canonicalizeFact, canonicalizePredicate, Array.map_map]
  congr 2; congr 1
  funext t
  exact canonicalizeTerm_idempotent t

theorem canonicalizeOrigins_idempotent (os : Array Origin) :
    canonicalizeOrigins (canonicalizeOrigins os) = canonicalizeOrigins os :=
  sortDedupBy_idempotent compareOrigin_lawful.toLawfulWeakOrd os false

theorem canonicalizeTaggedFact_idempotent (tf : TaggedFact) :
    World.canonicalizeTaggedFact (World.canonicalizeTaggedFact tf) = World.canonicalizeTaggedFact tf := by
  unfold World.canonicalizeTaggedFact
  rw [canonicalizeOrigins_idempotent, canonicalizeFact_idempotent]

theorem canonicalizeOrigins_sorted (os : Array Origin) :
    (canonicalizeOrigins os).toList.Pairwise (fun a b => compareOrigin a b = .lt) :=
  sortDedupBy_sorted compareOrigin_lawful.toLawfulWeakOrd os false

theorem insertOrigin_sorted (o : Origin) {os : Array Origin}
    (hs : os.toList.Pairwise (fun a b => compareOrigin a b = .lt)) :
    (insertOrigin o os).toList.Pairwise (fun a b => compareOrigin a b = .lt) :=
  insertSortedBy_sorted compareOrigin_lawful.toLawfulWeakOrd false o hs

theorem unionOrigins_sorted (a b : Array Origin) :
    (unionOrigins a b).toList.Pairwise (fun x y => compareOrigin x y = .lt) := by
  unfold unionOrigins
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List Origin) (acc : Array Origin),
      acc.toList.Pairwise (fun x y => compareOrigin x y = .lt) →
      (l.foldl (fun x o => insertOrigin o x) acc).toList.Pairwise (fun x y => compareOrigin x y = .lt) from
    h b.toList (canonicalizeOrigins a) (canonicalizeOrigins_sorted a)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons o rest ih => intro acc h; exact ih _ (insertOrigin_sorted o h)

theorem canonicalizeOrigins_eq_self_of_sorted {os : Array Origin}
    (hs : os.toList.Pairwise (fun a b => compareOrigin a b = .lt)) :
    canonicalizeOrigins os = os :=
  sortDedupBy_of_sorted compareOrigin_lawful.toLawfulWeakOrd false hs

private theorem canonicalizeTerm_tagRank (t : Term) : (canonicalizeTerm t).tagRank = t.tagRank := by
  cases t
  all_goals try (cases ‹Array _›)
  all_goals simp [canonicalizeTerm, Term.tagRank]

private theorem canonicalizeTerm_isVariable (t : Term) : (canonicalizeTerm t).isVariable = t.isVariable := by
  cases t
  all_goals try (cases ‹Array _›)
  all_goals simp [canonicalizeTerm, Term.isVariable]

private theorem canonicalizeTerm_isSet (t : Term) : (canonicalizeTerm t).isSet = t.isSet := by
  cases t
  all_goals try (cases ‹Array _›)
  all_goals simp [canonicalizeTerm, Term.isSet]

private theorem canonicalizeTerm_isArray (t : Term) : (canonicalizeTerm t).isArray = t.isArray := by
  cases t
  all_goals try (cases ‹Array _›)
  all_goals simp [canonicalizeTerm, Term.isArray]

private theorem isConstantList_iff_forall (l : List Term) :
    Term.isConstantList l = true ↔ ∀ x ∈ l, x.isConstant = true := by
  induction l with
  | nil => simp [Term.isConstantList]
  | cons x xs ih => simp [Term.isConstantList, Bool.and_eq_true, ih]

private theorem isConstantMapList_iff_forall (l : List (MapKey × Term)) :
    Term.isConstantMapList l = true ↔ ∀ k v, (k, v) ∈ l → v.isConstant = true := by
  induction l with
  | nil => simp [Term.isConstantMapList]
  | cons p xs ih =>
      rcases p with ⟨k0, v0⟩
      simp only [Term.isConstantMapList, Bool.and_eq_true, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨hv0, hxs⟩ k v (⟨_, rfl⟩ | hm)
        · exact hv0
        · exact hxs k v hm
      · intro h
        exact ⟨h k0 v0 (.inl ⟨rfl, rfl⟩), fun k v hm => h k v (.inr hm)⟩

mutual
  theorem canonicalizeTerm_isConstant :
      ∀ (t : Term), t.isConstant = true → (canonicalizeTerm t).isConstant = true
    | .variable _, h => by simp [Term.isConstant] at h
    | .integer _, _ | .string _, _ | .date _, _ | .bytes _, _ | .bool _, _ | .null, _ => by
        simp [canonicalizeTerm, Term.isConstant]
    | .set (.mk elems), h => by
        rw [Term.isConstant.eq_def] at h; dsimp only at h
        rw [canonicalizeTerm.eq_def]; dsimp only
        rw [Term.isConstant.eq_def]; dsimp only
        rw [isConstantList_iff_forall] at h ⊢
        intro x hx
        have hmem := mem_sortDedupBy_subset' compareTerm false (canonicalizeTermList elems).toArray hx
        exact canonicalizeTermList_isConstant elems h x (by simpa using hmem)
    | .array (.mk elems), h => by
        rw [Term.isConstant.eq_def] at h; dsimp only at h
        rw [canonicalizeTerm.eq_def]; dsimp only
        rw [Term.isConstant.eq_def]; dsimp only
        rw [isConstantList_iff_forall] at h ⊢
        intro x hx
        exact canonicalizeTermList_isConstant elems h x hx
    | .map (.mk entries), h => by
        rw [Term.isConstant.eq_def] at h; dsimp only at h
        rw [canonicalizeTerm.eq_def]; dsimp only
        rw [Term.isConstant.eq_def]; dsimp only
        rw [isConstantMapList_iff_forall] at h ⊢
        intro k v hkv
        have hmem := mem_sortDedupBy_subset' (fun (a b : MapKey × Term) => compareMapKey a.1 b.1) true
          (canonicalizeMapEntryList entries).toArray hkv
        exact canonicalizeMapEntryList_isConstant entries h k v (by simpa using hmem)
  termination_by t => sizeOf t

  private theorem canonicalizeTermList_isConstant :
      ∀ (l : List Term), (∀ x ∈ l, x.isConstant = true) →
        ∀ x ∈ canonicalizeTermList l, x.isConstant = true
    | [], _, _, hx => by simp [canonicalizeTermList] at hx
    | a :: as, h, x, hx => by
        simp only [canonicalizeTermList, List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact canonicalizeTerm_isConstant a (h a (List.mem_cons_self ..))
        · exact canonicalizeTermList_isConstant as (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hm
  termination_by l => sizeOf l

  private theorem canonicalizeMapEntryList_isConstant :
      ∀ (l : List (MapKey × Term)), (∀ k v, (k, v) ∈ l → v.isConstant = true) →
        ∀ k v, (k, v) ∈ canonicalizeMapEntryList l → v.isConstant = true
    | [], _, _, _, h => by simp [canonicalizeMapEntryList] at h
    | (k0, v0) :: as, h, k, v, hkv => by
        simp only [canonicalizeMapEntryList, List.mem_cons, Prod.mk.injEq] at hkv
        rcases hkv with ⟨_, rfl⟩ | hm
        · exact canonicalizeTerm_isConstant v0 (h k0 v0 (List.mem_cons_self ..))
        · exact canonicalizeMapEntryList_isConstant as (fun k' v' hm' => h k' v' (List.mem_cons_of_mem _ hm')) k v hm
  termination_by l => sizeOf l
end

private theorem validateSetElems_ok_iff (exp : Option Nat) (l : List Term) :
    Term.validateSetElems exp l = .ok () ↔
      ∀ x ∈ l,
        x.isVariable = false ∧ x.isSet = false ∧ x.isArray = false ∧
        x.isConstant = true ∧ Term.validate x = .ok () ∧
        match exp with
        | some tag => x.tagRank = tag
        | none => ∀ y ∈ l, y.tagRank = x.tagRank := by
  induction l generalizing exp with
  | nil => simp [Term.validateSetElems]
  | cons x xs ih =>
      unfold Term.validateSetElems
      by_cases hv : x.isVariable = true
      · simp [hv]
      · by_cases hs : x.isSet = true
        · simp [hv, hs]
        · by_cases ha : x.isArray = true
          · simp [hv, hs, ha]
          · by_cases hc : x.isConstant = true
            · simp only [hv, hs, ha, hc, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
              have hvF : x.isVariable = false := Bool.eq_false_iff.mpr hv
              have hsF : x.isSet = false := Bool.eq_false_iff.mpr hs
              have haF : x.isArray = false := Bool.eq_false_iff.mpr ha
              cases exp with
              | some tag =>
                  dsimp only
                  by_cases ht : x.tagRank = tag
                  · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
                    cases hvx : Term.validate x with
                    | error _ =>
                        constructor
                        · intro h; cases h
                        · intro h; have h1 := (h x (.head _)).2.2.2.2.1; rw [hvx] at h1; cases h1
                    | ok u =>
                        cases u
                        rw [ih (some tag)]
                        constructor
                        · intro h z hz
                          rcases List.mem_cons.mp hz with rfl | hm
                          · exact ⟨hvF, hsF, haF, hc, hvx, ht⟩
                          · exact h z hm
                        · intro h z hz; exact h z (.tail _ hz)
                  · simp only [bne_iff_ne, ht, ne_eq, not_false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
                    intro h; exact ht (h x (.head _)).2.2.2.2.2
              | none =>
                  dsimp only
                  simp only [Bind.bind, Except.bind]
                  cases hvx : Term.validate x with
                  | error _ =>
                      constructor
                      · intro h; cases h
                      · intro h; have h1 := (h x (.head _)).2.2.2.2.1; rw [hvx] at h1; cases h1
                  | ok u =>
                      cases u
                      rw [ih (some x.tagRank)]
                      constructor
                      · intro h z hz
                        rcases List.mem_cons.mp hz with rfl | hm
                        · refine ⟨hvF, hsF, haF, hc, hvx, fun y hy => ?_⟩
                          rcases List.mem_cons.mp hy with rfl | hmy
                          · rfl
                          · exact (h y hmy).2.2.2.2.2
                        · have hz' := h z hm
                          refine ⟨hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2.1, hz'.2.2.2.2.1, fun y hy => ?_⟩
                          rcases List.mem_cons.mp hy with rfl | hmy
                          · exact hz'.2.2.2.2.2.symm
                          · exact (h y hmy).2.2.2.2.2.trans hz'.2.2.2.2.2.symm
                      · intro h z hz
                        have hz' := h z (.tail _ hz)
                        exact ⟨hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2.1, hz'.2.2.2.2.1,
                          (hz'.2.2.2.2.2 x (.head _)).symm⟩
            · simp only [hv, hs, ha, hc, Bool.not_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
              intro h; exact hc (h x (.head _)).2.2.2.1

private theorem validateCollectionElems_ok_iff (l : List Term) :
    Term.validateCollectionElems l = .ok () ↔
      ∀ x ∈ l, x.isConstant = true ∧ Term.validate x = .ok () := by
  induction l with
  | nil => simp [Term.validateCollectionElems]
  | cons x xs ih =>
      unfold Term.validateCollectionElems
      by_cases hc : x.isConstant = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
        cases hvx : Term.validate x with
        | error _ =>
            constructor
            · intro h; cases h
            · intro h; have h1 := (h x (.head _)).2; rw [hvx] at h1; cases h1
        | ok u =>
            cases u
            rw [ih]
            exact ⟨fun h z hz => (List.mem_cons.mp hz).elim (fun h1 => h1 ▸ ⟨hc, hvx⟩) (h z),
                   fun h z hz => h z (.tail _ hz)⟩
      · simp only [hc, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; exact hc (h x (.head _)).1

private theorem validateMapEntries_ok_iff (l : List (MapKey × Term)) :
    Term.validateMapEntries l = .ok () ↔
      ∀ k v, (k, v) ∈ l → v.isConstant = true ∧ Term.validate v = .ok () := by
  induction l with
  | nil => simp [Term.validateMapEntries]
  | cons p xs ih =>
      rcases p with ⟨k0, v0⟩
      unfold Term.validateMapEntries
      by_cases hc : v0.isConstant = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
        cases hvv : Term.validate v0 with
        | error _ =>
            constructor
            · intro h; cases h
            · intro h; have h1 := (h k0 v0 (.head _)).2; rw [hvv] at h1; cases h1
        | ok u =>
            cases u
            rw [ih]
            constructor
            · intro h k v hkv
              rcases List.mem_cons.mp hkv with heq | hm
              · cases heq; exact ⟨hc, hvv⟩
              · exact h k v hm
            · intro h k v hm; exact h k v (.tail _ hm)
      · simp only [hc, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; exact hc (h k0 v0 (.head _)).1

/-- Compatibility predicate capturing that `Term.validate` accepts duplicate-free map keys.
    Discharged unconditionally by `mapValidateNodup_holds`. -/
def MapValidateNodup : Prop :=
  ∀ es : Array (MapKey × Term),
    (es.toList.map Prod.fst).Nodup → Term.validate (.map es) = Term.validateMapEntries es.toList

private theorem hasDuplicateMapKeys_go_eq_false (entries : Array (MapKey × Term)) :
    ∀ (fuel i : Nat) (seen : Array MapKey),
      entries.size - i ≤ fuel →
      (∀ k ∈ seen.toList, ∀ j, i ≤ j → (hj : j < entries.size) → entries[j].1 ≠ k) →
      (entries.toList.drop i |>.map Prod.fst).Nodup →
      hasDuplicateMapKeys.go entries i seen = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro i seen hle _ _
      unfold hasDuplicateMapKeys.go
      have hge : ¬ i < entries.size := by omega
      simp [hge]
  | succ fuel' ih =>
      intro i seen hle hdisj hnd
      unfold hasDuplicateMapKeys.go
      by_cases hi : i < entries.size
      · simp only [hi, ↓reduceDIte]
        have hnc : seen.contains entries[i].1 = false := by
          apply Bool.eq_false_iff.mpr
          intro hc
          have hmem := (array_contains_iff_mem seen entries[i].1).mp hc
          exact hdisj entries[i].1 hmem i (Nat.le_refl i) hi rfl
        simp only [hnc, Bool.false_eq_true, ↓reduceIte]
        have hdrop : entries.toList.drop i = entries[i] :: entries.toList.drop (i + 1) := by
          simpa using List.drop_eq_getElem_cons (show i < entries.toList.length by simpa using hi)
        rw [hdrop, List.map_cons, List.nodup_cons] at hnd
        apply ih (i + 1) (seen.push entries[i].1) (by omega) _ hnd.2
        intro k hk j hj hjl heq
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hk
        rcases hk with hks | rfl
        · exact hdisj k hks j (by omega) hjl heq
        · apply hnd.1
          apply List.mem_map.mpr
          refine ⟨entries[j], ?_, heq⟩
          have hlen : j - (i + 1) < (entries.toList.drop (i + 1)).length := by
            rw [List.length_drop, Array.length_toList]; omega
          have hget : (entries.toList.drop (i + 1))[j - (i + 1)] = entries[j] := by
            rw [List.getElem_drop]
            simp [show i + 1 + (j - (i + 1)) = j by omega]
          rw [← hget]
          exact List.getElem_mem hlen
      · simp [hi]

theorem hasDuplicateMapKeys_eq_false_of_nodup (entries : Array (MapKey × Term))
    (hnd : (entries.toList.map Prod.fst).Nodup) :
    hasDuplicateMapKeys entries = false :=
  hasDuplicateMapKeys_go_eq_false entries entries.size 0 #[] (Nat.le_refl _) (by simp) (by simpa using hnd)

theorem mapValidateNodup_holds : MapValidateNodup := by
  intro es hnd
  cases es with
  | mk l =>
      rw [Term.validate.eq_def]
      dsimp only
      rw [hasDuplicateMapKeys_eq_false_of_nodup (.mk l) hnd]
      simp

mutual
  theorem canonicalizeTerm_validate :
      ∀ (t : Term), Term.validate t = .ok () → Term.validate (canonicalizeTerm t) = .ok ()
    | .variable _, _ | .integer _, _ | .string _, _ | .date _, _ | .bytes _, _ | .bool _, _ | .null, _ => by
        simp [canonicalizeTerm, Term.validate]
    | .set (.mk elems), h => by
        rw [Term.validate.eq_def] at h
        rw [canonicalizeTerm.eq_def]; dsimp only
        rw [Term.validate.eq_def]
        dsimp only at h ⊢
        rw [validateSetElems_ok_iff] at h ⊢
        intro x hx
        have hmem := mem_sortDedupBy_subset' compareTerm false (canonicalizeTermList elems).toArray hx
        obtain ⟨x0, hx0, rfl⟩ := canonicalizeTermList_mem elems hmem
        obtain ⟨hv, hs, ha, hc, hval, htag⟩ := h x0 hx0
        refine ⟨by rw [canonicalizeTerm_isVariable, hv], by rw [canonicalizeTerm_isSet, hs],
                by rw [canonicalizeTerm_isArray, ha], canonicalizeTerm_isConstant x0 hc,
                canonicalizeTerm_validate x0 hval, fun y hy => ?_⟩
        have hmy := mem_sortDedupBy_subset' compareTerm false (canonicalizeTermList elems).toArray hy
        obtain ⟨y0, hy0, rfl⟩ := canonicalizeTermList_mem elems hmy
        rw [canonicalizeTerm_tagRank, canonicalizeTerm_tagRank, htag y0 hy0]
    | .array (.mk elems), h => by
        rw [Term.validate.eq_def] at h
        rw [canonicalizeTerm.eq_def]; dsimp only
        rw [Term.validate.eq_def]
        dsimp only at h ⊢
        rw [validateCollectionElems_ok_iff] at h ⊢
        intro x hx
        obtain ⟨x0, hx0, rfl⟩ := canonicalizeTermList_mem elems hx
        obtain ⟨hc, hval⟩ := h x0 hx0
        exact ⟨canonicalizeTerm_isConstant x0 hc, canonicalizeTerm_validate x0 hval⟩
    | .map (.mk entries), h => by
        rw [Term.validate.eq_def] at h; dsimp only at h
        split at h
        · cases h
        · rw [canonicalizeTerm.eq_def]; dsimp only
          let keyCmp : MapKey × Term → MapKey × Term → Ordering := fun a b => compareMapKey a.1 b.1
          have hpw := sortDedupBy_sorted compareMapKey_entry_weakOrd (canonicalizeMapEntryList entries).toArray true
          have hnd : ((sortDedupBy keyCmp (canonicalizeMapEntryList entries).toArray true).toList.map Prod.fst).Nodup := by
            rw [List.Nodup, List.pairwise_map]
            exact hpw.imp (fun {a b} hlt heq => by
              rw [heq, compareMapKey_lawful.refl] at hlt; cases hlt)
          rw [mapValidateNodup_holds _ hnd]
          rw [validateMapEntries_ok_iff] at h ⊢
          intro k v hkv
          have hmem := mem_sortDedupBy_subset' keyCmp true (canonicalizeMapEntryList entries).toArray hkv
          obtain ⟨v0, hv0, rfl⟩ := canonicalizeMapEntryList_mem entries hmem
          obtain ⟨hc, hval⟩ := h k v0 hv0
          exact ⟨canonicalizeTerm_isConstant v0 hc, canonicalizeTerm_validate v0 hval⟩
  termination_by t => sizeOf t
  decreasing_by
    all_goals
      simp_wf
      first
      | (have hsz := List.sizeOf_lt_of_mem hx0; omega)
      | (have hsz := List.sizeOf_lt_of_mem hv0; simp only [Prod.mk.sizeOf_spec] at hsz; omega)

  private theorem canonicalizeTermList_mem :
      ∀ (l : List Term) {x : Term}, x ∈ canonicalizeTermList l → ∃ x0 ∈ l, x = canonicalizeTerm x0
    | [], _, h => by simp [canonicalizeTermList] at h
    | a :: as, x, h => by
        simp only [canonicalizeTermList, List.mem_cons] at h
        rcases h with rfl | hm
        · exact ⟨a, .head _, rfl⟩
        · obtain ⟨x0, hx0, rfl⟩ := canonicalizeTermList_mem as hm
          exact ⟨x0, .tail _ hx0, rfl⟩
  termination_by l => sizeOf l

  private theorem canonicalizeMapEntryList_mem :
      ∀ (l : List (MapKey × Term)) {k : MapKey} {v : Term},
        (k, v) ∈ canonicalizeMapEntryList l → ∃ v0, (k, v0) ∈ l ∧ v = canonicalizeTerm v0
    | [], _, _, h => by simp [canonicalizeMapEntryList] at h
    | (k0, v0) :: as, k, v, h => by
        simp only [canonicalizeMapEntryList, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | hm
        · exact ⟨v0, .head _, rfl⟩
        · obtain ⟨v', hv', rfl⟩ := canonicalizeMapEntryList_mem as hm
          exact ⟨v', .tail _ hv', rfl⟩
  termination_by l => sizeOf l
end

private theorem array_forM_except_ok_iff {ε α : Type} (xs : Array α) (f : α → Except ε Unit) :
    xs.forM f = .ok () ↔ ∀ x ∈ xs.toList, f x = .ok () := by
  rw [Array.forM, ← Array.foldlM_toList]
  suffices h : ∀ (l : List α),
      l.foldlM (m := Except ε) (fun _ x => f x) () = .ok () ↔ ∀ x ∈ l, f x = .ok () from
    h xs.toList
  intro l
  induction l with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind]
      cases hfx : f x with
      | error _ =>
          constructor
          · intro h; cases h
          · intro h; have h1 := h x (.head _); rw [hfx] at h1; cases h1
      | ok u =>
          cases u; rw [ih]
          exact ⟨fun h z hz => (List.mem_cons.mp hz).elim (fun h1 => h1 ▸ hfx) (h z),
                 fun h z hz => h z (.tail _ hz)⟩

theorem fact_validate_iff (f : Fact) :
    f.validate = .ok () ↔ ∀ t ∈ f.predicate.terms.toList, t.isConstant = true ∧ Term.validate t = .ok () := by
  unfold Fact.validate
  rw [array_forM_except_ok_iff]
  apply forall_congr'; intro t
  apply imp_congr_right; intro _
  by_cases hc : t.isConstant = true
  · simp [hc]
  · simp [hc, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]

theorem canonicalizeFact_validate (f : Fact) (h : f.validate = .ok ()) :
    (canonicalizeFact f).validate = .ok () := by
  rw [fact_validate_iff] at h ⊢
  intro t ht
  unfold canonicalizeFact canonicalizePredicate at ht
  simp only [Array.toList_map, List.mem_map] at ht
  rcases ht with ⟨t0, ht0, rfl⟩
  exact ⟨canonicalizeTerm_isConstant t0 (h t0 ht0).1, canonicalizeTerm_validate t0 (h t0 ht0).2⟩

private theorem instantiateHead_list_eq (head : Predicate) (bindings : Bindings) (f : Fact)
    (hi : instantiateHead head bindings = .ok f) :
    ∃ ol, f = { predicate := { name := head.name, terms := ol.toArray } } ∧
      head.terms.toList.mapM (m := Except Expr.EvalError) (fun t =>
        match t with
        | .variable id => match lookupTermBinding bindings id with
            | some v => .ok (canonicalizeTerm v) | none => .error (.unboundVariable id)
        | _ => .ok (canonicalizeTerm t)) = .ok ol := by
  unfold instantiateHead at hi
  simp only [Bind.bind, Except.bind] at hi
  split at hi
  · cases hi
  · rename_i terms hm
    cases hi
    rw [Array.mapM_eq_mapM_toList] at hm
    dsimp only [Functor.map, Except.map] at hm
    split at hm
    · cases hm
    · rename_i ol hml
      cases hm
      exact ⟨ol, rfl, hml⟩

theorem instantiateHead_canonical (head : Predicate) (bindings : Bindings) (f : Fact)
    (hi : instantiateHead head bindings = .ok f) :
    canonicalizeFact f = f := by
  obtain ⟨ol, rfl, hml⟩ := instantiateHead_list_eq head bindings f hi
  have hfix : ∀ y ∈ ol, canonicalizeTerm y = y := by
    intro y hy
    have : ∀ (l out : List Term),
        l.mapM (m := Except Expr.EvalError) (fun t =>
          match t with
          | .variable id => match lookupTermBinding bindings id with
              | some v => .ok (canonicalizeTerm v) | none => .error (.unboundVariable id)
          | _ => .ok (canonicalizeTerm t)) = .ok out →
        ∀ z ∈ out, canonicalizeTerm z = z := by
      intro l; induction l with
      | nil => intro out h z hz; cases h; cases hz
      | cons x xs ih =>
          intro out h z hz
          simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          split at h
          · cases h
          · rename_i a hx
            split at h
            · cases h
            · rename_i as hxs
              cases h
              rcases List.mem_cons.mp hz with rfl | hzm
              · cases x with
                | «variable» id =>
                    dsimp only at hx
                    cases hlk : lookupTermBinding bindings id with
                    | none => rw [hlk] at hx; cases hx
                    | some v => rw [hlk] at hx; cases hx; exact canonicalizeTerm_idempotent v
                | integer _ | string _ | date _ | bytes _ | bool _ | set _ | null | array _ | map _ =>
                    cases hx; exact canonicalizeTerm_idempotent _
              · exact ih as hxs z hzm
    exact this head.terms.toList ol hml y hy
  unfold canonicalizeFact canonicalizePredicate
  have hmap : ol.map canonicalizeTerm = ol := by
    have : ∀ (l : List Term), (∀ y ∈ l, canonicalizeTerm y = y) → l.map canonicalizeTerm = l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons y ys ih => intro h; simp [h y (.head _), ih (fun z hz => h z (.tail _ hz))]
    exact this ol hfix
  congr 2
  exact Array.ext' (by rw [Array.toList_map]; simpa using hmap)

private theorem term_isConstant_of_nonvar_validate {t : Term} (hnv : ∀ id, t ≠ .variable id)
    (hv : Term.validate t = .ok ()) : t.isConstant = true := by
  cases t with
  | «variable» id => exact absurd rfl (hnv id)
  | integer _ | string _ | date _ | bytes _ | bool _ | null => simp [Term.isConstant]
  | set elems =>
      cases elems
      rw [Term.validate.eq_def] at hv; dsimp only at hv
      simp only [Term.isConstant]
      rw [validateSetElems_ok_iff] at hv
      rw [isConstantList_iff_forall]
      exact fun x hx => (hv x hx).2.2.2.1
  | array elems =>
      cases elems
      rw [Term.validate.eq_def] at hv; dsimp only at hv
      simp only [Term.isConstant]
      rw [validateCollectionElems_ok_iff] at hv
      rw [isConstantList_iff_forall]
      exact fun x hx => (hv x hx).1
  | map entries =>
      cases entries
      rw [Term.validate.eq_def] at hv; dsimp only at hv
      simp only [Term.isConstant]
      split at hv
      · cases hv
      · rw [validateMapEntries_ok_iff] at hv
        rw [isConstantMapList_iff_forall]
        exact fun k v hkv => (hv k v hkv).1

theorem predicate_validate_iff (p : Predicate) :
    p.validate = .ok () ↔ ∀ t ∈ p.terms.toList, Term.validate t = .ok () := by
  unfold Predicate.validate
  exact array_forM_except_ok_iff p.terms Term.validate

theorem instantiateHead_validate (head : Predicate) (bindings : Bindings) (f : Fact)
    (hh : head.validate = .ok ())
    (hb : ∀ p ∈ bindings.toList, p.2.isConstant = true ∧ Term.validate p.2 = .ok ())
    (hi : instantiateHead head bindings = .ok f) :
    f.validate = .ok () := by
  rw [predicate_validate_iff] at hh
  rw [fact_validate_iff]
  obtain ⟨ol, rfl, hml⟩ := instantiateHead_list_eq head bindings f hi
  have hlist : ∀ (l out : List Term),
      (∀ x ∈ l, Term.validate x = .ok ()) →
      l.mapM (m := Except Expr.EvalError) (fun t =>
        match t with
        | .variable id => match lookupTermBinding bindings id with
            | some v => .ok (canonicalizeTerm v) | none => .error (.unboundVariable id)
        | _ => .ok (canonicalizeTerm t)) = .ok out →
      ∀ y ∈ out, y.isConstant = true ∧ Term.validate y = .ok () := by
    intro l; induction l with
    | nil => intro out _ h _ hy; cases h; cases hy
    | cons x xs ih =>
        intro out hl h y hy
        simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        split at h
        · cases h
        · rename_i a hx
          split at h
          · cases h
          · rename_i as hxs
            cases h
            rcases List.mem_cons.mp hy with rfl | hzm
            · cases x with
              | «variable» id =>
                  dsimp only at hx
                  cases hlk : lookupTermBinding bindings id with
                  | none => rw [hlk] at hx; cases hx
                  | some v =>
                      rw [hlk] at hx; cases hx
                      unfold lookupTermBinding at hlk
                      cases hf : bindings.find? (fun p => p.1 == id) with
                      | none => simp [hf] at hlk
                      | some p =>
                          rw [hf] at hlk; simp only [Option.some.injEq] at hlk; subst hlk
                          have hp := hb p (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf))
                          exact ⟨canonicalizeTerm_isConstant p.2 hp.1, canonicalizeTerm_validate p.2 hp.2⟩
              | integer _ | string _ | date _ | bytes _ | bool _ | set _ | null | array _ | map _ =>
                  cases hx
                  have hvx := hl _ (.head _)
                  have hcx := term_isConstant_of_nonvar_validate (fun _ hne => by cases hne) hvx
                  exact ⟨canonicalizeTerm_isConstant _ hcx, canonicalizeTerm_validate _ hvx⟩
            · exact ih as (fun z hz => hl z (.tail _ hz)) hxs y hzm
  intro t ht
  exact hlist head.terms.toList ol hh hml t (by simpa using ht)

theorem unifyPredicate_valid (pat ground : Predicate) (bindings out : Bindings)
    (hg : ∀ t ∈ ground.terms.toList, t.isConstant = true ∧ Term.validate t = .ok ())
    (hb : ∀ p ∈ bindings.toList, p.2.isConstant = true ∧ Term.validate p.2 = .ok ())
    (hu : unifyPredicate pat ground bindings = some out) :
    ∀ p ∈ out.toList, p.2.isConstant = true ∧ Term.validate p.2 = .ok () := by
  unfold unifyPredicate at hu
  split at hu
  · cases hu
  · suffices hgo : ∀ (fuel i : Nat) (acc : Bindings),
        pat.terms.size - i ≤ fuel →
        (∀ p ∈ acc.toList, p.2.isConstant = true ∧ Term.validate p.2 = .ok ()) →
        unifyPredicate.go pat ground i acc = some out →
        ∀ p ∈ out.toList, p.2.isConstant = true ∧ Term.validate p.2 = .ok () from
      hgo pat.terms.size 0 bindings (Nat.le_refl _) hb hu
    intro fuel; induction fuel with
    | zero =>
        intro i acc hle hacc h
        unfold unifyPredicate.go at h
        have hn : ¬ i < pat.terms.size := by omega
        simp only [hn, ↓reduceDIte, Option.some.injEq] at h
        subst h; exact hacc
    | succ fuel' ih =>
        intro i acc hle hacc h
        unfold unifyPredicate.go at h
        by_cases hi : i < pat.terms.size
        · simp only [hi, ↓reduceDIte] at h
          cases hgt : ground.terms[i]? with
          | none => rw [hgt] at h; cases h
          | some gt =>
              rw [hgt] at h; dsimp only at h
              cases hpt : pat.terms[i] with
              | «variable» id =>
                  rw [hpt] at h; dsimp only at h
                  cases hlk : lookupTermBinding acc id with
                  | some _ =>
                      rw [hlk] at h; dsimp only at h
                      split at h
                      · exact ih (i + 1) acc (by omega) hacc h
                      · cases h
                  | none =>
                      rw [hlk] at h; dsimp only at h
                      refine ih (i + 1) (acc.push (id, gt)) (by omega) ?_ h
                      intro p hp
                      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
                      rcases hp with hp | rfl
                      · exact hacc p hp
                      · obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hgt
                        rw [← heq]; exact hg _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
              | integer _ | string _ | date _ | bytes _ | bool _ | set _ | null | array _ | map _ =>
                  rw [hpt] at h; dsimp only at h
                  split at h
                  · exact ih (i + 1) acc (by omega) hacc h
                  · cases h
        · simp only [hi, ↓reduceDIte, Option.some.injEq] at h
          subst h; exact hacc

theorem canonicalizeOrigins_isEmpty_eq (os : Array Origin) :
    (canonicalizeOrigins os).isEmpty = os.isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [Array.isEmpty_iff_size_eq_zero]
  constructor
  · intro h
    cases ho : os.toList with
    | nil => have := congrArg List.length ho; simp at this; simp [this]
    | cons o _ =>
        have hmem := (mem_canonicalizeOrigins_iff o os).mpr (by rw [ho]; exact .head _)
        have : (canonicalizeOrigins os).toList.length = 0 := by simpa using h
        rw [List.eq_nil_of_length_eq_zero this] at hmem
        cases hmem
  · intro h
    have hnil : os.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    cases hc : (canonicalizeOrigins os).toList with
    | nil => have := congrArg List.length hc; simp at this; simp [this]
    | cons o _ =>
        have hmem := (mem_canonicalizeOrigins_iff o os).mp (by rw [hc]; exact .head _)
        rw [hnil] at hmem; cases hmem

theorem addTaggedFact_preserves_canonical (w : World) (tf : TaggedFact)
    (hw : ∀ t ∈ w.facts.toList, World.canonicalizeTaggedFact t = t ∧ t.origins.isEmpty = false)
    (htf : tf.origins.isEmpty = false) :
    ∀ t ∈ (w.addTaggedFact tf).facts.toList, World.canonicalizeTaggedFact t = t ∧ t.origins.isEmpty = false := by
  unfold World.addTaggedFact; dsimp only
  split
  · exact hw
  · intro t ht
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
    rcases ht with h1 | rfl
    · exact hw t h1
    · exact ⟨canonicalizeTaggedFact_idempotent tf, by
        unfold World.canonicalizeTaggedFact; rw [canonicalizeOrigins_isEmpty_eq]; exact htf⟩

theorem addFact_preserves_canonical (w : World) (origin : Origin) (fact : Fact)
    (hw : ∀ t ∈ w.facts.toList, World.canonicalizeTaggedFact t = t ∧ t.origins.isEmpty = false) :
    ∀ t ∈ (w.addFact origin fact).facts.toList, World.canonicalizeTaggedFact t = t ∧ t.origins.isEmpty = false :=
  addTaggedFact_preserves_canonical w { origins := #[origin], fact := fact } hw rfl

theorem addFacts_preserves_canonical (w : World) (origin : Origin) (facts : Array Fact)
    (hw : ∀ t ∈ w.facts.toList, World.canonicalizeTaggedFact t = t ∧ t.origins.isEmpty = false) :
    ∀ t ∈ (w.addFacts origin facts).facts.toList, World.canonicalizeTaggedFact t = t ∧ t.origins.isEmpty = false := by
  unfold World.addFacts
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List Fact) (acc : World),
      (∀ t ∈ acc.facts.toList, World.canonicalizeTaggedFact t = t ∧ t.origins.isEmpty = false) →
      ∀ t ∈ (l.foldl (fun a f => a.addFact origin f) acc).facts.toList,
        World.canonicalizeTaggedFact t = t ∧ t.origins.isEmpty = false from
    h facts.toList w hw
  intro l; induction l with
  | nil => intro acc h; exact h
  | cons f rest ih => intro acc h; exact ih _ (addFact_preserves_canonical acc origin f h)

end BiscuitProofs.Datalog

