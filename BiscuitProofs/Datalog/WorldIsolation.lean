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

end BiscuitProofs.Datalog
