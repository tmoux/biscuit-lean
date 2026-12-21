import BiscuitProofs.Datalog.Common

/-! Expression evaluator soundness proofs:
- Unified relational induction over `(evalOpsAux, applyClosureAux, evalQuantifierLoop)`
  yielding both step monotonicity (`expr_evalWithSteps_step_monotone`) and step-shift
  preservation (`evalBoolWithSteps_shift`, `evalRuleExpressions_shift`) from a single proof.
- Expression determinism (`expr_evalWithSteps_deterministic`) and `tryOr` error/step preservation.
-/

namespace BiscuitProofs.Datalog

open Biscuit.Datalog
open Biscuit.Datalog.Expr
open Biscuit.Format

/-! ### 1. Unified Relational Induction for `EvalM` -/

/-- Abstract relational specification for `EvalM` computations parameterized by `maxSteps`.
    Instantiating `EvalRel` yields both unary step monotonicity and binary step-shift preservation
    from a single structural induction over `evalOpsAux` / `applyClosureAux` / `evalQuantifierLoop`. -/
private structure EvalRel (maxSteps : Option UInt64) where
  Pre : UInt64 → UInt64 → Prop
  Post : {α : Type} → UInt64 → UInt64 → (Except EvalError α × UInt64) → (Except EvalError α × UInt64) → Prop
  pure_ok : ∀ {α : Type} {s1 s2} (a : α), Pre s1 s2 →
    Post s1 s2 ((pure a : EvalM α).run.run s1) ((pure a : EvalM α).run.run s2)
  throw_ok : ∀ {α : Type} {s1 s2} (e : EvalError), Pre s1 s2 →
    Post s1 s2 ((throw e : EvalM α).run.run s1) ((throw e : EvalM α).run.run s2)
  tick_ok : ∀ {s1 s2}, Pre s1 s2 →
    Post s1 s2 ((tickStep maxSteps).run.run s1) ((tickStep maxSteps).run.run s2)
  bind_ok : ∀ {α β : Type} {s1 s2} (m : EvalM α) (f : α → EvalM β),
    Post s1 s2 (m.run.run s1) (m.run.run s2) →
    (∀ a s1' s2', Pre s1' s2' → Post s1' s2' ((f a).run.run s1') ((f a).run.run s2')) →
    Post s1 s2 ((m >>= f).run.run s1) ((m >>= f).run.run s2)
  tryOr_ok : ∀ {s1 s2} (m : EvalM Value) (rhs : Value),
    Post s1 s2 (m.run.run s1) (m.run.run s2) →
    let act : EvalM Value := tryCatch m fun
      | .tooManySteps => throw .tooManySteps
      | _ => pure rhs
    Post s1 s2 (act.run.run s1) (act.run.run s2)

private theorem EvalRel.finalStack {maxSteps : Option UInt64} (R : EvalRel maxSteps)
    (ctx : String) (finalStack : List Value) {s1 s2} (hpre : R.Pre s1 s2) :
    let m : EvalM Value := match finalStack with
      | [v] => if v.isClosure then throw (.typeMismatch ctx) else pure v
      | [] => throw .stackUnderflow
      | _ => throw .invalidStack
    R.Post s1 s2 (m.run.run s1) (m.run.run s2) := by
  cases finalStack with
  | nil => exact R.throw_ok _ hpre
  | cons v rest =>
      cases rest with
      | nil =>
          by_cases hc : v.isClosure
          · simp only [hc, ↓reduceIte]; exact R.throw_ok _ hpre
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact R.pure_ok _ hpre
      | cons _ _ => exact R.throw_ok _ hpre

private theorem evalOpsAux_rel_of_apply {maxSteps : Option UInt64} (R : EvalRel maxSteps) (d : Nat)
    (happly : ∀ params bodyOps args bindings st ffi s1 s2, R.Pre s1 s2 →
      R.Post s1 s2
        ((applyClosureAux d params bodyOps args bindings st ffi maxSteps).run.run s1)
        ((applyClosureAux d params bodyOps args bindings st ffi maxSteps).run.run s2)) :
    (∀ ops stack bindings st ffi s1 s2, R.Pre s1 s2 →
      R.Post s1 s2
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s1)
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s2)) ∧
    (∀ isAll items params bodyOps bindings st ffi s1 s2, R.Pre s1 s2 →
      R.Post s1 s2
        ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi maxSteps).run.run s1)
        ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi maxSteps).run.run s2)) := by
  have hquant : ∀ isAll items params bodyOps bindings st ffi s1 s2, R.Pre s1 s2 →
      R.Post s1 s2
        ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi maxSteps).run.run s1)
        ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi maxSteps).run.run s2) := by
    intro isAll items; induction items with
    | nil => intro _ _ _ _ _ s1 s2 hpre; unfold evalQuantifierLoop; exact R.pure_ok _ hpre
    | cons item more ih =>
        intro params bodyOps bindings st ffi s1 s2 hpre
        unfold evalQuantifierLoop
        apply R.bind_ok _ _ (happly params bodyOps #[item] bindings st ffi s1 s2 hpre)
        intro res s1' s2' hpre'
        cases res with
        | bool b =>
            cases isAll <;> cases b <;> first
              | exact R.pure_ok _ hpre'
              | exact ih params bodyOps bindings st ffi s1' s2' hpre'
        | _ => exact R.throw_ok _ hpre'
  have hops : ∀ ops stack bindings st ffi s1 s2, R.Pre s1 s2 →
      R.Post s1 s2
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s1)
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s2) := by
    intro ops; induction ops with
    | nil => intro _ _ _ _ s1 s2 hpre; unfold evalOpsAux; exact R.pure_ok _ hpre
    | cons op rest ih =>
        intro stack bindings st ffi s1 s2 hpre
        unfold evalOpsAux
        cases op with
        | value t =>
            dsimp only
            cases Value.ofTerm st bindings t with
            | error e => rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok e hpre
            | ok v => rw [esM_pure_bind, esM_pure_bind]; exact ih (v :: stack) bindings st ffi s1 s2 hpre
        | closure params bodyOps =>
            exact ih (.closure params bodyOps :: stack) bindings st ffi s1 s2 hpre
        | unary u =>
            apply R.bind_ok _ _ (R.tick_ok hpre); intro _ s1' s2' hpre'
            cases stack with
            | nil => exact R.throw_ok _ hpre'
            | cons v stack' =>
                dsimp only
                cases evalUnary u v st ffi with
                | error e => rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok e hpre'
                | ok r => rw [esM_pure_bind, esM_pure_bind]; exact ih (r :: stack') bindings st ffi s1' s2' hpre'
        | binary b =>
            apply R.bind_ok _ _ (R.tick_ok hpre); intro _ s1' s2' hpre'
            cases stack with
            | nil => exact R.throw_ok _ hpre'
            | cons rhs stack1 =>
                cases stack1 with
                | nil => exact R.throw_ok _ hpre'
                | cons lhs stack' =>
                    cases b <;> dsimp only
                    case lazyAnd =>
                        cases lhs with
                        | bool lb =>
                            cases lb <;> cases rhs <;> dsimp only
                            case false.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, ↓reduceIte]; rw [esM_pure_bind, esM_pure_bind]; exact ih _ bindings st ffi s1' s2' hpre'
                                · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                            case true.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  apply R.bind_ok _ _ (happly params bodyOps #[] bindings st ffi s1' s2' hpre')
                                  intro v s1'' s2'' hpre''
                                  cases v with
                                  | bool _ => rw [esM_pure_bind, esM_pure_bind]; exact ih _ bindings st ffi s1'' s2'' hpre''
                                  | _ => rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre''
                                · simp only [hp, Bool.not_false, ↓reduceIte]; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                            all_goals (rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre')
                        | _ => dsimp only; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                    case lazyOr =>
                        cases lhs with
                        | bool lb =>
                            cases lb <;> cases rhs <;> dsimp only
                            case true.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, ↓reduceIte]; rw [esM_pure_bind, esM_pure_bind]; exact ih _ bindings st ffi s1' s2' hpre'
                                · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                            case false.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  apply R.bind_ok _ _ (happly params bodyOps #[] bindings st ffi s1' s2' hpre')
                                  intro v s1'' s2'' hpre''
                                  cases v with
                                  | bool _ => rw [esM_pure_bind, esM_pure_bind]; exact ih _ bindings st ffi s1'' s2'' hpre''
                                  | _ => rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre''
                                · simp only [hp, Bool.not_false, ↓reduceIte]; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                            all_goals (rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre')
                        | _ => dsimp only; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                    case all | any =>
                        cases rhs with
                        | closure params bodyOps =>
                            by_cases hp : params.size != 1
                            · simp only [hp, ↓reduceIte]; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                              apply R.bind_ok
                              · cases lhs <;> unfold quantifierItems <;> first | exact R.pure_ok _ hpre' | exact R.throw_ok _ hpre'
                              · intro items s1'' s2'' hpre''
                                apply R.bind_ok _ _ (hquant _ items params bodyOps bindings st ffi s1'' s2'' hpre'')
                                intro r s1''' s2''' hpre'''; exact ih (r :: stack') bindings st ffi s1''' s2''' hpre'''
                        | _ => dsimp only; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                    case tryOr =>
                        cases lhs with
                        | closure params bodyOps =>
                            by_cases hp : (!params.isEmpty || rhs.isClosure)
                            · simp only [hp, ↓reduceIte]; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                              apply R.bind_ok _ _ (R.tryOr_ok _ rhs (happly params bodyOps #[] bindings st ffi s1' s2' hpre'))
                              intro r s1'' s2'' hpre''; exact ih (r :: stack') bindings st ffi s1'' s2'' hpre''
                        | _ => dsimp only; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre'
                    all_goals
                      (cases evalBinarySimple _ lhs rhs st ffi with
                       | error e => rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok e hpre'
                       | ok v => rw [esM_pure_bind, esM_pure_bind]; exact ih (v :: stack') bindings st ffi s1' s2' hpre')
  exact ⟨hops, hquant⟩

private theorem evalOps_rel {maxSteps : Option UInt64} (R : EvalRel maxSteps) :
    ∀ (d : Nat) (ops : List Op) (stack : List Value) (bindings : ValueBindings)
      (st : SymbolTable) (ffi : FfiTable) (s1 s2 : UInt64),
      R.Pre s1 s2 →
      R.Post s1 s2
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s1)
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s2) := by
  intro d; induction d with
  | zero =>
      refine (evalOpsAux_rel_of_apply R 0 ?_).1
      intro params bodyOps args bindings st ffi s1 s2 hpre
      unfold applyClosureAux
      apply R.bind_ok _ _ (R.tick_ok hpre); intro _ s1' s2' hpre'
      cases bindClosureParams bindings params args with
      | error e => dsimp only; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok e hpre'
      | ok _ => dsimp only; rw [esM_pure_bind, esM_pure_bind]; exact R.throw_ok _ hpre'
  | succ d' ihd =>
      refine (evalOpsAux_rel_of_apply R (d' + 1) ?_).1
      intro params bodyOps args bindings st ffi s1 s2 hpre
      unfold applyClosureAux
      apply R.bind_ok _ _ (R.tick_ok hpre); intro _ s1' s2' hpre'
      cases bindClosureParams bindings params args with
      | error e => dsimp only; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok e hpre'
      | ok bindings' =>
          dsimp only; rw [esM_pure_bind, esM_pure_bind]
          apply R.bind_ok _ _ (ihd bodyOps.toList [] bindings' st ffi s1' s2' hpre')
          intro finalStack s1''' s2''' hpre'''
          exact R.finalStack "closureResult" finalStack hpre'''

private theorem evalWithSteps_rel {maxSteps : Option UInt64} (R : EvalRel maxSteps)
    (expr : Expression) (bindings : Bindings) (st : SymbolTable) (ffi : FfiTable)
    (s1 s2 : UInt64) (hpre : R.Pre s1 s2) :
    R.Post s1 s2
      (evalWithSteps expr bindings st ffi maxSteps s1)
      (evalWithSteps expr bindings st ffi maxSteps s2) := by
  unfold evalWithSteps; dsimp only
  cases Op.checkShadowingList (bindings.map (·.1)) expr.ops.toList with
  | error e =>
      cases e <;> (dsimp only; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok _ hpre)
  | ok _ =>
      dsimp only
      cases resolveBindings st bindings with
      | error e => dsimp only; rw [esM_throw_bind, esM_throw_bind]; exact R.throw_ok e hpre
      | ok valBindings =>
          dsimp only; rw [esM_pure_bind, esM_pure_bind]
          exact R.bind_ok _ _ (evalOps_rel R _ _ _ _ _ _ s1 s2 hpre)
            fun finalStack _ _ hpre' => R.finalStack "expressionResult" finalStack hpre'

/-! ### 2. Instantiation 1: Step Monotonicity -/

private def StepMonoPost (limit s : UInt64) {α : Type} : Except EvalError α × UInt64 → Prop
  | (.ok _, s') => s.toNat ≤ s'.toNat ∧ s'.toNat ≤ limit.toNat
  | (.error .tooManySteps, s') => s.toNat ≤ s'.toNat ∧ s'.toNat ≤ limit.toNat + 1
  | (.error _, s') => s.toNat ≤ s'.toNat ∧ s'.toNat ≤ limit.toNat

private def stepMonoRel (limit : UInt64) (hlim : limit.toNat + 1 < UInt64.size) :
    EvalRel (some limit) where
  Pre s1 s2 := s1 = s2 ∧ s1.toNat ≤ limit.toNat
  Post s1 _ r1 _ := StepMonoPost limit s1 r1
  pure_ok := fun _ h => ⟨Nat.le_refl _, h.2⟩
  throw_ok := fun e h => by cases e <;> exact ⟨Nat.le_refl _, by omega⟩
  tick_ok {s1 _} h := by
    rw [tickStep_run]; dsimp only
    have hadd := uint64_add_one_toNat s1 (by omega)
    split
    · exact ⟨by omega, by omega⟩
    · rename_i hle
      have : ¬ (limit.toNat < (s1 + 1).toNat) := fun hlt => hle (UInt64.lt_iff_toNat_lt.mpr hlt)
      exact ⟨by omega, by omega⟩
  bind_ok {α β s1 _} m f hm hf := by
    rw [esM_bind_run]
    cases hmr : m.run.run s1 with
    | mk res s' =>
        rw [hmr] at hm
        cases res with
        | error e => cases e <;> exact hm
        | ok a =>
            have h := hf a s' s' ⟨rfl, hm.2⟩
            cases hfr : (f a).run.run s' with
            | mk res2 s'' =>
                dsimp only; rw [hfr] at h ⊢
                cases res2 with
                | ok _ => exact ⟨Nat.le_trans hm.1 h.1, h.2⟩
                | error e => cases e <;> exact ⟨Nat.le_trans hm.1 h.1, h.2⟩
  tryOr_ok {s1 _} m _ hm := by
    dsimp only; rw [esM_tryCatch_run]
    cases hcr : m.run.run s1 with
    | mk res s'' =>
        rw [hcr] at hm
        cases res with
        | ok _ => exact hm
        | error e => cases e <;> exact hm

/-- **Theorem 1a (Expression Determinism)**: `Expr.evalWithSteps` is deterministic. -/
theorem expr_evalWithSteps_deterministic
    (expr : Expression) (bindings : Bindings) (st : SymbolTable) (ffi : FfiTable)
    (maxSteps : Option UInt64) (steps : UInt64) (r1 r2 : Except EvalError Value × UInt64)
    (h1 : evalWithSteps expr bindings st ffi maxSteps steps = r1)
    (h2 : evalWithSteps expr bindings st ffi maxSteps steps = r2) :
    r1 = r2 := by
  rw [← h1, ← h2]

/-- **Theorem 1b (Expression Step Monotonicity)**: under a non-wrapping step cap `some limit`,
    `Expr.evalWithSteps` never decreases the step counter (and stays `≤ limit` on success). -/
theorem expr_evalWithSteps_step_monotone
    (expr : Expression) (bindings : Bindings) (st : SymbolTable) (ffi : FfiTable)
    (limit steps : UInt64) (hlim : limit.toNat + 1 < UInt64.size) (hs : steps.toNat ≤ limit.toNat) :
    steps.toNat ≤ (evalWithSteps expr bindings st ffi (some limit) steps).2.toNat ∧
    (∀ v, (evalWithSteps expr bindings st ffi (some limit) steps).1 = .ok v →
      (evalWithSteps expr bindings st ffi (some limit) steps).2.toNat ≤ limit.toNat) := by
  have hmain := evalWithSteps_rel (stepMonoRel limit hlim) expr bindings st ffi steps steps ⟨rfl, hs⟩
  cases hr : evalWithSteps expr bindings st ffi (some limit) steps with
  | mk res s' =>
      rw [hr] at hmain
      cases res with
      | ok _ => exact ⟨hmain.1, fun _ _ => hmain.2⟩
      | error e => cases e <;> exact ⟨hmain.1, fun _ h => by cases h⟩

/-! ### 3. `tryOr` Error & Step Preservation -/

/-- **Theorem 1c (`tryOr` Never Swallows `.tooManySteps`)**: if the `tryOr` closure fails with
    `.tooManySteps`, `evalOpsAux` propagates `.tooManySteps` with the exact accumulated steps. -/
theorem expr_tryOr_never_catches_tooManySteps
    (depth : Nat) (rest : List Op) (bodyOps : Array Op) (rhs : Value) (stack' : List Value)
    (bindings : ValueBindings) (st : SymbolTable) (ffi : FfiTable)
    (maxSteps : Option UInt64) (s s1 s2 : UInt64)
    (hrhs : rhs.isClosure = false)
    (htick : (tickStep maxSteps).run.run s = (.ok (), s1))
    (hclosure : (applyClosureAux depth #[] bodyOps #[] bindings st ffi maxSteps).run.run s1 =
      (.error .tooManySteps, s2)) :
    (evalOpsAux depth (.binary .tryOr :: rest) (rhs :: .closure #[] bodyOps :: stack')
      bindings st ffi maxSteps).run.run s = (.error .tooManySteps, s2) := by
  unfold evalOpsAux
  rw [esM_bind_run, htick]; dsimp only
  simp only [Array.isEmpty_empty, Bool.not_true, hrhs, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [esM_bind_run, esM_tryCatch_run, hclosure]; rfl

/-- **Theorem 1d (`tryOr` Recovers Non-Step Errors Preserving Steps)**: if the `tryOr` closure
    fails with any `EvalError` other than `.tooManySteps`, `tryOr` pushes `rhs` and preserves
    the exact step counter `s2` accumulated inside the failing closure. -/
theorem expr_tryOr_recovers_preserving_steps
    (depth : Nat) (bodyOps : Array Op) (rhs : Value) (stack' : List Value)
    (bindings : ValueBindings) (st : SymbolTable) (ffi : FfiTable)
    (maxSteps : Option UInt64) (s s1 s2 : UInt64) (e : EvalError)
    (hne : e ≠ .tooManySteps)
    (hrhs : rhs.isClosure = false)
    (htick : (tickStep maxSteps).run.run s = (.ok (), s1))
    (hclosure : (applyClosureAux depth #[] bodyOps #[] bindings st ffi maxSteps).run.run s1 =
      (.error e, s2)) :
    (evalOpsAux depth [.binary .tryOr] (rhs :: .closure #[] bodyOps :: stack')
      bindings st ffi maxSteps).run.run s = (.ok (rhs :: stack'), s2) := by
  unfold evalOpsAux
  rw [esM_bind_run, htick]; dsimp only
  simp only [Array.isEmpty_empty, Bool.not_true, hrhs, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [esM_bind_run, esM_tryCatch_run, hclosure]
  cases e with
  | tooManySteps => exact absurd rfl hne
  | _ => simp only [esM_pure_run, evalOpsAux.eq_1]

/-! ### 4. Instantiation 2: Step-Shift Preservation -/

private def EvalShiftPost (maxSteps : Option UInt64) {α : Type} :
    (Except EvalError α × UInt64) → (Except EvalError α × UInt64) → Prop
  | (_, _), (.error .tooManySteps, _) => True
  | (.ok a1, s1'), (.ok a2, s2') => a1 = a2 ∧ StepRel maxSteps s1' s2'
  | (.error e1, s1'), (.error e2, s2') => e1 = e2 ∧ StepRel maxSteps s1' s2'
  | _, _ => False

private def evalShiftRel (maxSteps : Option UInt64) : EvalRel maxSteps where
  Pre := StepRel maxSteps
  Post _ _ r1 r2 := EvalShiftPost maxSteps r1 r2
  pure_ok := fun _ h => ⟨rfl, h⟩
  throw_ok := fun e h => by cases e <;> first | trivial | exact ⟨rfl, h⟩
  tick_ok {s1 s2} hrel := by
    rw [tickStep_run, tickStep_run]
    cases maxSteps with
    | none => exact ⟨rfl, trivial⟩
    | some limit =>
        dsimp only
        obtain ⟨himp, hstep⟩ := tick_shift_arith hrel
        by_cases h2 : s2 + 1 > limit
        · by_cases h1 : s1 + 1 > limit <;> simp [h1, h2, EvalShiftPost]
        · have h1 : ¬ (s1 + 1 > limit) := fun h => h2 (himp h)
          simp only [h1, h2, ↓reduceIte]
          exact ⟨rfl, hstep h2⟩
  bind_ok {α β s1 s2} m f hm hf := by
    rw [esM_bind_run, esM_bind_run]
    cases h1 : m.run.run s1 with
    | mk r1 s1' =>
      cases h2 : m.run.run s2 with
      | mk r2 s2' =>
        rw [h1, h2] at hm
        cases r2 with
        | error e2 =>
            cases e2 with
            | tooManySteps => cases r1 <;> trivial
            | _ => cases r1 with | ok _ => exact False.elim hm | error _ => exact hm
        | ok a2 =>
            cases r1 with
            | error _ => exact False.elim hm
            | ok a1 => rcases hm with ⟨rfl, hrel⟩; exact hf a1 s1' s2' hrel
  tryOr_ok {s1 s2} m _ hc := by
    dsimp only; rw [esM_tryCatch_run, esM_tryCatch_run]
    cases h1 : m.run.run s1 with
    | mk r1 s1'' =>
      cases h2 : m.run.run s2 with
      | mk r2 s2'' =>
        rw [h1, h2] at hc
        cases r2 with
        | ok _ => cases r1 with | ok _ => exact hc | error _ => exact False.elim hc
        | error e2 =>
            cases e2 with
            | tooManySteps => cases r1 with | ok _ => trivial | error e1 => cases e1 <;> trivial
            | _ => cases r1 with
              | ok _ => exact False.elim hc
              | error _ => rcases hc with ⟨rfl, hrel''⟩; exact ⟨rfl, hrel''⟩

theorem evalBoolWithSteps_shift (expr : Expression) (bindings : Bindings)
    (st : SymbolTable) (ffi : FfiTable) (maxSteps : Option UInt64) (s1 s2 : UInt64)
    (hrel : StepRel maxSteps s1 s2) (b : Bool) (s2' : UInt64)
    (h2 : evalBoolWithSteps expr bindings st ffi maxSteps s2 = (.ok b, s2')) :
    ∃ s1', evalBoolWithSteps expr bindings st ffi maxSteps s1 = (.ok b, s1') ∧
      StepRel maxSteps s1' s2' := by
  have hval := evalWithSteps_rel (evalShiftRel maxSteps) expr bindings st ffi s1 s2 hrel
  unfold evalBoolWithSteps at h2 ⊢
  cases hr2 : evalWithSteps expr bindings st ffi maxSteps s2 with
  | mk res2 s2'' =>
      rw [hr2] at h2 hval
      cases res2 with
      | error _ => cases h2
      | ok v2 =>
          cases v2 with
          | bool b2 =>
              rcases Prod.mk.inj h2 with ⟨hb, rfl⟩; cases hb
              cases hr1 : evalWithSteps expr bindings st ffi maxSteps s1 with
              | mk res1 s1'' =>
                  rw [hr1] at hval
                  cases res1 with
                  | error _ => exact False.elim hval
                  | ok v1 => rcases hval with ⟨rfl, hrel'⟩; exact ⟨s1'', rfl, hrel'⟩
          | _ => cases h2

theorem evalRuleExpressions_cons_run (e : Expression) (rest : List Expression)
    (bindings : Bindings) (st : SymbolTable) (ffi : FfiTable)
    (maxSteps : Option UInt64) (s : UInt64) :
    (evalRuleExpressions (e :: rest) bindings st ffi maxSteps).run.run s =
      match Expr.evalBoolWithSteps e bindings st ffi maxSteps s with
      | (.ok true, sa) => (evalRuleExpressions rest bindings st ffi maxSteps).run.run sa
      | (.ok false, sa) => (.ok false, sa)
      | (.error .tooManySteps, sa) => (.error .tooManySteps, sa)
      | (.error err, sa) => (.error (.exprError err), sa) := by
  have h1 : (evalRuleExpressions (e :: rest) bindings st ffi maxSteps).run.run s =
      (match (Expr.evalBoolWithSteps e bindings st ffi maxSteps s).1 with
      | .ok true => evalRuleExpressions rest bindings st ffi maxSteps
      | .ok false => pure false
      | .error .tooManySteps => throw RunError.tooManySteps
      | .error err => throw (RunError.exprError err)).run.run
        (Expr.evalBoolWithSteps e bindings st ffi maxSteps s).2 := rfl
  rw [h1]
  cases Expr.evalBoolWithSteps e bindings st ffi maxSteps s with
  | mk res sa => cases res with | ok b => cases b <;> rfl | error err => cases err <;> rfl

theorem evalRuleExpressions_shift (exprs : List Expression) (bindings : Bindings)
    (st : SymbolTable) (ffi : FfiTable) (maxSteps : Option UInt64) (s1 s2 : UInt64)
    (hrel : StepRel maxSteps s1 s2) (b : Bool) (s2' : UInt64)
    (h2 : (evalRuleExpressions exprs bindings st ffi maxSteps).run.run s2 = (.ok b, s2')) :
    ∃ s1', (evalRuleExpressions exprs bindings st ffi maxSteps).run.run s1 = (.ok b, s1') ∧
      StepRel maxSteps s1' s2' := by
  induction exprs generalizing s1 s2 with
  | nil =>
      simp only [evalRuleExpressions, esM_pure_run] at h2 ⊢
      rcases Prod.mk.inj h2 with ⟨hb, rfl⟩; cases hb; exact ⟨s1, rfl, hrel⟩
  | cons e rest ih =>
      rw [evalRuleExpressions_cons_run] at h2 ⊢
      cases he2 : Expr.evalBoolWithSteps e bindings st ffi maxSteps s2 with
      | mk re2 s2a =>
          rw [he2] at h2
          cases re2 with
          | error err => cases err <;> cases h2
          | ok eb =>
              obtain ⟨s1a, he1, hrela⟩ := evalBoolWithSteps_shift e bindings st ffi maxSteps s1 s2 hrel eb s2a he2
              rw [he1]
              cases eb with
              | false => rcases Prod.mk.inj h2 with ⟨hb, rfl⟩; cases hb; exact ⟨s1a, rfl, hrela⟩
              | true => exact ih s1a s2a hrela h2

theorem evalRuleExpressions_monotone (exprs : List Expression) (bindings : Bindings)
    (st : SymbolTable) (ffi : FfiTable) (maxSteps : Option UInt64) (s : UInt64)
    (hcap : StepCapOk maxSteps s) (b : Bool) (s' : UInt64)
    (h : (evalRuleExpressions exprs bindings st ffi maxSteps).run.run s = (.ok b, s')) :
    StepRel maxSteps s s' := by
  induction exprs generalizing s with
  | nil =>
      simp only [evalRuleExpressions, esM_pure_run] at h
      rcases Prod.mk.inj h with ⟨_, rfl⟩; exact hcap
  | cons e rest ih =>
      rw [evalRuleExpressions_cons_run] at h
      cases he : Expr.evalBoolWithSteps e bindings st ffi maxSteps s with
      | mk re sa =>
          rw [he] at h
          cases re with
          | error err => cases err <;> cases h
          | ok eb =>
              have hmono : StepRel maxSteps s sa := by
                cases maxSteps with
                | none => trivial
                | some limit =>
                    rcases hcap with ⟨hlim, _, hs⟩
                    have hm := expr_evalWithSteps_step_monotone e bindings st ffi limit s hlim hs
                    unfold evalBoolWithSteps at he
                    cases hw : evalWithSteps e bindings st ffi (some limit) s with
                    | mk rv sw =>
                        rw [hw] at he hm
                        cases rv with
                        | error _ => cases he
                        | ok v => cases v with
                          | bool _ => rcases Prod.mk.inj he with ⟨_, rfl⟩; exact ⟨hlim, hm.1, hm.2 _ rfl⟩
                          | _ => cases he
              cases eb with
              | false => rcases Prod.mk.inj h with ⟨_, rfl⟩; exact hmono
              | true => exact StepRel.trans hmono (ih sa (StepRel.capRight hmono) h)

end BiscuitProofs.Datalog
