import Biscuit.Datalog.World

/-!
  BiscuitProofs/Datalog/Monotonicity.lean

  Formal soundness and attenuation-monotonicity proofs directly over `Biscuit.Datalog.{Ast,Expr,World}`:
  1. Expression determinism, step monotonicity, and `tryOr` error/step preservation
  2. Origin provenance soundness across `World.runRules`
  3. Fact non-escalation for attenuation blocks (`k ≥ 1`)
  4. Authority scope isolation (`evalCheck`, `evalPolicies`, `query`, `runRules`)
  5. Attenuation monotonicity (`attenuation_monotonicity`)
-/

namespace BiscuitProofs.Datalog

open Biscuit.Datalog
open Biscuit.Datalog.Expr
open Biscuit.Format
open Biscuit.Crypto

/-! ### Section 1: Origin-Set Algebra & Trusted Origins -/

/-- The canonical authority trust set `{.authorizer, .block 0}`. -/
def authorityTrustedOrigins : TrustedOrigins :=
  { origins := #[.authorizer, .block 0] }

/-- Filtered view of `facts` visible under `trusted`. -/
def trustedSlice (trusted : TrustedOrigins) (facts : Array TaggedFact) : List TaggedFact :=
  facts.toList.filter fun tf => trusted.trusts tf.origins

theorem compareOrigin_eq_iff (a b : Origin) : compareOrigin a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [compareOrigin]

theorem mem_insertSortedBy_iff {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ x y, cmp x y = .eq → x = y) (x z : α) (l : List α) :
    z ∈ insertSortedBy cmp false x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSortedBy]
  | cons y ys ih =>
      simp only [insertSortedBy]
      cases hc : cmp x y with
      | lt => simp
      | eq =>
          have hxy : x = y := hcmp x y hc
          subst hxy
          simp
      | gt =>
          simp only [List.mem_cons, ih]
          grind

theorem mem_sortDedupBy_iff {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ x y, cmp x y = .eq → x = y) (z : α) (xs : Array α) :
    z ∈ (sortDedupBy cmp xs false).toList ↔ z ∈ xs.toList := by
  unfold sortDedupBy
  have hfold : ∀ (l : List α) (acc : List α),
      z ∈ l.foldl (fun a x => insertSortedBy cmp false x a) acc ↔ z ∈ l ∨ z ∈ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, mem_insertSortedBy_iff cmp hcmp, List.mem_cons]
        grind
  rw [← Array.foldl_toList]
  change z ∈ xs.toList.foldl (fun a x => insertSortedBy cmp false x a) [] ↔ z ∈ xs.toList
  rw [hfold]
  simp

theorem mem_insertOrigin_iff (o z : Origin) (os : Array Origin) :
    z ∈ (insertOrigin o os).toList ↔ z = o ∨ z ∈ os.toList := by
  unfold insertOrigin
  change z ∈ insertSortedBy compareOrigin false o os.toList ↔ z = o ∨ z ∈ os.toList
  exact mem_insertSortedBy_iff compareOrigin (fun x y h => (compareOrigin_eq_iff x y).mp h) o z os.toList

theorem mem_insertOrigin_self (o : Origin) (os : Array Origin) :
    o ∈ (insertOrigin o os).toList :=
  (mem_insertOrigin_iff o o os).mpr (.inl rfl)

theorem mem_canonicalizeOrigins_iff (z : Origin) (os : Array Origin) :
    z ∈ (canonicalizeOrigins os).toList ↔ z ∈ os.toList :=
  mem_sortDedupBy_iff compareOrigin (fun x y h => (compareOrigin_eq_iff x y).mp h) z os

theorem mem_unionOrigins_iff (z : Origin) (a b : Array Origin) :
    z ∈ (unionOrigins a b).toList ↔ z ∈ a.toList ∨ z ∈ b.toList := by
  unfold unionOrigins
  have hfold : ∀ (l : List Origin) (acc : Array Origin),
      z ∈ (l.foldl (fun a o => insertOrigin o a) acc).toList ↔ z ∈ l ∨ z ∈ acc.toList := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons o rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, mem_insertOrigin_iff, List.mem_cons]
        grind
  rw [← Array.foldl_toList, hfold, mem_canonicalizeOrigins_iff]
  grind

instance : LawfulBEq Origin where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, instBEqOrigin.beq] at h ⊢
    exact h
  rfl {a} := by
    cases a <;> simp [BEq.beq, instBEqOrigin.beq]

theorem array_contains_iff_mem {α : Type} [BEq α] [LawfulBEq α] (xs : Array α) (x : α) :
    xs.contains x = true ↔ x ∈ xs.toList := by
  rw [Array.contains_iff_mem, Array.mem_toList_iff]

theorem originsSubset_iff (sub sup : Array Origin) :
    originsSubset sub sup = true ↔ ∀ o ∈ sub.toList, o ∈ sup.toList := by
  unfold originsSubset
  rw [Array.all_eq_true]
  constructor
  · intro h o ho
    have hmem : o ∈ sub := Array.mem_toList_iff.mp ho
    have ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hmem
    rw [← heq]
    exact (array_contains_iff_mem sup _).mp (h i hi)
  · intro h i hi
    apply (array_contains_iff_mem sup _).mpr
    exact h sub[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

theorem trusts_iff (t : TrustedOrigins) (os : Array Origin) :
    t.trusts os = true ↔ ∀ o ∈ os.toList, o ∈ t.origins.toList :=
  originsSubset_iff os t.origins

theorem not_trusts_of_untrusted_mem (t : TrustedOrigins) (os : Array Origin) (o : Origin)
    (hmem : o ∈ os.toList) (huntrusted : o ∉ t.origins.toList) :
    t.trusts os = false := by
  cases h : t.trusts os with
  | false => rfl
  | true => exact absurd ((trusts_iff t os).mp h o hmem) huntrusted

theorem authority_not_trusts_block_ge_one (os : Array Origin) (k : Nat) (hk : k ≥ 1)
    (hmem : Origin.block k ∈ os.toList) :
    authorityTrustedOrigins.trusts os = false := by
  apply not_trusts_of_untrusted_mem authorityTrustedOrigins os (.block k) hmem
  simp [authorityTrustedOrigins]
  omega

theorem resolveTrustedOrigins_authorizer_default
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey)) :
    resolveTrustedOrigins .authorizer #[] #[] pkTable extKeys = authorityTrustedOrigins := rfl

theorem resolveTrustedOrigins_authority_block_default
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey)) :
    resolveTrustedOrigins (.block 0) #[] #[] pkTable extKeys = authorityTrustedOrigins := rfl

theorem resolveTrustedOrigins_authorizer_explicit
    (blockScopes : Array Scope) (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey)) :
    resolveTrustedOrigins .authorizer #[.authority] blockScopes pkTable extKeys = authorityTrustedOrigins := rfl

theorem resolveTrustedOrigins_authority_block_explicit
    (blockScopes : Array Scope) (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey)) :
    resolveTrustedOrigins (.block 0) #[.authority] blockScopes pkTable extKeys = authorityTrustedOrigins := rfl

/-- An authority-scoped rule/query is one whose resolved trusted origins equal `{.authorizer, .block 0}`. -/
def IsAuthorityScoped (origin : Origin) (ruleScopes blockScopes : Array Scope)
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey)) : Prop :=
  resolveTrustedOrigins origin ruleScopes blockScopes pkTable extKeys = authorityTrustedOrigins

/-! ### Section 2: Expression Determinism, Step Monotonicity, & `tryOr` Semantics -/

/-- Step-counter relation parameterized by `maxSteps`:
    * `none`: unconstrained (no step cap can ever fail).
    * `some limit`: `limit + 1 < 2^64` (no `UInt64` wraparound) and `s1 ≤ s2 ≤ limit`. -/
def StepRel (maxSteps : Option UInt64) (s1 s2 : UInt64) : Prop :=
  match maxSteps with
  | none => True
  | some limit => limit.toNat + 1 < UInt64.size ∧ s1.toNat ≤ s2.toNat ∧ s2.toNat ≤ limit.toNat

/-- Single-run step-bound validity (no `UInt64` wraparound and `s ≤ limit`). -/
def StepCapOk (maxSteps : Option UInt64) (s : UInt64) : Prop :=
  StepRel maxSteps s s

theorem StepRel.trans {maxSteps : Option UInt64} {a b c : UInt64}
    (hab : StepRel maxSteps a b) (hbc : StepRel maxSteps b c) : StepRel maxSteps a c := by
  cases maxSteps with
  | none => trivial
  | some _ => exact ⟨hab.1, Nat.le_trans hab.2.1 hbc.2.1, hbc.2.2⟩

theorem StepRel.capRight {maxSteps : Option UInt64} {a b : UInt64}
    (hab : StepRel maxSteps a b) : StepCapOk maxSteps b := by
  cases maxSteps with
  | none => trivial
  | some _ => exact ⟨hab.1, Nat.le_refl _, hab.2.2⟩

theorem StepRel.capLeft {maxSteps : Option UInt64} {a b : UInt64}
    (hab : StepRel maxSteps a b) : StepCapOk maxSteps a := by
  cases maxSteps with
  | none => trivial
  | some _ => exact ⟨hab.1, Nat.le_refl _, Nat.le_trans hab.2.1 hab.2.2⟩

theorem uint64_add_one_toNat (s : UInt64) (h : s.toNat + 1 < UInt64.size) :
    (s + 1).toNat = s.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h]

private theorem tickStep_run (maxSteps : Option UInt64) (s : UInt64) :
    (tickStep maxSteps).run.run s =
      match maxSteps with
      | none => (.ok (), s + 1)
      | some limit => if s + 1 > limit then (.error .tooManySteps, s + 1) else (.ok (), s + 1) := by
  cases maxSteps with
  | none => rfl
  | some limit =>
      unfold tickStep
      by_cases h : s + 1 > limit <;>
        simp [h, bind, pure, get, set, getThe, throw, throwThe, MonadStateOf.get, MonadStateOf.set,
          MonadExceptOf.throw, liftM, MonadLift.monadLift, monadLift, ExceptT.run, ExceptT.bind,
          ExceptT.bindCont, ExceptT.pure, ExceptT.lift, ExceptT.mk, StateT.run, StateT.bind,
          StateT.pure, StateT.map, StateT.get, StateT.set, Functor.map]

private theorem tickWorldStep_run (maxSteps : Option UInt64) (s : UInt64) :
    (tickWorldStep maxSteps).run.run s =
      match maxSteps with
      | none => (.ok (), s + 1)
      | some limit => if s + 1 > limit then (.error .tooManySteps, s + 1) else (.ok (), s + 1) := by
  cases maxSteps with
  | none => rfl
  | some limit =>
      unfold tickWorldStep
      by_cases h : s + 1 > limit <;>
        simp [h, bind, pure, get, set, getThe, throw, throwThe, MonadStateOf.get, MonadStateOf.set,
          MonadExceptOf.throw, liftM, MonadLift.monadLift, monadLift, ExceptT.run, ExceptT.bind,
          ExceptT.bindCont, ExceptT.pure, ExceptT.lift, ExceptT.mk, StateT.run, StateT.bind,
          StateT.pure, StateT.map, StateT.get, StateT.set, Functor.map]

private theorem evalM_bind_run {α β : Type} (m : EvalM α) (f : α → EvalM β) (s : UInt64) :
    (m >>= f).run.run s =
      match m.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind, StateT.run]
  cases m s with
  | mk r s' => cases r <;> rfl

private theorem evalM_pure_run {α : Type} (a : α) (s : UInt64) :
    (pure a : EvalM α).run.run s = (.ok a, s) := rfl

private theorem evalM_throw_run {α : Type} (e : EvalError) (s : UInt64) :
    (throw e : EvalM α).run.run s = (.error e, s) := rfl

private theorem evalM_pure_bind {α β : Type} (a : α) (f : α → EvalM β) (s : UInt64) :
    (pure a >>= f).run.run s = (f a).run.run s := by
  rw [evalM_bind_run]; rfl

private theorem evalM_throw_bind {α β : Type} (e : EvalError) (f : α → EvalM β) (s : UInt64) :
    (throw e >>= f).run.run s = (.error e, s) := by
  rw [evalM_bind_run]; rfl

private theorem evalM_tryCatch_run {α : Type} (m : EvalM α) (h : EvalError → EvalM α) (s : UInt64) :
    (tryCatch m h).run.run s =
      match m.run.run s with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => (h e).run.run s' := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.run,
    ExceptT.mk, bind, pure, StateT.bind, StateT.run]
  cases m s with
  | mk r s' => cases r <;> rfl

private theorem worldM_bind_run {α β : Type} (m : WorldM α) (f : α → WorldM β) (s : UInt64) :
    (m >>= f).run.run s =
      match m.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind, StateT.run]
  cases m s with
  | mk r s' => cases r <;> rfl

private theorem worldM_map_run {α β : Type} (f : α → β) (m : WorldM α) (s : UInt64) :
    (f <$> m).run.run s =
      match m.run.run s with
      | (.ok a, s') => (.ok (f a), s')
      | (.error e, s') => (.error e, s') := by
  simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, bind, pure, StateT.bind, StateT.run]
  cases m s with
  | mk r s' => cases r <;> rfl

private theorem worldM_pure_run {α : Type} (a : α) (s : UInt64) :
    (pure a : WorldM α).run.run s = (.ok a, s) := rfl

private theorem worldM_throw_run {α : Type} (e : RunError) (s : UInt64) :
    (throw e : WorldM α).run.run s = (.error e, s) := rfl

private theorem worldM_pure_bind {α β : Type} (a : α) (f : α → WorldM β) (s : UInt64) :
    (pure a >>= f).run.run s = (f a).run.run s := by
  rw [worldM_bind_run]; rfl

private theorem worldM_throw_bind {α β : Type} (e : RunError) (f : α → WorldM β) (s : UInt64) :
    (throw e >>= f).run.run s = (.error e, s) := by
  rw [worldM_bind_run]; rfl

private theorem worldM_bind_elim {α β : Type} (m : WorldM α) (post : α → WorldM β)
    (s : UInt64) (b : β) (s' : UInt64)
    (h : (m >>= post).run.run s = (.ok b, s')) :
    ∃ a sa, m.run.run s = (.ok a, sa) ∧ (post a).run.run sa = (.ok b, s') := by
  rw [worldM_bind_run] at h
  cases hm : m.run.run s with
  | mk r sa =>
      rw [hm] at h
      cases r with
      | error _ => cases h
      | ok a => exact ⟨a, sa, rfl, h⟩

private theorem worldM_bind_intro {α β : Type} (m : WorldM α) (post : α → WorldM β)
    (s sa s' : UInt64) (a : α) (b : β)
    (hm : m.run.run s = (.ok a, sa)) (hp : (post a).run.run sa = (.ok b, s')) :
    (m >>= post).run.run s = (.ok b, s') := by
  rw [worldM_bind_run, hm]
  exact hp

private def matchCtrlVal {α : Type} : MatchControl α → α
  | .cont a => a
  | .stop a => a

/-- Mutual step-monotonicity invariant for `(evalOpsAux, applyClosureAux, evalQuantifierLoop)`:
    under `maxSteps = some limit` (`limit + 1 < 2^64`) and `s ≤ limit`, the step counter is
    non-decreasing and stays `≤ limit` whenever no `.tooManySteps` error occurred. -/
private def StepMonoPost (limit s : UInt64) {α : Type} : Except EvalError α × UInt64 → Prop
  | (.ok _, s') => s.toNat ≤ s'.toNat ∧ s'.toNat ≤ limit.toNat
  | (.error .tooManySteps, s') => s.toNat ≤ s'.toNat ∧ s'.toNat ≤ limit.toNat + 1
  | (.error _, s') => s.toNat ≤ s'.toNat ∧ s'.toNat ≤ limit.toNat

private theorem tickStep_stepMono (limit s : UInt64)
    (hlim : limit.toNat + 1 < UInt64.size) (hs : s.toNat ≤ limit.toNat) :
    StepMonoPost limit s ((tickStep (some limit)).run.run s) := by
  rw [tickStep_run]
  dsimp only
  have hadd : (s + 1).toNat = s.toNat + 1 := uint64_add_one_toNat s (by omega)
  split
  · exact ⟨by omega, by omega⟩
  · rename_i hle
    have : ¬ (limit.toNat < (s + 1).toNat) := fun hlt => hle (UInt64.lt_iff_toNat_lt.mpr hlt)
    exact ⟨by omega, by omega⟩

private theorem evalM_bind_stepMono {α β : Type} (limit s : UInt64)
    (m : EvalM α) (f : α → EvalM β)
    (hm : StepMonoPost limit s (m.run.run s))
    (hf : ∀ a s', s.toNat ≤ s'.toNat → s'.toNat ≤ limit.toNat → StepMonoPost limit s' ((f a).run.run s')) :
    StepMonoPost limit s ((m >>= f).run.run s) := by
  rw [evalM_bind_run]
  cases hmr : m.run.run s with
  | mk res s' =>
      rw [hmr] at hm
      cases res with
      | error e =>
          dsimp only
          cases e <;> exact hm
      | ok a =>
          dsimp only
          rcases hm with ⟨hle1, hle2⟩
          have h := hf a s' hle1 hle2
          cases hfr : (f a).run.run s' with
          | mk res2 s'' =>
              rw [hfr] at h
              cases res2 with
              | ok _ => exact ⟨Nat.le_trans hle1 h.1, h.2⟩
              | error e => cases e <;> exact ⟨Nat.le_trans hle1 h.1, h.2⟩

private theorem evalM_pure_stepMono {α : Type} (limit s : UInt64) (a : α) (hs : s.toNat ≤ limit.toNat) :
    StepMonoPost limit s ((pure a : EvalM α).run.run s) :=
  ⟨Nat.le_refl _, hs⟩

private theorem evalM_throw_stepMono {α : Type} (limit s : UInt64) (e : EvalError) (hs : s.toNat ≤ limit.toNat) :
    StepMonoPost limit s ((throw e : EvalM α).run.run s) := by
  cases e <;> exact ⟨Nat.le_refl _, by omega⟩

private theorem evalOpsAux_stepMono_of_apply (limit : UInt64) (hlim : limit.toNat + 1 < UInt64.size)
    (d : Nat)
    (happly : ∀ params bodyOps args bindings st ffi s, s.toNat ≤ limit.toNat →
      StepMonoPost limit s ((applyClosureAux d params bodyOps args bindings st ffi (some limit)).run.run s)) :
    (∀ ops stack bindings st ffi s, s.toNat ≤ limit.toNat →
      StepMonoPost limit s ((evalOpsAux d ops stack bindings st ffi (some limit)).run.run s)) ∧
    (∀ isAll items params bodyOps bindings st ffi s, s.toNat ≤ limit.toNat →
      StepMonoPost limit s ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi (some limit)).run.run s)) := by
  have hquant : ∀ isAll items params bodyOps bindings st ffi s, s.toNat ≤ limit.toNat →
      StepMonoPost limit s ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi (some limit)).run.run s) := by
    intro isAll items
    induction items with
    | nil =>
        intro params bodyOps bindings st ffi s hs
        unfold evalQuantifierLoop
        exact evalM_pure_stepMono limit s _ hs
    | cons item more ih =>
        intro params bodyOps bindings st ffi s hs
        unfold evalQuantifierLoop
        apply evalM_bind_stepMono limit s _ _ (happly params bodyOps #[item] bindings st ffi s hs)
        intro res s' _ hs'
        cases res with
        | bool b =>
            cases isAll <;> cases b <;> first
              | exact evalM_pure_stepMono limit s' _ hs'
              | exact ih params bodyOps bindings st ffi s' hs'
        | _ => exact evalM_throw_stepMono limit s' _ hs'
  have hops : ∀ ops stack bindings st ffi s, s.toNat ≤ limit.toNat →
      StepMonoPost limit s ((evalOpsAux d ops stack bindings st ffi (some limit)).run.run s) := by
    intro ops
    induction ops with
    | nil =>
        intro stack bindings st ffi s hs
        unfold evalOpsAux
        exact evalM_pure_stepMono limit s _ hs
    | cons op rest ih =>
        intro stack bindings st ffi s hs
        unfold evalOpsAux
        cases op with
        | value t =>
            dsimp only
            cases Value.ofTerm st bindings t with
            | error e =>
                apply evalM_bind_stepMono limit s _ _ (evalM_throw_stepMono limit s e hs)
                intro v s' _ hs'; exact ih (v :: stack) bindings st ffi s' hs'
            | ok v =>
                apply evalM_bind_stepMono limit s _ _ (evalM_pure_stepMono limit s v hs)
                intro v' s' _ hs'; exact ih (v' :: stack) bindings st ffi s' hs'
        | closure params bodyOps =>
            exact ih (.closure params bodyOps :: stack) bindings st ffi s hs
        | unary u =>
            apply evalM_bind_stepMono limit s _ _ (tickStep_stepMono limit s hlim hs)
            intro _ s' _ hs'
            cases stack with
            | nil => exact evalM_throw_stepMono limit s' _ hs'
            | cons v stack' =>
                dsimp only
                cases evalUnary u v st ffi with
                | error e =>
                    apply evalM_bind_stepMono limit s' _ _ (evalM_throw_stepMono limit s' e hs')
                    intro r s'' _ hs''; exact ih (r :: stack') bindings st ffi s'' hs''
                | ok r =>
                    apply evalM_bind_stepMono limit s' _ _ (evalM_pure_stepMono limit s' r hs')
                    intro r' s'' _ hs''; exact ih (r' :: stack') bindings st ffi s'' hs''
        | binary b =>
            apply evalM_bind_stepMono limit s _ _ (tickStep_stepMono limit s hlim hs)
            intro _ s' _ hs'
            cases stack with
            | nil => exact evalM_throw_stepMono limit s' _ hs'
            | cons rhs stack1 =>
                cases stack1 with
                | nil => exact evalM_throw_stepMono limit s' _ hs'
                | cons lhs stack' =>
                    cases b <;> dsimp only
                    case lazyAnd =>
                        cases lhs with
                        | bool lb =>
                            cases lb <;> cases rhs <;> dsimp only
                            case false.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, ↓reduceIte]; rw [evalM_pure_bind]; exact ih _ bindings st ffi s' hs'
                                · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                            case true.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  apply evalM_bind_stepMono limit s' _ _ (happly params bodyOps #[] bindings st ffi s' hs')
                                  intro v s'' _ hs''
                                  cases v with
                                  | bool b2 => rw [evalM_pure_bind]; exact ih _ bindings st ffi s'' hs''
                                  | _ => rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s'' _ hs''
                                · simp only [hp, Bool.not_false, ↓reduceIte]; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                            all_goals (rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs')
                        | _ => dsimp only; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                    case lazyOr =>
                        cases lhs with
                        | bool lb =>
                            cases lb <;> cases rhs <;> dsimp only
                            case true.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, ↓reduceIte]; rw [evalM_pure_bind]; exact ih _ bindings st ffi s' hs'
                                · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                            case false.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  apply evalM_bind_stepMono limit s' _ _ (happly params bodyOps #[] bindings st ffi s' hs')
                                  intro v s'' _ hs''
                                  cases v with
                                  | bool b2 => rw [evalM_pure_bind]; exact ih _ bindings st ffi s'' hs''
                                  | _ => rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s'' _ hs''
                                · simp only [hp, Bool.not_false, ↓reduceIte]; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                            all_goals (rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs')
                        | _ => dsimp only; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                    case all =>
                        cases rhs with
                        | closure params bodyOps =>
                            by_cases hp : params.size != 1
                            · simp only [hp, ↓reduceIte]; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                              apply evalM_bind_stepMono limit s'
                              · cases lhs <;> unfold quantifierItems <;> first | exact evalM_pure_stepMono limit s' _ hs' | exact evalM_throw_stepMono limit s' _ hs'
                              · intro items s'' _ hs''
                                apply evalM_bind_stepMono limit s'' _ _ (hquant true items params bodyOps bindings st ffi s'' hs'')
                                intro r s''' _ hs'''; exact ih (r :: stack') bindings st ffi s''' hs'''
                        | _ => dsimp only; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                    case any =>
                        cases rhs with
                        | closure params bodyOps =>
                            by_cases hp : params.size != 1
                            · simp only [hp, ↓reduceIte]; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                              apply evalM_bind_stepMono limit s'
                              · cases lhs <;> unfold quantifierItems <;> first | exact evalM_pure_stepMono limit s' _ hs' | exact evalM_throw_stepMono limit s' _ hs'
                              · intro items s'' _ hs''
                                apply evalM_bind_stepMono limit s'' _ _ (hquant false items params bodyOps bindings st ffi s'' hs'')
                                intro r s''' _ hs'''; exact ih (r :: stack') bindings st ffi s''' hs'''
                        | _ => dsimp only; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                    case tryOr =>
                        cases lhs with
                        | closure params bodyOps =>
                            by_cases hp : (!params.isEmpty || rhs.isClosure)
                            · simp only [hp, ↓reduceIte]; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                              apply evalM_bind_stepMono limit s'
                              · rw [evalM_tryCatch_run]
                                have hc := happly params bodyOps #[] bindings st ffi s' hs'
                                cases hcr : (applyClosureAux d params bodyOps #[] bindings st ffi (some limit)).run.run s' with
                                | mk res s'' =>
                                    rw [hcr] at hc
                                    cases res with
                                    | ok _ => exact hc
                                    | error e =>
                                        cases e with
                                        | tooManySteps => exact hc
                                        | _ => exact hc
                              · intro r s'' _ hs''; exact ih (r :: stack') bindings st ffi s'' hs''
                        | _ => dsimp only; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' _ hs'
                    all_goals
                      (cases evalBinarySimple _ lhs rhs st ffi with
                       | error e => rw [evalM_throw_bind]; exact evalM_throw_stepMono limit s' e hs'
                       | ok v => rw [evalM_pure_bind]; exact ih (v :: stack') bindings st ffi s' hs')
  exact ⟨hops, hquant⟩

private theorem evalOps_stepMono (limit : UInt64) (hlim : limit.toNat + 1 < UInt64.size) :
    ∀ (d : Nat) (ops : List Op) (stack : List Value) (bindings : ValueBindings)
      (st : SymbolTable) (ffi : FfiTable) (s : UInt64),
      s.toNat ≤ limit.toNat →
      StepMonoPost limit s ((evalOpsAux d ops stack bindings st ffi (some limit)).run.run s) := by
  intro d
  induction d with
  | zero =>
      refine (evalOpsAux_stepMono_of_apply limit hlim 0 ?_).1
      intro params bodyOps args bindings st ffi s hs
      unfold applyClosureAux
      apply evalM_bind_stepMono limit s _ _ (tickStep_stepMono limit s hlim hs)
      intro _ s' _ hs'
      dsimp only
      cases bindClosureParams bindings params args with
      | error e =>
          apply evalM_bind_stepMono limit s' _ _ (evalM_throw_stepMono limit s' e hs')
          intro _ s'' _ hs''; exact evalM_throw_stepMono limit s'' _ hs''
      | ok b' =>
          apply evalM_bind_stepMono limit s' _ _ (evalM_pure_stepMono limit s' b' hs')
          intro _ s'' _ hs''; exact evalM_throw_stepMono limit s'' _ hs''
  | succ d' ihd =>
      refine (evalOpsAux_stepMono_of_apply limit hlim (d' + 1) ?_).1
      intro params bodyOps args bindings st ffi s hs
      unfold applyClosureAux
      apply evalM_bind_stepMono limit s _ _ (tickStep_stepMono limit s hlim hs)
      intro _ s' _ hs'
      dsimp only
      cases bindClosureParams bindings params args with
      | error e =>
          apply evalM_bind_stepMono limit s' _ _ (evalM_throw_stepMono limit s' e hs')
          intro bindings' s'' _ hs''
          apply evalM_bind_stepMono limit s'' _ _ (ihd bodyOps.toList [] bindings' st ffi s'' hs'')
          intro finalStack s''' _ hs'''
          cases finalStack with
          | nil => exact evalM_throw_stepMono limit s''' _ hs'''
          | cons v rest =>
              cases rest with
              | nil =>
                  by_cases hc : v.isClosure
                  · simp only [hc, ↓reduceIte]; exact evalM_throw_stepMono limit s''' _ hs'''
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact evalM_pure_stepMono limit s''' _ hs'''
              | cons _ _ => exact evalM_throw_stepMono limit s''' _ hs'''
      | ok b' =>
          apply evalM_bind_stepMono limit s' _ _ (evalM_pure_stepMono limit s' b' hs')
          intro bindings' s'' _ hs''
          apply evalM_bind_stepMono limit s'' _ _ (ihd bodyOps.toList [] bindings' st ffi s'' hs'')
          intro finalStack s''' _ hs'''
          cases finalStack with
          | nil => exact evalM_throw_stepMono limit s''' _ hs'''
          | cons v rest =>
              cases rest with
              | nil =>
                  by_cases hc : v.isClosure
                  · simp only [hc, ↓reduceIte]; exact evalM_throw_stepMono limit s''' _ hs'''
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact evalM_pure_stepMono limit s''' _ hs'''
              | cons _ _ => exact evalM_throw_stepMono limit s''' _ hs'''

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
  have hmain : StepMonoPost limit steps (evalWithSteps expr bindings st ffi (some limit) steps) := by
    have hfin : ∀ (finalStack : List Value) (s3 : UInt64), s3.toNat ≤ limit.toNat →
        StepMonoPost limit s3 ((match finalStack with
          | [v] => if v.isClosure then throw (.typeMismatch "expressionResult") else pure v
          | [] => throw .stackUnderflow
          | _ => throw .invalidStack : EvalM Value).run.run s3) := by
      intro finalStack s3 hs3
      cases finalStack with
      | nil => exact evalM_throw_stepMono limit s3 _ hs3
      | cons v rest =>
          cases rest with
          | nil =>
              by_cases hc : v.isClosure
              · simp only [hc, ↓reduceIte]; exact evalM_throw_stepMono limit s3 _ hs3
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact evalM_pure_stepMono limit s3 _ hs3
          | cons _ _ => exact evalM_throw_stepMono limit s3 _ hs3
    unfold evalWithSteps
    dsimp only
    cases Op.checkShadowingList (bindings.map (·.1)) expr.ops.toList with
    | error e =>
        cases e <;> (dsimp only; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit steps _ hs)
    | ok _ =>
        dsimp only
        cases resolveBindings st bindings with
        | error e => dsimp only; rw [evalM_throw_bind]; exact evalM_throw_stepMono limit steps e hs
        | ok valBindings =>
            dsimp only; rw [evalM_pure_bind]
            apply evalM_bind_stepMono limit steps _ _ (evalOps_stepMono limit hlim _ _ _ _ _ _ steps hs)
            intro finalStack s3 _ hs3
            exact hfin finalStack s3 hs3
  cases hr : evalWithSteps expr bindings st ffi (some limit) steps with
  | mk res s' =>
      rw [hr] at hmain
      cases res with
      | ok v => exact ⟨hmain.1, fun _ _ => hmain.2⟩
      | error e => cases e <;> exact ⟨hmain.1, fun _ h => by cases h⟩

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
  rw [evalM_bind_run, htick]
  dsimp only
  simp only [Array.isEmpty_empty, Bool.not_true, hrhs, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [evalM_bind_run, evalM_tryCatch_run, hclosure]
  rfl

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
  rw [evalM_bind_run, htick]
  dsimp only
  simp only [Array.isEmpty_empty, Bool.not_true, hrhs, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [evalM_bind_run, evalM_tryCatch_run, hclosure]
  cases e with
  | tooManySteps => exact absurd rfl hne
  | _ => simp only [evalM_pure_run, evalOpsAux.eq_1]

/-- Step-shift relation for `EvalM` outcomes: if running at `s2` produces `res2` (not `.tooManySteps`),
    running at `s1` with `StepRel maxSteps s1 s2` produces the identical `res2` and preserves `StepRel`. -/
private def EvalShiftPost (maxSteps : Option UInt64) {α : Type} :
    (Except EvalError α × UInt64) → (Except EvalError α × UInt64) → Prop
  | (_, _), (.error .tooManySteps, _) => True
  | (.ok a1, s1'), (.ok a2, s2') => a1 = a2 ∧ StepRel maxSteps s1' s2'
  | (.error e1, s1'), (.error e2, s2') => e1 = e2 ∧ StepRel maxSteps s1' s2'
  | _, _ => False

private theorem tickStep_evalShift (maxSteps : Option UInt64) (s1 s2 : UInt64)
    (hrel : StepRel maxSteps s1 s2) :
    EvalShiftPost maxSteps ((tickStep maxSteps).run.run s1) ((tickStep maxSteps).run.run s2) := by
  rw [tickStep_run, tickStep_run]
  cases maxSteps with
  | none => exact ⟨rfl, trivial⟩
  | some limit =>
      dsimp only
      rcases hrel with ⟨hlim, hle12, hle2⟩
      have hadd1 : (s1 + 1).toNat = s1.toNat + 1 := uint64_add_one_toNat s1 (by omega)
      have hadd2 : (s2 + 1).toNat = s2.toNat + 1 := uint64_add_one_toNat s2 (by omega)
      by_cases h1 : s1 + 1 > limit
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s2 + 1 > limit
        · simp only [h2, ↓reduceIte]; trivial
        · have h1' : limit.toNat < (s1 + 1).toNat := UInt64.lt_iff_toNat_lt.mp h1
          have h2' : ¬ (limit.toNat < (s2 + 1).toNat) := fun hlt => h2 (UInt64.lt_iff_toNat_lt.mpr hlt)
          omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s2 + 1 > limit
        · simp only [h2, ↓reduceIte]; trivial
        · simp only [h2, ↓reduceIte]
          have h2' : ¬ (limit.toNat < (s2 + 1).toNat) := fun hlt => h2 (UInt64.lt_iff_toNat_lt.mpr hlt)
          exact ⟨rfl, ⟨hlim, by omega, by omega⟩⟩

private theorem evalM_bind_shift {α β : Type} (maxSteps : Option UInt64) (s1 s2 : UInt64)
    (m : EvalM α) (f : α → EvalM β)
    (hm : EvalShiftPost maxSteps (m.run.run s1) (m.run.run s2))
    (hf : ∀ a s1' s2', StepRel maxSteps s1' s2' →
      EvalShiftPost maxSteps ((f a).run.run s1') ((f a).run.run s2')) :
    EvalShiftPost maxSteps ((m >>= f).run.run s1) ((m >>= f).run.run s2) := by
  rw [evalM_bind_run, evalM_bind_run]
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
          | ok a1 =>
              rcases hm with ⟨heq, hrel⟩
              subst heq
              exact hf a1 s1' s2' hrel

private theorem evalM_pure_shift {α : Type} (maxSteps : Option UInt64) (s1 s2 : UInt64) (a : α)
    (hrel : StepRel maxSteps s1 s2) :
    EvalShiftPost maxSteps ((pure a : EvalM α).run.run s1) ((pure a : EvalM α).run.run s2) :=
  ⟨rfl, hrel⟩

private theorem evalM_throw_shift {α : Type} (maxSteps : Option UInt64) (s1 s2 : UInt64) (e : EvalError)
    (hrel : StepRel maxSteps s1 s2) :
    EvalShiftPost maxSteps ((throw e : EvalM α).run.run s1) ((throw e : EvalM α).run.run s2) := by
  cases e <;> first | trivial | exact ⟨rfl, hrel⟩

private theorem evalOpsAux_shift_of_apply (maxSteps : Option UInt64) (d : Nat)
    (happly : ∀ params bodyOps args bindings st ffi s1 s2, StepRel maxSteps s1 s2 →
      EvalShiftPost maxSteps
        ((applyClosureAux d params bodyOps args bindings st ffi maxSteps).run.run s1)
        ((applyClosureAux d params bodyOps args bindings st ffi maxSteps).run.run s2)) :
    (∀ ops stack bindings st ffi s1 s2, StepRel maxSteps s1 s2 →
      EvalShiftPost maxSteps
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s1)
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s2)) ∧
    (∀ isAll items params bodyOps bindings st ffi s1 s2, StepRel maxSteps s1 s2 →
      EvalShiftPost maxSteps
        ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi maxSteps).run.run s1)
        ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi maxSteps).run.run s2)) := by
  have hquant : ∀ isAll items params bodyOps bindings st ffi s1 s2, StepRel maxSteps s1 s2 →
      EvalShiftPost maxSteps
        ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi maxSteps).run.run s1)
        ((evalQuantifierLoop isAll d items params bodyOps bindings st ffi maxSteps).run.run s2) := by
    intro isAll items
    induction items with
    | nil =>
        intro params bodyOps bindings st ffi s1 s2 hrel
        unfold evalQuantifierLoop
        exact evalM_pure_shift maxSteps s1 s2 _ hrel
    | cons item more ih =>
        intro params bodyOps bindings st ffi s1 s2 hrel
        unfold evalQuantifierLoop
        apply evalM_bind_shift maxSteps s1 s2 _ _ (happly params bodyOps #[item] bindings st ffi s1 s2 hrel)
        intro res s1' s2' hrel'
        cases res with
        | bool b =>
            cases isAll <;> cases b <;> first
              | exact evalM_pure_shift maxSteps s1' s2' _ hrel'
              | exact ih params bodyOps bindings st ffi s1' s2' hrel'
        | _ => exact evalM_throw_shift maxSteps s1' s2' _ hrel'
  have hops : ∀ ops stack bindings st ffi s1 s2, StepRel maxSteps s1 s2 →
      EvalShiftPost maxSteps
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s1)
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s2) := by
    intro ops
    induction ops with
    | nil =>
        intro stack bindings st ffi s1 s2 hrel
        unfold evalOpsAux
        exact evalM_pure_shift maxSteps s1 s2 _ hrel
    | cons op rest ih =>
        intro stack bindings st ffi s1 s2 hrel
        unfold evalOpsAux
        cases op with
        | value t =>
            dsimp only
            cases Value.ofTerm st bindings t with
            | error e =>
                apply evalM_bind_shift maxSteps s1 s2 _ _ (evalM_throw_shift maxSteps s1 s2 e hrel)
                intro v s1' s2' hrel'; exact ih (v :: stack) bindings st ffi s1' s2' hrel'
            | ok v =>
                apply evalM_bind_shift maxSteps s1 s2 _ _ (evalM_pure_shift maxSteps s1 s2 v hrel)
                intro v' s1' s2' hrel'; exact ih (v' :: stack) bindings st ffi s1' s2' hrel'
        | closure params bodyOps =>
            exact ih (.closure params bodyOps :: stack) bindings st ffi s1 s2 hrel
        | unary u =>
            apply evalM_bind_shift maxSteps s1 s2 _ _ (tickStep_evalShift maxSteps s1 s2 hrel)
            intro _ s1' s2' hrel'
            cases stack with
            | nil => exact evalM_throw_shift maxSteps s1' s2' _ hrel'
            | cons v stack' =>
                dsimp only
                cases evalUnary u v st ffi with
                | error e =>
                    apply evalM_bind_shift maxSteps s1' s2' _ _ (evalM_throw_shift maxSteps s1' s2' e hrel')
                    intro r s1'' s2'' hrel''; exact ih (r :: stack') bindings st ffi s1'' s2'' hrel''
                | ok r =>
                    apply evalM_bind_shift maxSteps s1' s2' _ _ (evalM_pure_shift maxSteps s1' s2' r hrel')
                    intro r' s1'' s2'' hrel''; exact ih (r' :: stack') bindings st ffi s1'' s2'' hrel''
        | binary b =>
            apply evalM_bind_shift maxSteps s1 s2 _ _ (tickStep_evalShift maxSteps s1 s2 hrel)
            intro _ s1' s2' hrel'
            cases stack with
            | nil => exact evalM_throw_shift maxSteps s1' s2' _ hrel'
            | cons rhs stack1 =>
                cases stack1 with
                | nil => exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                | cons lhs stack' =>
                    cases b <;> dsimp only
                    case lazyAnd =>
                        cases lhs with
                        | bool lb =>
                            cases lb <;> cases rhs <;> dsimp only
                            case false.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, ↓reduceIte]; rw [evalM_pure_bind, evalM_pure_bind]; exact ih _ bindings st ffi s1' s2' hrel'
                                · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                            case true.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  apply evalM_bind_shift maxSteps s1' s2' _ _ (happly params bodyOps #[] bindings st ffi s1' s2' hrel')
                                  intro v s1'' s2'' hrel''
                                  cases v with
                                  | bool b2 => rw [evalM_pure_bind, evalM_pure_bind]; exact ih _ bindings st ffi s1'' s2'' hrel''
                                  | _ => rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1'' s2'' _ hrel''
                                · simp only [hp, Bool.not_false, ↓reduceIte]; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                            all_goals (rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel')
                        | _ => dsimp only; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                    case lazyOr =>
                        cases lhs with
                        | bool lb =>
                            cases lb <;> cases rhs <;> dsimp only
                            case true.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, ↓reduceIte]; rw [evalM_pure_bind, evalM_pure_bind]; exact ih _ bindings st ffi s1' s2' hrel'
                                · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                            case false.closure params bodyOps =>
                                by_cases hp : params.isEmpty
                                · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  apply evalM_bind_shift maxSteps s1' s2' _ _ (happly params bodyOps #[] bindings st ffi s1' s2' hrel')
                                  intro v s1'' s2'' hrel''
                                  cases v with
                                  | bool b2 => rw [evalM_pure_bind, evalM_pure_bind]; exact ih _ bindings st ffi s1'' s2'' hrel''
                                  | _ => rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1'' s2'' _ hrel''
                                · simp only [hp, Bool.not_false, ↓reduceIte]; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                            all_goals (rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel')
                        | _ => dsimp only; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                    case all =>
                        cases rhs with
                        | closure params bodyOps =>
                            by_cases hp : params.size != 1
                            · simp only [hp, ↓reduceIte]; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                              apply evalM_bind_shift maxSteps s1' s2'
                              · cases lhs <;> unfold quantifierItems <;> first | exact evalM_pure_shift maxSteps s1' s2' _ hrel' | exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                              · intro items s1'' s2'' hrel''
                                apply evalM_bind_shift maxSteps s1'' s2'' _ _ (hquant true items params bodyOps bindings st ffi s1'' s2'' hrel'')
                                intro r s1''' s2''' hrel'''; exact ih (r :: stack') bindings st ffi s1''' s2''' hrel'''
                        | _ => dsimp only; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                    case any =>
                        cases rhs with
                        | closure params bodyOps =>
                            by_cases hp : params.size != 1
                            · simp only [hp, ↓reduceIte]; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                              apply evalM_bind_shift maxSteps s1' s2'
                              · cases lhs <;> unfold quantifierItems <;> first | exact evalM_pure_shift maxSteps s1' s2' _ hrel' | exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                              · intro items s1'' s2'' hrel''
                                apply evalM_bind_shift maxSteps s1'' s2'' _ _ (hquant false items params bodyOps bindings st ffi s1'' s2'' hrel'')
                                intro r s1''' s2''' hrel'''; exact ih (r :: stack') bindings st ffi s1''' s2''' hrel'''
                        | _ => dsimp only; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                    case tryOr =>
                        cases lhs with
                        | closure params bodyOps =>
                            by_cases hp : (!params.isEmpty || rhs.isClosure)
                            · simp only [hp, ↓reduceIte]; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                              apply evalM_bind_shift maxSteps s1' s2'
                              · rw [evalM_tryCatch_run, evalM_tryCatch_run]
                                have hc := happly params bodyOps #[] bindings st ffi s1' s2' hrel'
                                cases h1 : (applyClosureAux d params bodyOps #[] bindings st ffi maxSteps).run.run s1' with
                                | mk r1 s1'' =>
                                  cases h2 : (applyClosureAux d params bodyOps #[] bindings st ffi maxSteps).run.run s2' with
                                  | mk r2 s2'' =>
                                    rw [h1, h2] at hc
                                    cases r2 with
                                    | ok v2 => cases r1 with | ok _ => exact hc | error _ => exact False.elim hc
                                    | error e2 =>
                                        cases e2 with
                                        | tooManySteps => cases r1 with | ok _ => trivial | error e1 => cases e1 <;> trivial
                                        | _ =>
                                            cases r1 with
                                            | ok _ => exact False.elim hc
                                            | error e1 => rcases hc with ⟨heq, hrel''⟩; subst heq; exact ⟨rfl, hrel''⟩
                              · intro r s1'' s2'' hrel''; exact ih (r :: stack') bindings st ffi s1'' s2'' hrel''
                        | _ => dsimp only; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' _ hrel'
                    all_goals
                      (cases evalBinarySimple _ lhs rhs st ffi with
                       | error e => rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1' s2' e hrel'
                       | ok v => rw [evalM_pure_bind, evalM_pure_bind]; exact ih (v :: stack') bindings st ffi s1' s2' hrel')
  exact ⟨hops, hquant⟩

private theorem evalOps_shift (maxSteps : Option UInt64) :
    ∀ (d : Nat) (ops : List Op) (stack : List Value) (bindings : ValueBindings)
      (st : SymbolTable) (ffi : FfiTable) (s1 s2 : UInt64),
      StepRel maxSteps s1 s2 →
      EvalShiftPost maxSteps
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s1)
        ((evalOpsAux d ops stack bindings st ffi maxSteps).run.run s2) := by
  intro d
  induction d with
  | zero =>
      refine (evalOpsAux_shift_of_apply maxSteps 0 ?_).1
      intro params bodyOps args bindings st ffi s1 s2 hrel
      unfold applyClosureAux
      apply evalM_bind_shift maxSteps s1 s2 _ _ (tickStep_evalShift maxSteps s1 s2 hrel)
      intro _ s1' s2' hrel'
      dsimp only
      cases bindClosureParams bindings params args with
      | error e =>
          apply evalM_bind_shift maxSteps s1' s2' _ _ (evalM_throw_shift maxSteps s1' s2' e hrel')
          intro _ s1'' s2'' hrel''; exact evalM_throw_shift maxSteps s1'' s2'' _ hrel''
      | ok b' =>
          apply evalM_bind_shift maxSteps s1' s2' _ _ (evalM_pure_shift maxSteps s1' s2' b' hrel')
          intro _ s1'' s2'' hrel''; exact evalM_throw_shift maxSteps s1'' s2'' _ hrel''
  | succ d' ihd =>
      refine (evalOpsAux_shift_of_apply maxSteps (d' + 1) ?_).1
      intro params bodyOps args bindings st ffi s1 s2 hrel
      unfold applyClosureAux
      apply evalM_bind_shift maxSteps s1 s2 _ _ (tickStep_evalShift maxSteps s1 s2 hrel)
      intro _ s1' s2' hrel'
      dsimp only
      cases bindClosureParams bindings params args with
      | error e =>
          apply evalM_bind_shift maxSteps s1' s2' _ _ (evalM_throw_shift maxSteps s1' s2' e hrel')
          intro bindings' s1'' s2'' hrel''
          apply evalM_bind_shift maxSteps s1'' s2'' _ _ (ihd bodyOps.toList [] bindings' st ffi s1'' s2'' hrel'')
          intro finalStack s1''' s2''' hrel'''
          cases finalStack with
          | nil => exact evalM_throw_shift maxSteps s1''' s2''' _ hrel'''
          | cons v rest => cases rest with
            | nil =>
                by_cases hc : v.isClosure
                · simp only [hc, ↓reduceIte]; exact evalM_throw_shift maxSteps s1''' s2''' _ hrel'''
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact evalM_pure_shift maxSteps s1''' s2''' _ hrel'''
            | cons _ _ => exact evalM_throw_shift maxSteps s1''' s2''' _ hrel'''
      | ok b' =>
          apply evalM_bind_shift maxSteps s1' s2' _ _ (evalM_pure_shift maxSteps s1' s2' b' hrel')
          intro bindings' s1'' s2'' hrel''
          apply evalM_bind_shift maxSteps s1'' s2'' _ _ (ihd bodyOps.toList [] bindings' st ffi s1'' s2'' hrel'')
          intro finalStack s1''' s2''' hrel'''
          cases finalStack with
          | nil => exact evalM_throw_shift maxSteps s1''' s2''' _ hrel'''
          | cons v rest => cases rest with
            | nil =>
                by_cases hc : v.isClosure
                · simp only [hc, ↓reduceIte]; exact evalM_throw_shift maxSteps s1''' s2''' _ hrel'''
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact evalM_pure_shift maxSteps s1''' s2''' _ hrel'''
            | cons _ _ => exact evalM_throw_shift maxSteps s1''' s2''' _ hrel'''

theorem evalBoolWithSteps_shift (expr : Expression) (bindings : Bindings)
    (st : SymbolTable) (ffi : FfiTable) (maxSteps : Option UInt64) (s1 s2 : UInt64)
    (hrel : StepRel maxSteps s1 s2)
    (b : Bool) (s2' : UInt64)
    (h2 : evalBoolWithSteps expr bindings st ffi maxSteps s2 = (.ok b, s2')) :
    ∃ s1', evalBoolWithSteps expr bindings st ffi maxSteps s1 = (.ok b, s1') ∧
      StepRel maxSteps s1' s2' := by
  have hval : EvalShiftPost maxSteps
      (evalWithSteps expr bindings st ffi maxSteps s1)
      (evalWithSteps expr bindings st ffi maxSteps s2) := by
    unfold evalWithSteps
    dsimp only
    cases Op.checkShadowingList (bindings.map (·.1)) expr.ops.toList with
    | error e =>
        cases e <;> (dsimp only; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1 s2 _ hrel)
    | ok _ =>
        dsimp only
        cases resolveBindings st bindings with
        | error e => dsimp only; rw [evalM_throw_bind, evalM_throw_bind]; exact evalM_throw_shift maxSteps s1 s2 e hrel
        | ok valBindings =>
            dsimp only; rw [evalM_pure_bind, evalM_pure_bind]
            apply evalM_bind_shift maxSteps s1 s2 _ _ (evalOps_shift maxSteps _ _ _ _ _ _ s1 s2 hrel)
            intro finalStack s1c s2c hrelc
            cases finalStack with
            | nil => exact evalM_throw_shift maxSteps s1c s2c _ hrelc
            | cons v rest =>
                cases rest with
                | nil =>
                    by_cases hc : v.isClosure
                    · simp only [hc, ↓reduceIte]; exact evalM_throw_shift maxSteps s1c s2c _ hrelc
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact evalM_pure_shift maxSteps s1c s2c _ hrelc
                | cons _ _ => exact evalM_throw_shift maxSteps s1c s2c _ hrelc
  unfold evalBoolWithSteps at h2 ⊢
  cases hr2 : evalWithSteps expr bindings st ffi maxSteps s2 with
  | mk res2 s2'' =>
      rw [hr2] at h2 hval
      cases res2 with
      | error _ => cases h2
      | ok v2 =>
          cases v2 with
          | bool b2 =>
              simp only [Prod.mk.injEq, Except.ok.injEq] at h2
              rcases h2 with ⟨hb, hs2⟩
              subst hb; subst hs2
              cases hr1 : evalWithSteps expr bindings st ffi maxSteps s1 with
              | mk res1 s1'' =>
                  rw [hr1] at hval
                  cases res1 with
                  | error _ => exact False.elim hval
                  | ok v1 =>
                      rcases hval with ⟨hv, hrel'⟩
                      subst hv
                      exact ⟨s1'', rfl, hrel'⟩
          | _ => cases h2

/-! ### Section 3: Origin Provenance Soundness (`World.runRules`) -/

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
    P (matchCtrlVal ctrl) := by
  induction cands generalizing bindings premiseOrigins acc s ctrl s' with
  | nil =>
      unfold foldBodyMatches at hfb
      exact hon bindings premiseOrigins acc s ctrl s' hacc hprem hfb
  | cons pair rest ih =>
      rcases pair with ⟨pred, predCands⟩
      have hpairQ : ∀ tf ∈ predCands, ∀ o ∈ tf.origins.toList, Q o :=
        hcands (pred, predCands) (.head _)
      have hrestQ : ∀ p ∈ rest, ∀ tf ∈ p.2, ∀ o ∈ tf.origins.toList, Q o :=
        fun p hp => hcands p (.tail _ hp)
      unfold foldBodyMatches at hfb
      suffices htry : ∀ (cs : List TaggedFact) (cur : α) (s0 : UInt64) (c : MatchControl α) (s1 : UInt64),
          P cur →
          (∀ tf ∈ cs, ∀ o ∈ tf.origins.toList, Q o) →
          (foldBodyMatches.tryCands bindings premiseOrigins maxSteps onMatch pred rest cs cur).run.run s0 = (.ok c, s1) →
          P (matchCtrlVal c) from
        htry predCands acc s ctrl s' hacc hpairQ hfb
      intro cs
      induction cs with
      | nil =>
          intro cur s0 c s1 hcur _ hcs
          simp only [foldBodyMatches.tryCands, worldM_pure_run] at hcs
          rcases Prod.mk.inj hcs with ⟨hc, _⟩
          cases hc
          exact hcur
      | cons tf more ihcs =>
          intro cur s0 c s1 hcur hcsQ hcs
          unfold foldBodyMatches.tryCands at hcs
          rw [worldM_bind_run] at hcs
          cases htk : (tickWorldStep maxSteps).run.run s0 with
          | mk rt sa =>
              rw [htk] at hcs
              cases rt with
              | error _ => cases hcs
              | ok _ =>
                  dsimp only at hcs
                  cases hu : unifyPredicate pred tf.fact.predicate bindings with
                  | none =>
                      rw [hu] at hcs
                      exact ihcs cur sa c s1 hcur (fun t ht => hcsQ t (.tail _ ht)) hcs
                  | some bindings' =>
                      rw [hu] at hcs
                      have horig' : ∀ o ∈ (unionOrigins premiseOrigins tf.origins).toList, Q o := by
                        intro o ho
                        rcases (mem_unionOrigins_iff o premiseOrigins tf.origins).mp ho with h1 | h2
                        · exact hprem o h1
                        · exact hcsQ tf (.head _) o h2
                      rw [worldM_bind_run] at hcs
                      cases hrec : (foldBodyMatches rest bindings' (unionOrigins premiseOrigins tf.origins) maxSteps cur onMatch).run.run sa with
                      | mk rrec sb =>
                          rw [hrec] at hcs
                          cases rrec with
                          | error _ => cases hcs
                          | ok csub =>
                              have hsub := ih bindings' (unionOrigins premiseOrigins tf.origins) cur sa csub sb hcur horig' hrestQ hrec
                              cases csub with
                              | stop final =>
                                  simp only [worldM_pure_run] at hcs
                                  rcases Prod.mk.inj hcs with ⟨hc, _⟩
                                  cases hc
                                  exact hsub
                              | cont next =>
                                  exact ihcs next sb c s1 hsub (fun t ht => hcsQ t (.tail _ ht)) hcs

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
  let P (acc : Array TaggedFact) : Prop :=
    (∀ tf ∈ pending.toList, tf ∈ acc.toList) ∧
    (∀ tf ∈ acc.toList,
      tf ∈ pending.toList ∨
      (sr.origin ∈ tf.origins.toList ∧
       ∀ o ∈ tf.origins.toList, o = sr.origin ∨ o ∈ trusted.origins.toList))
  let Q (o : Origin) : Prop := o ∈ trusted.origins.toList
  have hcands : ∀ pair ∈ computeCandidates w.facts sr.rule.body trusted,
      ∀ tf ∈ pair.2, ∀ o ∈ tf.origins.toList, Q o := by
    intro pair hpair tf htf o ho
    unfold computeCandidates at hpair
    rcases List.mem_map.mp hpair with ⟨pred, _, hpeq⟩
    subst hpeq
    simp only [List.mem_filter, Bool.and_eq_true] at htf
    exact (trusts_iff trusted tf.origins).mp htf.2.2 o ho
  unfold World.runSingleRule at hrun
  rcases worldM_bind_elim _ _ s out s' hrun with ⟨ctrl, sa, hfb, hpost⟩
  have hinv := foldBodyMatches_invariant P Q (computeCandidates w.facts sr.rule.body trusted)
    #[] #[] limits.maxSteps pending _ s ctrl sa ⟨fun _ h => h, fun _ h => .inl h⟩ (by simp) hcands
    (by
      intro b origs a s0 c s1 ha horigs hm
      dsimp only at hm
      rw [worldM_bind_run] at hm
      cases he : (evalRuleExpressions sr.rule.expressions.toList b st ffi limits.maxSteps).run.run s0 with
      | mk re sb =>
          rw [he] at hm
          cases re with
          | error _ => cases hm
          | ok ok =>
              dsimp only at hm
              cases ok with
              | false =>
                  simp only [Bool.not_false, ↓reduceIte, worldM_pure_run] at hm
                  rcases Prod.mk.inj hm with ⟨hc, _⟩; cases hc; exact ha
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
                  cases hinst : instantiateHead sr.rule.head b with
                  | error e => rw [hinst] at hm; rw [worldM_throw_bind] at hm; cases hm
                  | ok headFact =>
                      rw [hinst] at hm
                      rw [worldM_pure_bind] at hm
                      let tf : TaggedFact := { origins := insertOrigin sr.origin origs, fact := headFact }
                      by_cases hcont : w.facts.contains tf || a.contains tf
                      · simp only [tf, hcont, ↓reduceIte, worldM_pure_run] at hm
                        rcases Prod.mk.inj hm with ⟨hc, _⟩; cases hc; exact ha
                      · simp only [tf, hcont, Bool.false_eq_true, ↓reduceIte] at hm
                        by_cases hlim : w.facts.size + a.size ≥ limits.maxFacts.toNat
                        · simp only [hlim, ↓reduceIte, worldM_throw_run] at hm; cases hm
                        · simp only [hlim, ↓reduceIte, worldM_pure_run] at hm
                          rcases Prod.mk.inj hm with ⟨hc, _⟩; cases hc
                          dsimp only [matchCtrlVal]
                          refine ⟨fun t ht => ?_, fun t ht => ?_⟩
                          · rw [Array.toList_push, List.mem_append]
                            exact .inl (ha.1 t ht)
                          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
                            rcases ht with h1 | h2
                            · exact ha.2 t h1
                            · subst h2
                              right
                              refine ⟨mem_insertOrigin_self sr.origin origs, fun o ho => ?_⟩
                              rcases (mem_insertOrigin_iff sr.origin o origs).mp ho with heq | hmem
                              · exact .inl heq
                              · exact .inr (horigs o hmem))
    hfb
  cases ctrl with
  | cont final =>
      simp only [worldM_pure_run] at hpost
      rcases Prod.mk.inj hpost with ⟨hf, _⟩; cases hf; exact hinv
  | stop final =>
      simp only [worldM_pure_run] at hpost
      rcases Prod.mk.inj hpost with ⟨hf, _⟩; cases hf; exact hinv

private theorem foldlM_runSingleRule_provenance (w : World)
    (rr : List (ScopedRule × TrustedOrigins))
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (pending : Array TaggedFact) (s : UInt64) (out : Array TaggedFact) (s' : UInt64)
    (hrun : (rr.foldlM (init := pending) fun acc (sr, trusted) =>
      World.runSingleRule w sr trusted st limits ffi acc).run.run s = (.ok out, s')) :
    ∀ tf ∈ out.toList,
      tf ∈ pending.toList ∨
      ∃ p ∈ rr, p.1.origin ∈ tf.origins.toList ∧
        ∀ o ∈ tf.origins.toList, o = p.1.origin ∨ o ∈ p.2.origins.toList := by
  induction rr generalizing pending s with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      change (Except.ok pending, s) = (Except.ok out, s') at hrun
      simp only [Prod.mk.injEq, Except.ok.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      intro tf htf; exact .inl htf
  | cons p rest ih =>
      rcases p with ⟨sr, trusted⟩
      simp only [List.foldlM_cons] at hrun
      rw [worldM_bind_run] at hrun
      cases hstep : (World.runSingleRule w sr trusted st limits ffi pending).run.run s with
      | mk rstep s1 =>
          rw [hstep] at hrun
          cases rstep with
          | error _ => cases hrun
          | ok mid =>
              have hmid := (runSingleRule_provenance w sr trusted st limits ffi pending s mid s1 hstep).2
              have hrest := ih mid s1 hrun
              intro tf htf
              rcases hrest tf htf with h1 | ⟨q, hq, hqorig⟩
              · rcases hmid tf h1 with hp | hsr
                · exact .inl hp
                · exact .inr ⟨(sr, trusted), .head _, hsr⟩
              · exact .inr ⟨q, .tail _ hq, hqorig⟩

theorem iterate_provenance (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (rr : Array (ScopedRule × TrustedOrigins)) (fuel : Nat) (cur w' : World)
    (hrun : World.runRules.iterate st limits ffi rr fuel cur = .ok w') :
    (∃ extra, w'.facts = cur.facts ++ extra) ∧
    (∀ tf ∈ w'.facts.toList,
      tf ∈ cur.facts.toList ∨
      ∃ p ∈ rr.toList, p.1.origin ∈ tf.origins.toList ∧
        ∀ o ∈ tf.origins.toList, o = p.1.origin ∨ o ∈ p.2.origins.toList) := by
  induction fuel generalizing cur with
  | zero =>
      simp [World.runRules.iterate] at hrun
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
                  (.ok newFacts, steps') := by
                simpa [Array.foldlM_toList] using hstep
              have hnew := foldlM_runSingleRule_provenance cur rr.toList st limits ffi #[] cur.steps
                newFacts steps' hstepList
              dsimp only at hrun
              split at hrun
              · simp only [Except.ok.injEq] at hrun
                subst hrun
                refine ⟨⟨newFacts, rfl⟩, fun tf htf => ?_⟩
                rw [Array.toList_append, List.mem_append] at htf
                rcases htf with h1 | h2
                · exact .inl h1
                · rcases hnew tf h2 with hempty | hder
                  · simp at hempty
                  · exact .inr hder
              · have hnext := ih { facts := cur.facts ++ newFacts, iterations := cur.iterations + 1, steps := steps' } hrun
                refine ⟨?_, fun tf htf => ?_⟩
                · rcases hnext.1 with ⟨extra, hextra⟩
                  exact ⟨newFacts ++ extra, by rw [hextra, Array.append_assoc]⟩
                · rcases hnext.2 tf htf with h1 | h2
                  · rw [Array.toList_append, List.mem_append] at h1
                    rcases h1 with hcur | hnf
                    · exact .inl hcur
                    · rcases hnew tf hnf with hempty | hder
                      · simp at hempty
                      · exact .inr hder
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
      subst hrun
      exact ⟨⟨#[], by simp⟩, fun _ h => .inl h⟩
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hrun
      have hit := iterate_provenance st limits ffi
        (rules.map fun sr => (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys))
        (if w.iterations ≥ limits.maxIterations then 0 else (limits.maxIterations - w.iterations).toNat)
        w w' hrun
      refine ⟨hit.1, fun tf htf => ?_⟩
      rcases hit.2 tf htf with hbase | ⟨p, hp, horig, hall⟩
      · exact .inl hbase
      · rw [Array.toList_map, List.mem_map] at hp
        rcases hp with ⟨sr, hsr, rfl⟩
        exact .inr ⟨sr, hsr, horig, hall⟩

/-! ### Section 4: Fact Non-Escalation -/

/-- **Theorem 3 (Fact Non-Escalation for Attenuation Rules)**:
    No rule in any attenuation block `k ≥ 1` (regardless of its `trusting` annotations)
    can ever derive a fact trusted by `authorityTrustedOrigins = {.authorizer, .block 0}`. -/
theorem fact_non_escalation
    (w : World) (rules : Array ScopedRule) (st : SymbolTable)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable) (w' : World)
    (hatten : ∀ sr ∈ rules.toList, ∃ k ≥ 1, sr.origin = .block k)
    (hrun : w.runRules rules st extKeys limits ffi = .ok w')
    (tf : TaggedFact) (hmem : tf ∈ w'.facts.toList) (hnew : tf ∉ w.facts.toList) :
    authorityTrustedOrigins.trusts tf.origins = false := by
  rcases (world_runRules_origin_provenance w rules st extKeys limits ffi w' hrun).2 tf hmem with
    hbase | ⟨sr, hsr, horig, _⟩
  · exact absurd hbase hnew
  · rcases hatten sr hsr with ⟨k, hk, heq⟩
    rw [heq] at horig
    exact authority_not_trusts_block_ge_one tf.origins k hk horig

/-- Adding a base fact from an attenuation block `k ≥ 1` leaves the authority-trusted slice invariant. -/
theorem trustedSlice_addFact_attenuation (w : World) (k : Nat) (hk : k ≥ 1) (f : Fact) :
    trustedSlice authorityTrustedOrigins (w.addFact (.block k) f).facts =
    trustedSlice authorityTrustedOrigins w.facts := by
  unfold World.addFact World.addTaggedFact
  dsimp only
  split
  · rfl
  · unfold trustedSlice
    rw [Array.toList_push, List.filter_append]
    have hnot : authorityTrustedOrigins.trusts (World.canonicalizeTaggedFact { origins := #[.block k], fact := f }).origins = false := by
      apply authority_not_trusts_block_ge_one _ k hk
      unfold World.canonicalizeTaggedFact
      exact (mem_canonicalizeOrigins_iff (.block k) #[.block k]).mpr (by simp)
    simp [hnot]

/-- Adding any array of base facts from an attenuation block `k ≥ 1` preserves the authority-trusted slice,
    does not shrink `facts.size`, and preserves `steps` and `iterations`. -/
theorem trustedSlice_addFacts_attenuation (w : World) (k : Nat) (hk : k ≥ 1) (fs : Array Fact) :
    trustedSlice authorityTrustedOrigins (w.addFacts (.block k) fs).facts =
    trustedSlice authorityTrustedOrigins w.facts ∧
    w.facts.size ≤ (w.addFacts (.block k) fs).facts.size ∧
    (w.addFacts (.block k) fs).steps = w.steps ∧
    (w.addFacts (.block k) fs).iterations = w.iterations := by
  unfold World.addFacts
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List Fact) (acc : World),
      trustedSlice authorityTrustedOrigins (l.foldl (fun a f => a.addFact (.block k) f) acc).facts =
      trustedSlice authorityTrustedOrigins acc.facts ∧
      acc.facts.size ≤ (l.foldl (fun a f => a.addFact (.block k) f) acc).facts.size ∧
      (l.foldl (fun a f => a.addFact (.block k) f) acc).steps = acc.steps ∧
      (l.foldl (fun a f => a.addFact (.block k) f) acc).iterations = acc.iterations from
    h fs.toList w
  intro l
  induction l with
  | nil => intro acc; exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | cons f rest ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 := trustedSlice_addFact_attenuation acc k hk f
      have hsize : acc.facts.size ≤ (acc.addFact (.block k) f).facts.size := by
        unfold World.addFact World.addTaggedFact; dsimp only; split <;> simp
      have hst : (acc.addFact (.block k) f).steps = acc.steps := by
        unfold World.addFact World.addTaggedFact; dsimp only; split <;> rfl
      have hit : (acc.addFact (.block k) f).iterations = acc.iterations := by
        unfold World.addFact World.addTaggedFact; dsimp only; split <;> rfl
      rcases ih (acc.addFact (.block k) f) with ⟨hslice, hsz, hsteps, hiters⟩
      exact ⟨by rw [hslice, h1], Nat.le_trans hsize hsz, by rw [hsteps, hst], by rw [hiters, hit]⟩

/-! ### Section 5: Scope Isolation & Step-Shift Monotonicity for `World` -/

/-- `computeCandidates` depends on `facts` ONLY through `trustedSlice trusted facts`. -/
theorem computeCandidates_eq_of_trustedSlice_eq (facts1 facts2 : Array TaggedFact)
    (body : Array Predicate) (trusted : TrustedOrigins)
    (hslice : trustedSlice trusted facts1 = trustedSlice trusted facts2) :
    computeCandidates facts1 body trusted = computeCandidates facts2 body trusted := by
  unfold computeCandidates
  apply List.map_congr_left
  intro pred _
  have hfilt : ∀ (l : List TaggedFact),
      l.filter (fun tf => tf.fact.predicate.name == pred.name &&
        tf.fact.predicate.terms.size == pred.terms.size && trusted.trusts tf.origins) =
      (l.filter fun tf => trusted.trusts tf.origins).filter (fun tf =>
        tf.fact.predicate.name == pred.name && tf.fact.predicate.terms.size == pred.terms.size) := by
    intro l
    rw [List.filter_filter]
  dsimp only
  congr 1
  rw [hfilt facts1.toList, hfilt facts2.toList]
  exact congrArg (List.filter _) hslice

theorem tickWorldStep_shift (maxSteps : Option UInt64) (s1 s2 : UInt64)
    (hrel : StepRel maxSteps s1 s2) :
    match (tickWorldStep maxSteps).run.run s1, (tickWorldStep maxSteps).run.run s2 with
    | (.ok (), s1'), (.ok (), s2') => StepRel maxSteps s1' s2'
    | (_, _), (.error .tooManySteps, _) => True
    | _, _ => False := by
  rw [tickWorldStep_run, tickWorldStep_run]
  cases maxSteps with
  | none => trivial
  | some limit =>
      dsimp only
      rcases hrel with ⟨hlim, hle12, hle2⟩
      have hadd1 : (s1 + 1).toNat = s1.toNat + 1 := uint64_add_one_toNat s1 (by omega)
      have hadd2 : (s2 + 1).toNat = s2.toNat + 1 := uint64_add_one_toNat s2 (by omega)
      by_cases h1 : s1 + 1 > limit
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s2 + 1 > limit
        · simp only [h2, ↓reduceIte]
        · have h1' : limit.toNat < (s1 + 1).toNat := UInt64.lt_iff_toNat_lt.mp h1
          have h2' : ¬ (limit.toNat < (s2 + 1).toNat) := fun hlt => h2 (UInt64.lt_iff_toNat_lt.mpr hlt)
          omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s2 + 1 > limit
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          have h2' : ¬ (limit.toNat < (s2 + 1).toNat) := fun hlt => h2 (UInt64.lt_iff_toNat_lt.mpr hlt)
          exact ⟨hlim, by omega, by omega⟩

theorem tickWorldStep_monotone (maxSteps : Option UInt64) (s s' : UInt64)
    (hcap : StepCapOk maxSteps s)
    (h : (tickWorldStep maxSteps).run.run s = (.ok (), s')) :
    StepRel maxSteps s s' := by
  rw [tickWorldStep_run] at h
  cases maxSteps with
  | none => trivial
  | some limit =>
      dsimp only at h
      rcases hcap with ⟨hlim, _, hs⟩
      have hadd : (s + 1).toNat = s.toNat + 1 := uint64_add_one_toNat s (by omega)
      split at h
      · cases h
      · rename_i hle
        rcases Prod.mk.inj h with ⟨_, rfl⟩
        have : ¬ (limit.toNat < (s + 1).toNat) := fun hlt => hle (UInt64.lt_iff_toNat_lt.mpr hlt)
        exact ⟨hlim, by omega, by omega⟩

private theorem evalRuleExpressions_cons_run (e : Expression) (rest : List Expression)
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
      | Except.ok true => evalRuleExpressions rest bindings st ffi maxSteps
      | Except.ok false => pure false
      | Except.error EvalError.tooManySteps => throw RunError.tooManySteps
      | Except.error err => throw (RunError.exprError err)).run.run (Expr.evalBoolWithSteps e bindings st ffi maxSteps s).2 := rfl
  rw [h1]
  cases Expr.evalBoolWithSteps e bindings st ffi maxSteps s with
  | mk res sa =>
      cases res with
      | ok b => cases b <;> rfl
      | error err => cases err <;> rfl

theorem evalRuleExpressions_shift (exprs : List Expression) (bindings : Bindings)
    (st : SymbolTable) (ffi : FfiTable) (maxSteps : Option UInt64) (s1 s2 : UInt64)
    (hrel : StepRel maxSteps s1 s2) (b : Bool) (s2' : UInt64)
    (h2 : (evalRuleExpressions exprs bindings st ffi maxSteps).run.run s2 = (.ok b, s2')) :
    ∃ s1', (evalRuleExpressions exprs bindings st ffi maxSteps).run.run s1 = (.ok b, s1') ∧
      StepRel maxSteps s1' s2' := by
  induction exprs generalizing s1 s2 with
  | nil =>
      simp only [evalRuleExpressions, worldM_pure_run] at h2 ⊢
      rcases Prod.mk.inj h2 with ⟨hb, rfl⟩
      cases hb
      exact ⟨s1, rfl, hrel⟩
  | cons e rest ih =>
      rw [evalRuleExpressions_cons_run] at h2 ⊢
      cases he2 : Expr.evalBoolWithSteps e bindings st ffi maxSteps s2 with
      | mk re2 s2a =>
          rw [he2] at h2
          cases re2 with
          | error err => cases err <;> cases h2
          | ok eb =>
              rcases evalBoolWithSteps_shift e bindings st ffi maxSteps s1 s2 hrel eb s2a he2 with
                ⟨s1a, he1, hrela⟩
              rw [he1]
              cases eb with
              | false =>
                  rcases Prod.mk.inj h2 with ⟨hb, rfl⟩
                  cases hb
                  exact ⟨s1a, rfl, hrela⟩
              | true =>
                  exact ih s1a s2a hrela h2

theorem evalRuleExpressions_monotone (exprs : List Expression) (bindings : Bindings)
    (st : SymbolTable) (ffi : FfiTable) (maxSteps : Option UInt64) (s : UInt64)
    (hcap : StepCapOk maxSteps s) (b : Bool) (s' : UInt64)
    (h : (evalRuleExpressions exprs bindings st ffi maxSteps).run.run s = (.ok b, s')) :
    StepRel maxSteps s s' := by
  induction exprs generalizing s with
  | nil =>
      simp only [evalRuleExpressions, worldM_pure_run] at h
      rcases Prod.mk.inj h with ⟨_, rfl⟩
      exact hcap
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
                        | ok v =>
                            cases v with
                            | bool bv =>
                                rcases Prod.mk.inj he with ⟨_, rfl⟩
                                exact ⟨hlim, hm.1, hm.2 _ rfl⟩
                            | _ => cases he
              cases eb with
              | false =>
                  rcases Prod.mk.inj h with ⟨_, rfl⟩
                  exact hmono
              | true =>
                  have hcapa : StepCapOk maxSteps sa := StepRel.capRight hmono
                  have hrest := ih sa hcapa h
                  exact StepRel.trans hmono hrest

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
      StepRel maxSteps s1' s2' := by
  induction cands generalizing bindings premiseOrigins acc s1 s2 ctrl s2' with
  | nil =>
      unfold foldBodyMatches at h2 ⊢
      exact hon bindings premiseOrigins acc s1 s2 ctrl s2' hrel h2
  | cons pair rest ih =>
      rcases pair with ⟨pred, predCands⟩
      unfold foldBodyMatches at h2 ⊢
      suffices htry : ∀ (cs : List TaggedFact) (cur : α) (t1 t2 : UInt64) (c : MatchControl α) (t2' : UInt64),
          StepRel maxSteps t1 t2 →
          (foldBodyMatches.tryCands bindings premiseOrigins maxSteps onMatch2 pred rest cs cur).run.run t2 = (.ok c, t2') →
          ∃ t1', (foldBodyMatches.tryCands bindings premiseOrigins maxSteps onMatch1 pred rest cs cur).run.run t1 = (.ok c, t1') ∧
            StepRel maxSteps t1' t2' from
        htry predCands acc s1 s2 ctrl s2' hrel h2
      intro cs
      induction cs with
      | nil =>
          intro cur t1 t2 c t2' hrt hcs2
          simp only [foldBodyMatches.tryCands] at hcs2 ⊢
          change (Except.ok (.cont cur), t2) = (Except.ok c, t2') at hcs2
          simp only [Prod.mk.injEq, Except.ok.injEq] at hcs2
          rcases hcs2 with ⟨rfl, rfl⟩
          exact ⟨t1, rfl, hrt⟩
      | cons tf more ihcs =>
          intro cur t1 t2 c t2' hrt hcs2
          unfold foldBodyMatches.tryCands at hcs2 ⊢
          rw [worldM_bind_run] at hcs2 ⊢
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
                              exact ihcs cur t1a t2a c t2' htk hcs2
                          | some bindings' =>
                              rw [hu] at hcs2
                              rw [worldM_bind_run] at hcs2 ⊢
                              cases hsub2 : (foldBodyMatches rest bindings' (unionOrigins premiseOrigins tf.origins) maxSteps cur onMatch2).run.run t2a with
                              | mk rsub2 t2b =>
                                  rw [hsub2] at hcs2
                                  cases rsub2 with
                                  | error _ => cases hcs2
                                  | ok csub =>
                                      rcases ih bindings' (unionOrigins premiseOrigins tf.origins) cur t1a t2a htk csub t2b hsub2 with
                                        ⟨t1b, hsub1, hrelb⟩
                                      rw [hsub1]
                                      cases csub with
                                      | stop final =>
                                          rcases Prod.mk.inj hcs2 with ⟨hc2, rfl⟩; cases hc2
                                          exact ⟨t1b, rfl, hrelb⟩
                                      | cont next =>
                                          exact ihcs next t1b t2b c t2' hrelb hcs2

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
    StepRel maxSteps s s' := by
  have htrans : ∀ a b c, StepRel maxSteps a b → StepRel maxSteps b c → StepRel maxSteps a c := by
    intro a b c hab hbc
    cases maxSteps with
    | none => trivial
    | some limit => exact ⟨hab.1, Nat.le_trans hab.2.1 hbc.2.1, hbc.2.2⟩
  have hcapOf : ∀ a b, StepRel maxSteps a b → StepCapOk maxSteps b := by
    intro a b hab
    cases maxSteps with
    | none => trivial
    | some limit => exact ⟨hab.1, Nat.le_refl _, hab.2.2⟩
  induction cands generalizing bindings premiseOrigins acc s ctrl s' with
  | nil =>
      unfold foldBodyMatches at h
      exact hon bindings premiseOrigins acc s ctrl s' hcap h
  | cons pair rest ih =>
      rcases pair with ⟨pred, predCands⟩
      unfold foldBodyMatches at h
      suffices htry : ∀ (cs : List TaggedFact) (cur : α) (t : UInt64) (c : MatchControl α) (t' : UInt64),
          StepCapOk maxSteps t →
          (foldBodyMatches.tryCands bindings premiseOrigins maxSteps onMatch pred rest cs cur).run.run t = (.ok c, t') →
          StepRel maxSteps t t' from
        htry predCands acc s ctrl s' hcap h
      intro cs
      induction cs with
      | nil =>
          intro cur t c t' ht hcs
          simp only [foldBodyMatches.tryCands] at hcs
          change (Except.ok (.cont cur), t) = (Except.ok c, t') at hcs
          simp only [Prod.mk.injEq] at hcs
          rcases hcs with ⟨_, rfl⟩
          exact ht
      | cons tf more ihcs =>
          intro cur t c t' ht hcs
          unfold foldBodyMatches.tryCands at hcs
          rw [worldM_bind_run] at hcs
          cases htk : (tickWorldStep maxSteps).run.run t with
          | mk rt ta =>
              rw [htk] at hcs
              cases rt with
              | error _ => cases hcs
              | ok _ =>
                  have hrel1 := tickWorldStep_monotone maxSteps t ta ht htk
                  have hcapa := hcapOf t ta hrel1
                  dsimp only at hcs
                  cases hu : unifyPredicate pred tf.fact.predicate bindings with
                  | none =>
                      rw [hu] at hcs
                      exact htrans t ta t' hrel1 (ihcs cur ta c t' hcapa hcs)
                  | some bindings' =>
                      rw [hu] at hcs
                      rw [worldM_bind_run] at hcs
                      cases hsub : (foldBodyMatches rest bindings' (unionOrigins premiseOrigins tf.origins) maxSteps cur onMatch).run.run ta with
                      | mk rsub tb =>
                          rw [hsub] at hcs
                          cases rsub with
                          | error _ => cases hcs
                          | ok csub =>
                              have hrel2 := ih bindings' (unionOrigins premiseOrigins tf.origins) cur ta hcapa csub tb hsub
                              cases csub with
                              | stop final =>
                                  rcases Prod.mk.inj hcs with ⟨_, rfl⟩
                                  exact StepRel.trans hrel1 hrel2
                              | cont next =>
                                  have hrel3 := ihcs next tb c t' (hcapOf ta tb hrel2) hcs
                                  exact htrans t ta t' hrel1 (htrans ta tb t' hrel2 hrel3)

/-- Step-shift preservation for `matchQueryOne`. -/
theorem matchQueryOne_shift (w1 w2 : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hslice : trustedSlice trusted w1.facts = trustedSlice trusted w2.facts)
    (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2) (b : Bool) (s2' : UInt64)
    (h2 : (World.matchQueryOne w2 q trusted st limits ffi).run.run s2 = (.ok b, s2')) :
    ∃ s1', (World.matchQueryOne w1 q trusted st limits ffi).run.run s1 = (.ok b, s1') ∧
      StepRel limits.maxSteps s1' s2' := by
  unfold World.matchQueryOne at h2 ⊢
  dsimp only at h2 ⊢
  rw [computeCandidates_eq_of_trustedSlice_eq w1.facts w2.facts q.body trusted hslice]
  rw [worldM_bind_run] at h2 ⊢
  let onM : Bindings → Array Origin → Bool → WorldM (MatchControl Bool) :=
    fun bindings _ _ => do
      let ok ← evalRuleExpressions q.expressions.toList bindings st ffi limits.maxSteps
      if ok then pure (.stop true) else pure (.cont false)
  cases hf2 : (foldBodyMatches (computeCandidates w2.facts q.body trusted) #[] #[] limits.maxSteps false onM).run.run s2 with
  | mk rf2 s2'' =>
      rw [hf2] at h2
      cases rf2 with
      | error _ => cases h2
      | ok ctrl =>
          have hsh := foldBodyMatches_shift (computeCandidates w2.facts q.body trusted) #[] #[] limits.maxSteps false onM onM s1 s2 hrel ctrl s2''
            (by
              intro bind _ _ t1 t2 c t2' hrt hm2
              dsimp only [onM] at hm2 ⊢
              rw [worldM_bind_run] at hm2 ⊢
              cases he2 : (evalRuleExpressions q.expressions.toList bind st ffi limits.maxSteps).run.run t2 with
              | mk re2 ta2 =>
                  rw [he2] at hm2
                  cases re2 with
                  | error _ => cases hm2
                  | ok ok =>
                      rcases evalRuleExpressions_shift q.expressions.toList bind st ffi limits.maxSteps t1 t2 hrt ok ta2 he2 with
                        ⟨ta1, he1, hrela⟩
                      rw [he1]
                      cases ok <;> (simp only [↓reduceIte, worldM_pure_run] at hm2 ⊢; rcases Prod.mk.inj hm2 with ⟨h2a, rfl⟩; cases h2a; exact ⟨ta1, rfl, hrela⟩))
            hf2
          rcases hsh with ⟨s1'', hf1, hrel''⟩
          rw [hf1]
          cases ctrl <;> (simp only [worldM_pure_run] at h2 ⊢; rcases Prod.mk.inj h2 with ⟨h2a, rfl⟩; cases h2a; exact ⟨s1'', rfl, hrel''⟩)

/-- Step-shift preservation for `matchQueryAll`. -/
theorem matchQueryAll_shift (w1 w2 : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hslice : trustedSlice trusted w1.facts = trustedSlice trusted w2.facts)
    (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2) (b : Bool) (s2' : UInt64)
    (h2 : (World.matchQueryAll w2 q trusted st limits ffi).run.run s2 = (.ok b, s2')) :
    ∃ s1', (World.matchQueryAll w1 q trusted st limits ffi).run.run s1 = (.ok b, s1') ∧
      StepRel limits.maxSteps s1' s2' := by
  unfold World.matchQueryAll at h2 ⊢
  dsimp only at h2 ⊢
  rw [computeCandidates_eq_of_trustedSlice_eq w1.facts w2.facts q.body trusted hslice]
  rw [worldM_bind_run] at h2 ⊢
  let onM : Bindings → Array Origin → (Bool × Bool) → WorldM (MatchControl (Bool × Bool)) :=
    fun bindings _ _ => do
      let ok ← evalRuleExpressions q.expressions.toList bindings st ffi limits.maxSteps
      if ok then pure (.cont (true, true)) else pure (.stop (true, false))
  cases hf2 : (foldBodyMatches (computeCandidates w2.facts q.body trusted) #[] #[] limits.maxSteps (false, true) onM).run.run s2 with
  | mk rf2 s2'' =>
      rw [hf2] at h2
      cases rf2 with
      | error _ => cases h2
      | ok ctrl =>
          have hsh := foldBodyMatches_shift (computeCandidates w2.facts q.body trusted) #[] #[] limits.maxSteps (false, true) onM onM s1 s2 hrel ctrl s2''
            (by
              intro bind _ _ t1 t2 c t2' hrt hm2
              dsimp only [onM] at hm2 ⊢
              rw [worldM_bind_run] at hm2 ⊢
              cases he2 : (evalRuleExpressions q.expressions.toList bind st ffi limits.maxSteps).run.run t2 with
              | mk re2 ta2 =>
                  rw [he2] at hm2
                  cases re2 with
                  | error _ => cases hm2
                  | ok ok =>
                      rcases evalRuleExpressions_shift q.expressions.toList bind st ffi limits.maxSteps t1 t2 hrt ok ta2 he2 with
                        ⟨ta1, he1, hrela⟩
                      rw [he1]
                      cases ok <;> (simp only [↓reduceIte, worldM_pure_run] at hm2 ⊢; rcases Prod.mk.inj hm2 with ⟨h2a, rfl⟩; cases h2a; exact ⟨ta1, rfl, hrela⟩))
            hf2
          rcases hsh with ⟨s1'', hf1, hrel''⟩
          rw [hf1]
          cases ctrl with
          | stop p => rcases p with ⟨saw, ok⟩; simp only [worldM_pure_run] at h2 ⊢; rcases Prod.mk.inj h2 with ⟨h2a, rfl⟩; cases h2a; exact ⟨s1'', rfl, hrel''⟩
          | cont p => rcases p with ⟨saw, ok⟩; simp only [worldM_pure_run] at h2 ⊢; rcases Prod.mk.inj h2 with ⟨h2a, rfl⟩; cases h2a; exact ⟨s1'', rfl, hrel''⟩

theorem matchQueryOne_monotone (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (s : UInt64) (hcap : StepCapOk limits.maxSteps s) (b : Bool) (s' : UInt64)
    (h : (World.matchQueryOne w q trusted st limits ffi).run.run s = (.ok b, s')) :
    StepRel limits.maxSteps s s' := by
  unfold World.matchQueryOne at h
  dsimp only at h
  rw [worldM_bind_run] at h
  let onM : Bindings → Array Origin → Bool → WorldM (MatchControl Bool) :=
    fun bindings _ _ => do
      let ok ← evalRuleExpressions q.expressions.toList bindings st ffi limits.maxSteps
      if ok then pure (.stop true) else pure (.cont false)
  cases hf : (foldBodyMatches (computeCandidates w.facts q.body trusted) #[] #[] limits.maxSteps false onM).run.run s with
  | mk rf s'' =>
      rw [hf] at h
      cases rf with
      | error _ => cases h
      | ok ctrl =>
          have hm := foldBodyMatches_monotone (computeCandidates w.facts q.body trusted) #[] #[] limits.maxSteps false onM s hcap ctrl s''
            (by
              intro bind _ _ t c t' ht hm
              dsimp only [onM] at hm
              rw [worldM_bind_run] at hm
              cases he : (evalRuleExpressions q.expressions.toList bind st ffi limits.maxSteps).run.run t with
              | mk re ta =>
                  rw [he] at hm
                  cases re with
                  | error _ => cases hm
                  | ok ok =>
                      have hmono := evalRuleExpressions_monotone q.expressions.toList bind st ffi limits.maxSteps t ht ok ta he
                      cases ok <;> (simp only [↓reduceIte, worldM_pure_run] at hm; rcases Prod.mk.inj hm with ⟨_, rfl⟩; exact hmono))
            hf
          cases ctrl <;> (simp only [worldM_pure_run] at h; rcases Prod.mk.inj h with ⟨_, rfl⟩; exact hm)

theorem matchQueryAll_monotone (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (s : UInt64) (hcap : StepCapOk limits.maxSteps s) (b : Bool) (s' : UInt64)
    (h : (World.matchQueryAll w q trusted st limits ffi).run.run s = (.ok b, s')) :
    StepRel limits.maxSteps s s' := by
  unfold World.matchQueryAll at h
  dsimp only at h
  rw [worldM_bind_run] at h
  let onM : Bindings → Array Origin → (Bool × Bool) → WorldM (MatchControl (Bool × Bool)) :=
    fun bindings _ _ => do
      let ok ← evalRuleExpressions q.expressions.toList bindings st ffi limits.maxSteps
      if ok then pure (.cont (true, true)) else pure (.stop (true, false))
  cases hf : (foldBodyMatches (computeCandidates w.facts q.body trusted) #[] #[] limits.maxSteps (false, true) onM).run.run s with
  | mk rf s'' =>
      rw [hf] at h
      cases rf with
      | error _ => cases h
      | ok ctrl =>
          have hm := foldBodyMatches_monotone (computeCandidates w.facts q.body trusted) #[] #[] limits.maxSteps (false, true) onM s hcap ctrl s''
            (by
              intro bind _ _ t c t' ht hm
              dsimp only [onM] at hm
              rw [worldM_bind_run] at hm
              cases he : (evalRuleExpressions q.expressions.toList bind st ffi limits.maxSteps).run.run t with
              | mk re ta =>
                  rw [he] at hm
                  cases re with
                  | error _ => cases hm
                  | ok ok =>
                      have hmono := evalRuleExpressions_monotone q.expressions.toList bind st ffi limits.maxSteps t ht ok ta he
                      cases ok <;> (simp only [↓reduceIte, worldM_pure_run] at hm; rcases Prod.mk.inj hm with ⟨_, rfl⟩; exact hmono))
            hf
          cases ctrl with
          | stop p => rcases p with ⟨saw, ok⟩; simp only [worldM_pure_run] at h; rcases Prod.mk.inj h with ⟨_, rfl⟩; exact hm
          | cont p => rcases p with ⟨saw, ok⟩; simp only [worldM_pure_run] at h; rcases Prod.mk.inj h with ⟨_, rfl⟩; exact hm

theorem runSingleRule_monotone (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable) (pending : Array TaggedFact)
    (s : UInt64) (hcap : StepCapOk limits.maxSteps s) (out : Array TaggedFact) (s' : UInt64)
    (h : (World.runSingleRule w sr trusted st limits ffi pending).run.run s = (.ok out, s')) :
    StepRel limits.maxSteps s s' := by
  unfold World.runSingleRule at h
  rcases worldM_bind_elim _ _ s out s' h with ⟨ctrl, sa, hfb, hpost⟩
  have hm := foldBodyMatches_monotone (computeCandidates w.facts sr.rule.body trusted) #[] #[] limits.maxSteps pending _ s hcap ctrl sa
    (by
      intro bind origs a t c t' ht hm
      dsimp only at hm
      rw [worldM_bind_run] at hm
      cases he : (evalRuleExpressions sr.rule.expressions.toList bind st ffi limits.maxSteps).run.run t with
      | mk re ta =>
          rw [he] at hm
          cases re with
          | error _ => cases hm
          | ok ok =>
              have hmono := evalRuleExpressions_monotone sr.rule.expressions.toList bind st ffi limits.maxSteps t ht ok ta he
              dsimp only at hm
              cases ok with
              | false =>
                  simp only [Bool.not_false, ↓reduceIte, worldM_pure_run] at hm
                  rcases Prod.mk.inj hm with ⟨_, rfl⟩
                  exact hmono
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
                  cases hinst : instantiateHead sr.rule.head bind with
                  | error e => rw [hinst] at hm; rw [worldM_throw_bind] at hm; cases hm
                  | ok headFact =>
                      rw [hinst] at hm
                      rw [worldM_pure_bind] at hm
                      split at hm
                      · simp only [worldM_pure_run] at hm; rcases Prod.mk.inj hm with ⟨_, rfl⟩; exact hmono
                      · split at hm
                        · rw [worldM_throw_run] at hm; cases hm
                        · simp only [worldM_pure_run] at hm; rcases Prod.mk.inj hm with ⟨_, rfl⟩; exact hmono)
    hfb
  cases ctrl <;> (simp only [worldM_pure_run] at hpost; rcases Prod.mk.inj hpost with ⟨_, rfl⟩; exact hm)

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
      StepRel limits.maxSteps s1' s2' := by
  have hmem_auth : ∀ (tf : TaggedFact), authorityTrustedOrigins.trusts tf.origins = true →
      w1.facts.contains tf = w2.facts.contains tf := by
    intro tf htr
    have hcont : ∀ (fs : Array TaggedFact),
        fs.contains tf = (trustedSlice authorityTrustedOrigins fs).any (tf == ·) := by
      intro fs
      have h1 : fs.contains tf = fs.toList.any (tf == ·) := by
        simp [Array.contains, Array.any_toList]
      rw [h1]
      unfold trustedSlice
      induction fs.toList with
      | nil => rfl
      | cons y ys ih =>
          simp only [List.any_cons, List.filter_cons]
          cases hyt : authorityTrustedOrigins.trusts y.origins with
          | true => simp [ih]
          | false =>
              have hneq : (tf == y) = false := by
                cases heq : (tf == y) with
                | false => rfl
                | true =>
                    have ho : tf.origins = y.origins := by
                      have : (tf.origins == y.origins) = true := by
                        have hsplit : (tf.origins == y.origins && tf.fact == y.fact) = true := heq
                        exact (Bool.and_eq_true _ _).mp hsplit |>.1
                      exact eq_of_beq this
                    rw [← ho, htr] at hyt; cases hyt
              simp [hneq, ih]
    rw [hcont w1.facts, hcont w2.facts, hslice]
  unfold World.runSingleRule at h2 ⊢
  dsimp only at h2 ⊢
  rw [computeCandidates_eq_of_trustedSlice_eq w1.facts w2.facts sr.rule.body authorityTrustedOrigins hslice]
  have hcandsTrust : ∀ pair ∈ computeCandidates w2.facts sr.rule.body authorityTrustedOrigins,
      ∀ tf ∈ pair.2, ∀ o ∈ tf.origins.toList, o ∈ authorityTrustedOrigins.origins.toList := by
    intro pair hpair tf htf o ho
    unfold computeCandidates at hpair
    rcases List.mem_map.mp hpair with ⟨pred, _, hpeq⟩
    subst hpeq
    simp only [List.mem_filter, Bool.and_eq_true] at htf
    exact (trusts_iff authorityTrustedOrigins tf.origins).mp htf.2.2 o ho
  have hsrMem : sr.origin ∈ authorityTrustedOrigins.origins.toList := by
    rcases hsrorig with h | h <;> simp [h, authorityTrustedOrigins]
  have hgen : ∀ (f1 f2 : Bindings → Array Origin → Array TaggedFact → WorldM (MatchControl (Array TaggedFact)))
      (cands : List (Predicate × List TaggedFact)) (binds : Bindings) (origs : Array Origin)
      (acc : Array TaggedFact) (t1 t2 : UInt64) (ctrl : MatchControl (Array TaggedFact)) (t2' : UInt64),
      (∀ b os a u1 u2 c u2',
        (∀ o ∈ os.toList, o ∈ authorityTrustedOrigins.origins.toList) →
        StepRel limits.maxSteps u1 u2 →
        (f2 b os a).run.run u2 = (.ok c, u2') →
        ∃ u1', (f1 b os a).run.run u1 = (.ok c, u1') ∧ StepRel limits.maxSteps u1' u2') →
      (∀ o ∈ origs.toList, o ∈ authorityTrustedOrigins.origins.toList) →
      (∀ pair ∈ cands, ∀ tf ∈ pair.2, ∀ o ∈ tf.origins.toList, o ∈ authorityTrustedOrigins.origins.toList) →
      StepRel limits.maxSteps t1 t2 →
      (foldBodyMatches cands binds origs limits.maxSteps acc f2).run.run t2 = (.ok ctrl, t2') →
      ∃ t1', (foldBodyMatches cands binds origs limits.maxSteps acc f1).run.run t1 = (.ok ctrl, t1') ∧
        StepRel limits.maxSteps t1' t2' := by
    intro f1 f2 cands
    induction cands with
    | nil =>
        intro binds origs acc t1 t2 ctrl t2' hf horig _ hrt hm2
        unfold foldBodyMatches at hm2 ⊢
        exact hf binds origs acc t1 t2 ctrl t2' horig hrt hm2
    | cons pair rest ih =>
        rcases pair with ⟨pred, predCands⟩
        intro binds origs acc t1 t2 ctrl t2' hf horig hcands hrt hm2
        unfold foldBodyMatches at hm2 ⊢
        have hpairQ := hcands (pred, predCands) (.head _)
        have hrestQ : ∀ p ∈ rest, ∀ tf ∈ p.2, ∀ o ∈ tf.origins.toList, o ∈ authorityTrustedOrigins.origins.toList :=
          fun p hp => hcands p (.tail _ hp)
        suffices htry : ∀ (cs : List TaggedFact) (cur : Array TaggedFact) (u1 u2 : UInt64)
            (c : MatchControl (Array TaggedFact)) (u2' : UInt64),
            (∀ tf ∈ cs, ∀ o ∈ tf.origins.toList, o ∈ authorityTrustedOrigins.origins.toList) →
            StepRel limits.maxSteps u1 u2 →
            (foldBodyMatches.tryCands binds origs limits.maxSteps f2 pred rest cs cur).run.run u2 = (.ok c, u2') →
            ∃ u1', (foldBodyMatches.tryCands binds origs limits.maxSteps f1 pred rest cs cur).run.run u1 = (.ok c, u1') ∧
              StepRel limits.maxSteps u1' u2' from
          htry predCands acc t1 t2 ctrl t2' hpairQ hrt hm2
        intro cs
        induction cs with
        | nil =>
            intro cur u1 u2 c u2' _ hru hcs2
            simp only [foldBodyMatches.tryCands, worldM_pure_run] at hcs2 ⊢
            rcases Prod.mk.inj hcs2 with ⟨hc, rfl⟩; cases hc
            exact ⟨u1, rfl, hru⟩
        | cons tf more ihcs =>
            intro cur u1 u2 c u2' hcsQ hru hcs2
            unfold foldBodyMatches.tryCands at hcs2 ⊢
            rw [worldM_bind_run] at hcs2 ⊢
            have htk := tickWorldStep_shift limits.maxSteps u1 u2 hru
            cases ht2 : (tickWorldStep limits.maxSteps).run.run u2 with
            | mk rt2 u2a =>
                rw [ht2] at hcs2 htk
                cases rt2 with
                | error _ => cases hcs2
                | ok _ =>
                    cases ht1 : (tickWorldStep limits.maxSteps).run.run u1 with
                    | mk rt1 u1a =>
                        rw [ht1] at htk
                        cases rt1 with
                        | error _ => exact False.elim htk
                        | ok _ =>
                            dsimp only at hcs2 ⊢
                            cases hu : unifyPredicate pred tf.fact.predicate binds with
                            | none =>
                                rw [hu] at hcs2
                                exact ihcs cur u1a u2a c u2' (fun t ht => hcsQ t (.tail _ ht)) htk hcs2
                            | some bindings' =>
                                rw [hu] at hcs2
                                have horig' : ∀ o ∈ (unionOrigins origs tf.origins).toList, o ∈ authorityTrustedOrigins.origins.toList := by
                                  intro o ho
                                  rcases (mem_unionOrigins_iff o origs tf.origins).mp ho with h1 | h2
                                  · exact horig o h1
                                  · exact hcsQ tf (.head _) o h2
                                rw [worldM_bind_run] at hcs2 ⊢
                                cases hsub2 : (foldBodyMatches rest bindings' (unionOrigins origs tf.origins) limits.maxSteps cur f2).run.run u2a with
                                | mk rsub2 u2b =>
                                    rw [hsub2] at hcs2
                                    cases rsub2 with
                                    | error _ => cases hcs2
                                    | ok csub =>
                                        rcases ih bindings' (unionOrigins origs tf.origins) cur u1a u2a csub u2b hf horig' hrestQ htk hsub2 with
                                          ⟨u1b, hsub1, hrelb⟩
                                        rw [hsub1]
                                        cases csub with
                                        | stop final =>
                                            rcases Prod.mk.inj hcs2 with ⟨hc2, rfl⟩; cases hc2
                                            exact ⟨u1b, rfl, hrelb⟩
                                        | cont next =>
                                            exact ihcs next u1b u2b c u2' (fun t ht => hcsQ t (.tail _ ht)) hrelb hcs2
  rcases worldM_bind_elim _ _ s2 out s2' h2 with ⟨ctrl, s2a, hf2, hpost⟩
  cases ctrl <;>
    (simp only [worldM_pure_run] at hpost
     rcases Prod.mk.inj hpost with ⟨hf, rfl⟩; cases hf
     refine (fun ⟨s1a, hf1, hrel''⟩ =>
       ⟨s1a, worldM_bind_intro _ _ s1 s1a s1a _ out hf1 rfl, hrel''⟩)
       (hgen _ _ (computeCandidates w2.facts sr.rule.body authorityTrustedOrigins) #[] #[] pending s1 s2 _ s2a
         ?_ (by simp) hcandsTrust hrel hf2))
  all_goals
    intro binds origs acc t1 t2 c t2' horig hrt hm2
    rw [worldM_bind_run] at hm2 ⊢
    cases he2 : (evalRuleExpressions sr.rule.expressions.toList binds st ffi limits.maxSteps).run.run t2 with
    | mk re2 ta2 =>
        rw [he2] at hm2
        cases re2 with
        | error _ => cases hm2
        | ok ok =>
            rcases evalRuleExpressions_shift sr.rule.expressions.toList binds st ffi limits.maxSteps t1 t2 hrt ok ta2 he2 with
              ⟨ta1, he1, hrela⟩
            rw [he1]
            dsimp only at hm2 ⊢
            cases ok with
            | false =>
                simp only [Bool.not_false, ↓reduceIte, worldM_pure_run] at hm2 ⊢
                rcases Prod.mk.inj hm2 with ⟨h2a, rfl⟩; cases h2a
                exact ⟨ta1, rfl, hrela⟩
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
                cases hinst : instantiateHead sr.rule.head binds with
                | error e => rw [hinst] at hm2; rw [worldM_throw_bind] at hm2; cases hm2
                | ok headFact =>
                    rw [hinst] at hm2
                    rw [worldM_pure_bind] at hm2 ⊢
                    have htr : authorityTrustedOrigins.trusts (insertOrigin sr.origin origs) = true := by
                      apply (trusts_iff _ _).mpr
                      intro o ho
                      rcases (mem_insertOrigin_iff sr.origin o origs).mp ho with rfl | hm
                      · exact hsrMem
                      · exact horig o hm
                    have hcontains := hmem_auth { origins := insertOrigin sr.origin origs, fact := headFact } htr
                    rw [hcontains]
                    split at hm2
                    · rename_i hc
                      simp only [hc, ↓reduceIte, worldM_pure_run] at hm2 ⊢
                      rcases Prod.mk.inj hm2 with ⟨h2a, rfl⟩; cases h2a
                      exact ⟨ta1, rfl, hrela⟩
                    · rename_i hc
                      simp only [hc]
                      split at hm2
                      · rw [worldM_throw_run] at hm2; cases hm2
                      · rename_i hlt2
                        have hlt1 : ¬ (w1.facts.size + acc.size ≥ limits.maxFacts.toNat) := by omega
                        simp only [hlt1, ↓reduceIte, worldM_pure_run] at hm2 ⊢
                        rcases Prod.mk.inj hm2 with ⟨h2a, rfl⟩; cases h2a
                        exact ⟨ta1, rfl, hrela⟩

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
  have hmatchAny : ∀ (m1 m2 : Rule → TrustedOrigins → WorldM Bool) (qs : List Rule),
      (∀ q ∈ qs, ∀ s1 s2 b s2',
        let t := resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys
        StepRel limits.maxSteps s1 s2 →
        (m2 q t).run.run s2 = (.ok b, s2') →
        ∃ s1', (m1 q t).run.run s1 = (.ok b, s1') ∧ StepRel limits.maxSteps s1' s2') →
      ∀ s1 s2 b s2', StepRel limits.maxSteps s1 s2 →
      (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys m2 qs).run.run s2 = (.ok b, s2') →
      ∃ s1', (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys m1 qs).run.run s1 = (.ok b, s1') ∧
        StepRel limits.maxSteps s1' s2' := by
    intro m1 m2 qs hms
    induction qs with
    | nil =>
        intro s1 s2 b s2' hrs hq2
        simp only [World.matchAnyQuery] at hq2 ⊢
        change (Except.ok false, s2) = (Except.ok b, s2') at hq2
        simp only [Prod.mk.injEq, Except.ok.injEq] at hq2
        rcases hq2 with ⟨rfl, rfl⟩
        exact ⟨s1, rfl, hrs⟩
    | cons q rest ih =>
        intro s1 s2 b s2' hrs hq2
        unfold World.matchAnyQuery at hq2 ⊢
        rw [worldM_bind_run] at hq2 ⊢
        cases hm2 : (m2 q (resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys)).run.run s2 with
        | mk rm2 s2a =>
            rw [hm2] at hq2
            cases rm2 with
            | error _ => cases hq2
            | ok matched =>
                rcases hms q (.head _) s1 s2 matched s2a hrs hm2 with ⟨s1a, hm1, hrela⟩
                rw [hm1]
                dsimp only at hq2 ⊢
                cases matched with
                | true =>
                    simp only [↓reduceIte, worldM_pure_run] at hq2 ⊢
                    rcases Prod.mk.inj hq2 with ⟨h2a, rfl⟩; cases h2a
                    exact ⟨s1a, rfl, hrela⟩
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hq2 ⊢
                    exact ih (fun q' hq' => hms q' (.tail _ hq')) s1a s2a b s2' hrela hq2
  unfold World.evalCheck at h2 ⊢
  dsimp only at h2 ⊢
  cases hkind : sc.check.kind with
  | one =>
      simp only [hkind] at h2 ⊢
      cases ha2 : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys
          (fun q t => World.matchQueryOne w2 q t st limits ffi) sc.check.queries.toList).run.run w2.steps with
      | mk ra2 s2' =>
          rw [ha2] at h2
          cases ra2 with
          | error _ => cases h2
          | ok p =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl⟩
              rcases hmatchAny (fun q t => World.matchQueryOne w1 q t st limits ffi)
                (fun q t => World.matchQueryOne w2 q t st limits ffi) sc.check.queries.toList
                (fun q hq s1 s2 b s2a hrs => matchQueryOne_shift w1 w2 q _ st limits ffi (hslice q hq) s1 s2 hrs b s2a)
                w1.steps w2.steps p s2' hrel ha2 with ⟨s1', ha1, hrel'⟩
              rw [ha1]
              exact ⟨{ w1 with steps := s1' }, rfl, rfl, hrel'⟩
  | all =>
      simp only [hkind] at h2 ⊢
      cases ha2 : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys
          (fun q t => World.matchQueryAll w2 q t st limits ffi) sc.check.queries.toList).run.run w2.steps with
      | mk ra2 s2' =>
          rw [ha2] at h2
          cases ra2 with
          | error _ => cases h2
          | ok p =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl⟩
              rcases hmatchAny (fun q t => World.matchQueryAll w1 q t st limits ffi)
                (fun q t => World.matchQueryAll w2 q t st limits ffi) sc.check.queries.toList
                (fun q hq s1 s2 b s2a hrs => matchQueryAll_shift w1 w2 q _ st limits ffi (hslice q hq) s1 s2 hrs b s2a)
                w1.steps w2.steps p s2' hrel ha2 with ⟨s1', ha1, hrel'⟩
              rw [ha1]
              exact ⟨{ w1 with steps := s1' }, rfl, rfl, hrel'⟩
  | reject =>
      simp only [hkind] at h2 ⊢
      rw [worldM_map_run] at h2 ⊢
      cases ha2 : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys
          (fun q t => World.matchQueryOne w2 q t st limits ffi) sc.check.queries.toList).run.run w2.steps with
      | mk ra2 s2' =>
          rw [ha2] at h2
          cases ra2 with
          | error _ => cases h2
          | ok p =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl⟩
              rcases hmatchAny (fun q t => World.matchQueryOne w1 q t st limits ffi)
                (fun q t => World.matchQueryOne w2 q t st limits ffi) sc.check.queries.toList
                (fun q hq s1 s2 b s2a hrs => matchQueryOne_shift w1 w2 q _ st limits ffi (hslice q hq) s1 s2 hrs b s2a)
                w1.steps w2.steps p s2' hrel ha2 with ⟨s1', ha1, hrel'⟩
              rw [ha1]
              exact ⟨{ w1 with steps := s1' }, rfl, rfl, hrel'⟩

theorem evalCheck_monotone (w : World) (sc : ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hcap : StepCapOk limits.maxSteps w.steps) (w' : World) (passed : Bool)
    (h : w.evalCheck sc st extKeys limits ffi = .ok (w', passed)) :
    w'.facts = w.facts ∧ StepRel limits.maxSteps w.steps w'.steps := by
  have hmatchMono : ∀ (m : Rule → TrustedOrigins → WorldM Bool) (qs : List Rule),
      (∀ q t s b s', StepCapOk limits.maxSteps s → (m q t).run.run s = (.ok b, s') → StepRel limits.maxSteps s s') →
      ∀ s b s', StepCapOk limits.maxSteps s →
      (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys m qs).run.run s = (.ok b, s') →
      StepRel limits.maxSteps s s' := by
    intro m qs hm
    induction qs with
    | nil =>
        intro s b s' hs hq
        simp only [World.matchAnyQuery] at hq
        change (Except.ok false, s) = (Except.ok b, s') at hq
        simp only [Prod.mk.injEq] at hq; rcases hq with ⟨_, rfl⟩; exact hs
    | cons q rest ih =>
        intro s b s' hs hq
        unfold World.matchAnyQuery at hq
        rw [worldM_bind_run] at hq
        cases h1 : (m q (resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys)).run.run s with
        | mk r1 sa =>
            rw [h1] at hq
            cases r1 with
            | error _ => cases hq
            | ok matched =>
                have hr1 := hm q _ s matched sa hs h1
                dsimp only at hq
                cases matched with
                | true =>
                    simp only [↓reduceIte, worldM_pure_run] at hq
                    rcases Prod.mk.inj hq with ⟨_, rfl⟩; exact hr1
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hq
                    exact StepRel.trans hr1 (ih sa b s' (StepRel.capRight hr1) hq)
  unfold World.evalCheck at h
  dsimp only at h
  cases hkind : sc.check.kind with
  | one =>
      simp only [hkind] at h
      cases ha : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys
          (fun q t => World.matchQueryOne w q t st limits ffi) sc.check.queries.toList).run.run w.steps with
      | mk ra s' =>
          rw [ha] at h; cases ra with
          | error _ => cases h
          | ok p =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              exact ⟨rfl, hmatchMono _ _ (fun q t s b s' hs => matchQueryOne_monotone w q t st limits ffi s hs b s') w.steps p s' hcap ha⟩
  | all =>
      simp only [hkind] at h
      cases ha : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys
          (fun q t => World.matchQueryAll w q t st limits ffi) sc.check.queries.toList).run.run w.steps with
      | mk ra s' =>
          rw [ha] at h; cases ra with
          | error _ => cases h
          | ok p =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              exact ⟨rfl, hmatchMono _ _ (fun q t s b s' hs => matchQueryAll_monotone w q t st limits ffi s hs b s') w.steps p s' hcap ha⟩
  | reject =>
      simp only [hkind] at h
      rw [worldM_map_run] at h
      cases ha : (World.matchAnyQuery sc.origin sc.blockScopes st.publicKeys extKeys
          (fun q t => World.matchQueryOne w q t st limits ffi) sc.check.queries.toList).run.run w.steps with
      | mk ra s' =>
          rw [ha] at h; cases ra with
          | error _ => cases h
          | ok p =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              exact ⟨rfl, hmatchMono _ _ (fun q t s b s' hs => matchQueryOne_monotone w q t st limits ffi s hs b s') w.steps p s' hcap ha⟩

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
  have hmatchAny : ∀ (qs : List Rule),
      (∀ q ∈ qs,
        let t := resolveTrustedOrigins .authorizer q.scopes authorizerScopes st.publicKeys extKeys
        trustedSlice t w1.facts = trustedSlice t w2.facts) →
      ∀ s1 s2 b s2', StepRel limits.maxSteps s1 s2 →
      (World.matchAnyQuery .authorizer authorizerScopes st.publicKeys extKeys
        (fun q t => World.matchQueryOne w2 q t st limits ffi) qs).run.run s2 = (.ok b, s2') →
      ∃ s1', (World.matchAnyQuery .authorizer authorizerScopes st.publicKeys extKeys
        (fun q t => World.matchQueryOne w1 q t st limits ffi) qs).run.run s1 = (.ok b, s1') ∧
        StepRel limits.maxSteps s1' s2' := by
    intro qs hqs
    induction qs with
    | nil =>
        intro s1 s2 b s2' hrs hq2
        simp only [World.matchAnyQuery] at hq2 ⊢
        change (Except.ok false, s2) = (Except.ok b, s2') at hq2
        simp only [Prod.mk.injEq, Except.ok.injEq] at hq2
        rcases hq2 with ⟨rfl, rfl⟩
        exact ⟨s1, rfl, hrs⟩
    | cons q rest ih =>
        intro s1 s2 b s2' hrs hq2
        unfold World.matchAnyQuery at hq2 ⊢
        rw [worldM_bind_run] at hq2 ⊢
        cases hm2 : (World.matchQueryOne w2 q _ st limits ffi).run.run s2 with
        | mk rm2 s2a =>
            rw [hm2] at hq2
            cases rm2 with
            | error _ => cases hq2
            | ok matched =>
                rcases matchQueryOne_shift w1 w2 q _ st limits ffi (hqs q (.head _)) s1 s2 hrs matched s2a hm2 with
                  ⟨s1a, hm1, hrela⟩
                rw [hm1]
                dsimp only at hq2 ⊢
                cases matched with
                | true =>
                    simp only [↓reduceIte, worldM_pure_run] at hq2 ⊢
                    rcases Prod.mk.inj hq2 with ⟨h2a, rfl⟩; cases h2a
                    exact ⟨s1a, rfl, hrela⟩
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hq2 ⊢
                    exact ih (fun q' hq' => hqs q' (.tail _ hq')) s1a s2a b s2' hrela hq2
  unfold World.evalPolicies at h2 ⊢
  dsimp only at h2 ⊢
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
        rw [ha2] at h2
        cases ra2 with
        | error _ => cases h2
        | ok out =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            rcases hloop 0 policies.toList w1.steps w2.steps out s2' hslice hrel ha2 with ⟨s1', ha1, hrel'⟩
            rw [ha1]
            exact ⟨{ w1 with steps := s1' }, rfl, hrel'⟩
  intro idx ps
  induction ps generalizing idx with
  | nil =>
      intro s1 s2 out s2' _ hrs hl2
      simp only [World.evalPolicies.loop] at hl2 ⊢
      change (Except.ok .noMatch, s2) = (Except.ok out, s2') at hl2
      simp only [Prod.mk.injEq, Except.ok.injEq] at hl2
      rcases hl2 with ⟨rfl, rfl⟩
      exact ⟨s1, rfl, hrs⟩
  | cons pol rest ih =>
      intro s1 s2 out s2' hps hrs hl2
      unfold World.evalPolicies.loop at hl2 ⊢
      rw [worldM_bind_run] at hl2 ⊢
      cases hm2 : (World.matchAnyQuery .authorizer authorizerScopes st.publicKeys extKeys
          (fun q t => World.matchQueryOne w2 q t st limits ffi) pol.queries.toList).run.run s2 with
      | mk rm2 s2a =>
          rw [hm2] at hl2
          cases rm2 with
          | error _ => cases hl2
          | ok matched =>
              rcases hmatchAny pol.queries.toList (hps pol (.head _)) s1 s2 matched s2a hrs hm2 with
                ⟨s1a, hm1, hrela⟩
              rw [hm1]
              dsimp only at hl2 ⊢
              cases matched with
              | true =>
                  simp only [↓reduceIte] at hl2 ⊢
                  cases hpk : pol.kind <;>
                    (simp only [hpk, worldM_pure_run] at hl2 ⊢; rcases Prod.mk.inj hl2 with ⟨h2a, rfl⟩; cases h2a; exact ⟨s1a, rfl, hrela⟩)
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
  unfold World.query at h2 ⊢
  dsimp only at h2 ⊢
  rw [computeCandidates_eq_of_trustedSlice_eq w1.facts w2.facts q.body _ hslice]
  split at h2
  · cases h2
  · rename_i facts steps' hact2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩
    rcases worldM_bind_elim _ _ w2.steps facts steps' hact2 with ⟨ctrl, s2a, hf2, hpost⟩
    have hsame : ∀ (f : Bindings → Array Origin → Array Fact → WorldM (MatchControl (Array Fact))),
        (∀ bind origs acc t1 t2 c t2', StepRel limits.maxSteps t1 t2 →
          (f bind origs acc).run.run t2 = (.ok c, t2') →
          ∃ t1', (f bind origs acc).run.run t1 = (.ok c, t1') ∧ StepRel limits.maxSteps t1' t2') →
        (foldBodyMatches (computeCandidates w2.facts q.body (resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys extKeys))
          #[] #[] limits.maxSteps #[] f).run.run w2.steps = (.ok ctrl, s2a) →
        ∃ s1a, (foldBodyMatches (computeCandidates w2.facts q.body (resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys extKeys))
          #[] #[] limits.maxSteps #[] f).run.run w1.steps = (.ok ctrl, s1a) ∧
          StepRel limits.maxSteps s1a s2a :=
      fun f hf => foldBodyMatches_shift _ #[] #[] limits.maxSteps #[] f f w1.steps w2.steps hrel ctrl s2a hf
    rcases hsame _
        (by
          intro bind _ acc t1 t2 c t2' hrt hm2
          rw [worldM_bind_run] at hm2 ⊢
          cases he2 : (evalRuleExpressions q.expressions.toList bind st ffi limits.maxSteps).run.run t2 with
          | mk re2 ta2 =>
              rw [he2] at hm2
              cases re2 with
              | error _ => cases hm2
              | ok ok =>
                  rcases evalRuleExpressions_shift q.expressions.toList bind st ffi limits.maxSteps t1 t2 hrt ok ta2 he2 with
                    ⟨ta1, he1, hrela⟩
                  rw [he1]
                  dsimp only at hm2 ⊢
                  cases ok with
                  | false =>
                      simp only [Bool.not_false, ↓reduceIte, worldM_pure_run] at hm2 ⊢
                      rcases Prod.mk.inj hm2 with ⟨h2a, rfl⟩; cases h2a
                      exact ⟨ta1, rfl, hrela⟩
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
                      cases hinst : instantiateHead q.head bind with
                      | error e => rw [hinst] at hm2; rw [worldM_throw_bind] at hm2; cases hm2
                      | ok headFact =>
                          rw [hinst] at hm2
                          rw [worldM_pure_bind] at hm2 ⊢
                          simp only [worldM_pure_run] at hm2 ⊢
                          rcases Prod.mk.inj hm2 with ⟨h2a, rfl⟩; cases h2a
                          exact ⟨ta1, rfl, hrela⟩)
        hf2 with ⟨s1a, hf1, hrel'⟩
    cases ctrl <;>
      (simp only [worldM_pure_run] at hpost
       rcases Prod.mk.inj hpost with ⟨hf, rfl⟩; cases hf
       refine ⟨{ w1 with steps := s1a }, ?_, hrel'⟩
       rw [worldM_bind_run, hf1]
       rfl)

/-! ### Section 6: Scope Isolation for `World.runRules` & Attenuation Monotonicity -/

private theorem foldlM_runSingleRule_authority_shift (w1 w2 : World)
    (rrT : List (ScopedRule × TrustedOrigins))
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hrrT : ∀ p ∈ rrT, (p.1.origin = .authorizer ∨ p.1.origin = .block 0) ∧ p.2 = authorityTrustedOrigins)
    (hslice : trustedSlice authorityTrustedOrigins w1.facts = trustedSlice authorityTrustedOrigins w2.facts)
    (hsize : w1.facts.size ≤ w2.facts.size)
    (pending : Array TaggedFact) (s1 s2 : UInt64) (hrel : StepRel limits.maxSteps s1 s2)
    (out : Array TaggedFact) (s2' : UInt64)
    (h2 : (rrT.foldlM (init := pending) fun acc (sr, trusted) =>
        World.runSingleRule w2 sr trusted st limits ffi acc).run.run s2 = (.ok out, s2')) :
    ∃ s1', (rrT.foldlM (init := pending) fun acc (sr, trusted) =>
        World.runSingleRule w1 sr trusted st limits ffi acc).run.run s1 = (.ok out, s1') ∧
      StepRel limits.maxSteps s1' s2' := by
  induction rrT generalizing pending s1 s2 with
  | nil =>
      simp only [List.foldlM_nil] at h2 ⊢
      change (Except.ok pending, s2) = (Except.ok out, s2') at h2
      simp only [Prod.mk.injEq, Except.ok.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      exact ⟨s1, rfl, hrel⟩
  | cons p rest ih =>
      rcases p with ⟨sr, trusted⟩
      rcases hrrT (sr, trusted) (.head _) with ⟨hsrorig, rfl⟩
      simp only [List.foldlM_cons] at h2 ⊢
      rw [worldM_bind_run] at h2 ⊢
      cases hs2 : (World.runSingleRule w2 sr authorityTrustedOrigins st limits ffi pending).run.run s2 with
      | mk rs2 s2a =>
          rw [hs2] at h2
          cases rs2 with
          | error _ => cases h2
          | ok mid =>
              rcases runSingleRule_authority_shift w1 w2 sr st limits ffi pending hsrorig hslice hsize s1 s2 hrel mid s2a hs2 with
                ⟨s1a, hs1, hrela⟩
              rw [hs1]
              exact ih (fun q hq => hrrT q (.tail _ hq)) mid s1a s2a hrela h2

private theorem foldlM_runSingleRule_attenuation_props (w : World)
    (rrB : List (ScopedRule × TrustedOrigins))
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hrrB : ∀ p ∈ rrB, ∃ k ≥ 1, p.1.origin = .block k)
    (pending : Array TaggedFact) (s : UInt64) (hcap : StepCapOk limits.maxSteps s)
    (out : Array TaggedFact) (s' : UInt64)
    (h : (rrB.foldlM (init := pending) fun acc (sr, trusted) =>
        World.runSingleRule w sr trusted st limits ffi acc).run.run s = (.ok out, s')) :
    trustedSlice authorityTrustedOrigins out = trustedSlice authorityTrustedOrigins pending ∧
    pending.size ≤ out.size ∧
    StepRel limits.maxSteps s s' := by
  have hstepAppend : ∀ (sr : ScopedRule) (trusted : TrustedOrigins) (acc : Array TaggedFact)
      (t : UInt64) (res : Array TaggedFact) (t' : UInt64),
      (∃ k ≥ 1, sr.origin = .block k) →
      (World.runSingleRule w sr trusted st limits ffi acc).run.run t = (.ok res, t') →
      trustedSlice authorityTrustedOrigins res = trustedSlice authorityTrustedOrigins acc ∧ acc.size ≤ res.size := by
    intro sr trusted acc t res t' ⟨k, hk, hsrk⟩ hsr
    let P (a : Array TaggedFact) : Prop :=
      trustedSlice authorityTrustedOrigins a = trustedSlice authorityTrustedOrigins acc ∧ acc.size ≤ a.size
    unfold World.runSingleRule at hsr
    rcases worldM_bind_elim _ _ t res t' hsr with ⟨ctrl, sa, hfb, hpost⟩
    have hinv := foldBodyMatches_invariant P (fun _ => True)
      (computeCandidates w.facts sr.rule.body trusted) #[] #[] limits.maxSteps acc _
      t ctrl sa ⟨rfl, Nat.le_refl _⟩ (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (by
        intro b origs a s0 c s1 ha _ hm
        dsimp only at hm
        rw [worldM_bind_run] at hm
        cases he : (evalRuleExpressions sr.rule.expressions.toList b st ffi limits.maxSteps).run.run s0 with
        | mk re sb =>
            rw [he] at hm
            cases re with
            | error _ => cases hm
            | ok ok =>
                dsimp only at hm
                cases ok with
                | false =>
                    simp only [Bool.not_false, ↓reduceIte, worldM_pure_run] at hm
                    rcases Prod.mk.inj hm with ⟨hc, _⟩; cases hc; exact ha
                | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
                    cases hinst : instantiateHead sr.rule.head b with
                    | error e => rw [hinst] at hm; rw [worldM_throw_bind] at hm; cases hm
                    | ok headFact =>
                        rw [hinst] at hm
                        rw [worldM_pure_bind] at hm
                        let tf : TaggedFact := { origins := insertOrigin sr.origin origs, fact := headFact }
                        by_cases hcont : w.facts.contains tf || a.contains tf
                        · simp only [tf, hcont, ↓reduceIte, worldM_pure_run] at hm
                          rcases Prod.mk.inj hm with ⟨hc, _⟩; cases hc; exact ha
                        · simp only [tf, hcont, Bool.false_eq_true, ↓reduceIte] at hm
                          by_cases hlim : w.facts.size + a.size ≥ limits.maxFacts.toNat
                          · simp only [hlim, ↓reduceIte, worldM_throw_run] at hm; cases hm
                          · simp only [hlim, ↓reduceIte, worldM_pure_run] at hm
                            rcases Prod.mk.inj hm with ⟨hc, _⟩; cases hc
                            dsimp only [matchCtrlVal]
                            refine ⟨?_, by simp; omega⟩
                            unfold trustedSlice
                            rw [Array.toList_push, List.filter_append]
                            have hnot : authorityTrustedOrigins.trusts (insertOrigin sr.origin origs) = false := by
                              apply authority_not_trusts_block_ge_one _ k hk
                              rw [← hsrk]
                              exact mem_insertOrigin_self sr.origin origs
                            simp [hnot]
                            exact ha.1)
      hfb
    cases ctrl with
    | cont final =>
        simp only [worldM_pure_run] at hpost
        rcases Prod.mk.inj hpost with ⟨hf, _⟩; cases hf; exact hinv
    | stop final =>
        simp only [worldM_pure_run] at hpost
        rcases Prod.mk.inj hpost with ⟨hf, _⟩; cases hf; exact hinv
  induction rrB generalizing pending s with
  | nil =>
      simp only [List.foldlM_nil] at h
      change (Except.ok pending, s) = (Except.ok out, s') at h
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, Nat.le_refl _, hcap⟩
  | cons p rest ih =>
      rcases p with ⟨sr, trusted⟩
      simp only [List.foldlM_cons] at h
      rw [worldM_bind_run] at h
      cases h1 : (World.runSingleRule w sr trusted st limits ffi pending).run.run s with
      | mk r1 sa =>
          rw [h1] at h
          cases r1 with
          | error _ => cases h
          | ok mid =>
              have happ := hstepAppend sr trusted pending s mid sa (hrrB (sr, trusted) (.head _)) h1
              have hmono := runSingleRule_monotone w sr trusted st limits ffi pending s hcap mid sa h1
              rcases ih (fun q hq => hrrB q (.tail _ hq)) mid sa (StepRel.capRight hmono) h with ⟨hsl, hsz, hst⟩
              exact ⟨by rw [hsl, happ.1], Nat.le_trans happ.2 hsz, StepRel.trans hmono hst⟩

/-- Once `rrT` produces no new facts on `cur`, any remaining iterations of `rrT ++ rrB`
    preserve `trustedSlice authorityTrustedOrigins` and never decrease `steps`. -/
private theorem iterate_tail_preserves_authority_slice
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (rrT rrB : Array (ScopedRule × TrustedOrigins))
    (hrrT : ∀ p ∈ rrT.toList, (p.1.origin = .authorizer ∨ p.1.origin = .block 0) ∧ p.2 = authorityTrustedOrigins)
    (hrrB : ∀ p ∈ rrB.toList, ∃ k ≥ 1, p.1.origin = .block k)
    (fuel : Nat) (cur w' : World)
    (hfixed : ∀ s1 s2, StepRel limits.maxSteps s1 s2 →
      ∀ mid s2', (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
        World.runSingleRule cur sr t st limits ffi acc).run.run s2 = (.ok mid, s2') → mid = #[])
    (hcap : StepCapOk limits.maxSteps cur.steps)
    (hrun : World.runRules.iterate st limits ffi (rrT ++ rrB) fuel cur = .ok w') :
    trustedSlice authorityTrustedOrigins w'.facts = trustedSlice authorityTrustedOrigins cur.facts ∧
    StepRel limits.maxSteps cur.steps w'.steps := by
  induction fuel generalizing cur with
  | zero => simp [World.runRules.iterate] at hrun
  | succ fuel' ih =>
      rw [World.runRules.iterate.eq_2] at hrun
      have hsplit : ((rrT ++ rrB).foldlM (init := #[]) fun pending (sr, t) =>
          World.runSingleRule cur sr t st limits ffi pending).run.run cur.steps =
          (match (rrT.toList.foldlM (init := #[]) fun pending (sr, t) =>
              World.runSingleRule cur sr t st limits ffi pending).run.run cur.steps with
            | (.ok mid, sa) =>
                (rrB.toList.foldlM (init := mid) fun pending (sr, t) =>
                  World.runSingleRule cur sr t st limits ffi pending).run.run sa
            | (.error e, sa) => (.error e, sa)) := by
        rw [← Array.foldlM_toList, Array.toList_append, List.foldlM_append, worldM_bind_run]
        cases (rrT.toList.foldlM (init := #[]) fun pending (sr, t) =>
            World.runSingleRule cur sr t st limits ffi pending).run.run cur.steps with
        | mk r sa => cases r <;> rfl
      rw [hsplit] at hrun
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
              have hmonoT : StepRel limits.maxSteps cur.steps sA := by
                clear hrun hfixed ih hsplit
                suffices hm : ∀ (l : List (ScopedRule × TrustedOrigins)) (acc : Array TaggedFact)
                    (t : UInt64) (res : Array TaggedFact) (t' : UInt64),
                    StepCapOk limits.maxSteps t →
                    (l.foldlM (init := acc) fun a (sr, tr) => World.runSingleRule cur sr tr st limits ffi a).run.run t = (.ok res, t') →
                    StepRel limits.maxSteps t t' from
                  hm rrT.toList #[] cur.steps #[] sA hcap hT
                intro l
                induction l with
                | nil =>
                    intro acc t res t' ht hl
                    simp only [List.foldlM_nil] at hl
                    change (Except.ok acc, t) = (Except.ok res, t') at hl
                    simp only [Prod.mk.injEq] at hl; rcases hl with ⟨_, rfl⟩; exact ht
                | cons p rest ihl =>
                    intro acc t res t' ht hl
                    simp only [List.foldlM_cons] at hl
                    rw [worldM_bind_run] at hl
                    cases h1 : (World.runSingleRule cur p.1 p.2 st limits ffi acc).run.run t with
                    | mk r1 ta =>
                        rw [h1] at hl; cases r1 with
                        | error _ => cases hl
                        | ok m =>
                            have hm1 := runSingleRule_monotone cur p.1 p.2 st limits ffi acc t ht m ta h1
                            exact StepRel.trans hm1 (ihl m ta res t' (StepRel.capRight hm1) hl)
              cases hB : (rrB.toList.foldlM (init := #[]) fun pending (sr, t) =>
                  World.runSingleRule cur sr t st limits ffi pending).run.run sA with
              | mk rB sB =>
                  rw [hB] at hrun
                  cases rB with
                  | error _ => cases hrun
                  | ok newFacts =>
                      rcases foldlM_runSingleRule_attenuation_props cur rrB.toList st limits ffi hrrB #[] sA
                        (StepRel.capRight hmonoT) newFacts sB hB with ⟨hslB, _, hmonoB⟩
                      have hstepAll := StepRel.trans hmonoT hmonoB
                      have hslNext : trustedSlice authorityTrustedOrigins (cur.facts ++ newFacts) =
                          trustedSlice authorityTrustedOrigins cur.facts := by
                        unfold trustedSlice
                        rw [Array.toList_append, List.filter_append]
                        have hnf : newFacts.toList.filter (fun tf => authorityTrustedOrigins.trusts tf.origins) = [] := by
                          simpa [trustedSlice] using hslB
                        rw [hnf, List.append_nil]
                      dsimp only at hrun
                      split at hrun
                      · simp only [Except.ok.injEq] at hrun
                        subst hrun
                        exact ⟨hslNext, hstepAll⟩
                      · let next : World := { facts := cur.facts ++ newFacts, iterations := cur.iterations + 1, steps := sB }
                        have hfixedNext : ∀ s1 s2, StepRel limits.maxSteps s1 s2 →
                            ∀ mid' s2', (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
                              World.runSingleRule next sr t st limits ffi acc).run.run s2 = (.ok mid', s2') → mid' = #[] := by
                          intro s1 s2 hrel12 mid' s2' hnextT
                          rcases foldlM_runSingleRule_authority_shift cur next rrT.toList st limits ffi hrrT
                            hslNext.symm (by simp [next]) #[] s1 s2 hrel12 mid' s2' hnextT with ⟨s1', hcurT, _⟩
                          exact hfixed s1 s1 (StepRel.capLeft hrel12) mid' s1' hcurT
                        rcases ih next hfixedNext (StepRel.capRight hstepAll) hrun with ⟨hslFin, hstepFin⟩
                        exact ⟨by rw [hslFin, hslNext], StepRel.trans hstepAll hstepFin⟩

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
    have hrrT : ∀ p ∈ rrT.toList, (p.1.origin = .authorizer ∨ p.1.origin = .block 0) ∧ p.2 = authorityTrustedOrigins := by
      intro p hp
      rw [Array.toList_map, List.mem_map] at hp
      rcases hp with ⟨sr, hsr, rfl⟩
      exact hrulesT sr hsr
    have hrrB : ∀ p ∈ rrB.toList, ∃ k ≥ 1, p.1.origin = .block k := by
      intro p hp
      rw [Array.toList_map, List.mem_map] at hp
      rcases hp with ⟨sr, hsr, rfl⟩
      exact hrulesB sr hsr
    by_cases hemptyT : rulesT.isEmpty
    · simp only [hemptyT, ↓reduceIte, pure, Except.pure]
      have hrrTEmpty : rrT = #[] := by
        have hrulesEmpty : rulesT = #[] := by
          cases rulesT with | mk l => cases l with | nil => rfl | cons _ _ => simp at hemptyT
        simp [rrT, hrulesEmpty]
      by_cases hemptyTB : (rulesT ++ rulesB).isEmpty
      · simp only [hemptyTB, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hrunTB
        subst hrunTB
        exact ⟨wT, rfl, hslice, hrel⟩
      · simp only [hemptyTB, Bool.false_eq_true, ↓reduceIte] at hrunTB
        have hmapApp : (rulesT ++ rulesB).map mapFn = rrT ++ rrB := Array.map_append
        rw [hmapApp] at hrunTB
        have hfixedEmpty : ∀ s1 s2, StepRel limits.maxSteps s1 s2 →
            ∀ mid s2', (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
              World.runSingleRule wTB sr t st limits ffi acc).run.run s2 = (.ok mid, s2') → mid = #[] := by
          intro s1 s2 _ mid s2' hm
          simp [hrrTEmpty] at hm
          change (Except.ok #[], s2) = (Except.ok mid, s2') at hm
          simp only [Prod.mk.injEq, Except.ok.injEq] at hm
          exact hm.1.symm
        rcases iterate_tail_preserves_authority_slice st limits ffi rrT rrB hrrT hrrB
            (if wTB.iterations ≥ limits.maxIterations then 0 else (limits.maxIterations - wTB.iterations).toNat)
            wTB wTB' hfixedEmpty (StepRel.capRight hrel) hrunTB with ⟨hsl', hst'⟩
        exact ⟨wT, rfl, by rw [hslice, ← hsl'], StepRel.trans hrel hst'⟩
    · have hemptyTB : (rulesT ++ rulesB).isEmpty = false := by
        cases rulesT with | mk l => cases l with | nil => simp at hemptyT | cons _ _ => simp
      simp only [hemptyT, Bool.false_eq_true, ↓reduceIte]
      simp only [hemptyTB, Bool.false_eq_true, ↓reduceIte] at hrunTB
      have hmapApp : (rulesT ++ rulesB).map mapFn = rrT ++ rrB := Array.map_append
      rw [hmapApp] at hrunTB
      rw [hiter]
      let fuel0 := if wTB.iterations ≥ limits.maxIterations then 0 else (limits.maxIterations - wTB.iterations).toNat
      suffices hiterMain : ∀ (fuel : Nat) (cT cTB : World),
          trustedSlice authorityTrustedOrigins cT.facts = trustedSlice authorityTrustedOrigins cTB.facts →
          cT.facts.size ≤ cTB.facts.size →
          StepRel limits.maxSteps cT.steps cTB.steps →
          World.runRules.iterate st limits ffi (rrT ++ rrB) fuel cTB = .ok wTB' →
          ∃ wT', World.runRules.iterate st limits ffi rrT fuel cT = .ok wT' ∧
            trustedSlice authorityTrustedOrigins wT'.facts = trustedSlice authorityTrustedOrigins wTB'.facts ∧
            StepRel limits.maxSteps wT'.steps wTB'.steps from
        hiterMain fuel0 wT wTB hslice hsize hrel hrunTB
      intro fuel
      induction fuel with
      | zero =>
          intro cT cTB _ _ _ htb
          simp [World.runRules.iterate] at htb
      | succ fuel' ih =>
          intro cT cTB hsl hsz hrl htb
          rw [World.runRules.iterate.eq_2] at htb ⊢
          have hsplit : ((rrT ++ rrB).foldlM (init := #[]) fun pending (sr, t) =>
              World.runSingleRule cTB sr t st limits ffi pending).run.run cTB.steps =
              (match (rrT.toList.foldlM (init := #[]) fun pending (sr, t) =>
                  World.runSingleRule cTB sr t st limits ffi pending).run.run cTB.steps with
                | (.ok mid, sa) =>
                    (rrB.toList.foldlM (init := mid) fun pending (sr, t) =>
                      World.runSingleRule cTB sr t st limits ffi pending).run.run sa
                | (.error e, sa) => (.error e, sa)) := by
            rw [← Array.foldlM_toList, Array.toList_append, List.foldlM_append, worldM_bind_run]
            cases (rrT.toList.foldlM (init := #[]) fun pending (sr, t) =>
                World.runSingleRule cTB sr t st limits ffi pending).run.run cTB.steps with
            | mk r sa => cases r <;> rfl
          rw [hsplit] at htb
          cases hTB_T : (rrT.toList.foldlM (init := #[]) fun pending (sr, t) =>
              World.runSingleRule cTB sr t st limits ffi pending).run.run cTB.steps with
          | mk rT sTB_A =>
              rw [hTB_T] at htb
              cases rT with
              | error _ => cases htb
              | ok newFactsT =>
                  dsimp only at htb
                  rcases foldlM_runSingleRule_authority_shift cT cTB rrT.toList st limits ffi hrrT hsl hsz
                      #[] cT.steps cTB.steps hrl newFactsT sTB_A hTB_T with ⟨sT_A, hT_T, hrelA⟩
                  have hT_T_arr : (rrT.foldlM (init := #[]) fun pending (sr, t) =>
                      World.runSingleRule cT sr t st limits ffi pending).run.run cT.steps =
                      (.ok newFactsT, sT_A) := by
                    simpa [Array.foldlM_toList] using hT_T
                  rw [hT_T_arr]
                  cases hTB_B : (rrB.toList.foldlM (init := newFactsT) fun pending (sr, t) =>
                      World.runSingleRule cTB sr t st limits ffi pending).run.run sTB_A with
                  | mk rB sTB_B =>
                      rw [hTB_B] at htb
                      cases rB with
                      | error _ => cases htb
                      | ok newFactsTB =>
                          rcases foldlM_runSingleRule_attenuation_props cTB rrB.toList st limits ffi hrrB
                              newFactsT sTB_A (StepRel.capRight hrelA) newFactsTB sTB_B hTB_B with
                            ⟨hslB, hszB, hmonoB⟩
                          have hrelB := StepRel.trans hrelA hmonoB
                          have hslNext : trustedSlice authorityTrustedOrigins (cT.facts ++ newFactsT) =
                              trustedSlice authorityTrustedOrigins (cTB.facts ++ newFactsTB) := by
                            unfold trustedSlice at hsl hslB ⊢
                            rw [Array.toList_append, Array.toList_append, List.filter_append, List.filter_append, hsl, hslB]
                          have hszNext : (cT.facts ++ newFactsT).size ≤ (cTB.facts ++ newFactsTB).size := by
                            simp only [Array.size_append]; omega
                          dsimp only at htb ⊢
                          by_cases hEmptyT : newFactsT.isEmpty
                          · simp only [hEmptyT, ↓reduceIte]
                            have hnfTEmpty : newFactsT = #[] := by
                              cases newFactsT with | mk l => cases l with | nil => rfl | cons _ _ => simp at hEmptyT
                            split at htb
                            · simp only [Except.ok.injEq] at htb
                              subst htb
                              exact ⟨{ facts := cT.facts ++ newFactsT, iterations := cT.iterations + 1, steps := sT_A },
                                rfl, hslNext, hrelB⟩
                            · let nextT : World := { facts := cT.facts ++ newFactsT, iterations := cT.iterations + 1, steps := sT_A }
                              let nextTB : World := { facts := cTB.facts ++ newFactsTB, iterations := cTB.iterations + 1, steps := sTB_B }
                              have hfixedNext : ∀ s1 s2, StepRel limits.maxSteps s1 s2 →
                                  ∀ mid' s2', (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
                                    World.runSingleRule nextTB sr t st limits ffi acc).run.run s2 = (.ok mid', s2') → mid' = #[] := by
                                intro s1 s2 hrel12 mid' s2' hnextT
                                have hslCT_nextTB : trustedSlice authorityTrustedOrigins cT.facts =
                                    trustedSlice authorityTrustedOrigins nextTB.facts := by
                                  simpa [nextTB, hnfTEmpty] using hslNext
                                have hszCT_nextTB : cT.facts.size ≤ nextTB.facts.size := by
                                  simpa [nextTB, hnfTEmpty] using hszNext
                                rcases foldlM_runSingleRule_authority_shift cT nextTB rrT.toList st limits ffi hrrT
                                  hslCT_nextTB hszCT_nextTB #[] s1 s2 hrel12 mid' s2' hnextT with ⟨s1', hcT1, _⟩
                                cases hms : limits.maxSteps with
                                | none =>
                                    have hcT1' : (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
                                      World.runSingleRule cT sr t st { limits with maxSteps := none } ffi acc).run.run s1 = (.ok mid', s1') := by
                                      cases limits; simp_all
                                    have hT_T' : (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
                                      World.runSingleRule cT sr t st { limits with maxSteps := none } ffi acc).run.run cT.steps = (.ok newFactsT, sT_A) := by
                                      cases limits; simp_all
                                    rcases foldlM_runSingleRule_authority_shift cT cT rrT.toList st { limits with maxSteps := none } ffi hrrT
                                      rfl (Nat.le_refl _) #[] cT.steps s1 trivial mid' s1' hcT1' with ⟨s1'', hcT2, _⟩
                                    rw [hT_T'] at hcT2
                                    simp only [Prod.mk.injEq, Except.ok.injEq] at hcT2
                                    rw [← hcT2.1, hnfTEmpty]
                                | some lim =>
                                    rw [hms] at hrl hrel12
                                    have hcT1' : (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
                                      World.runSingleRule cT sr t st { limits with maxSteps := some lim } ffi acc).run.run s1 = (.ok mid', s1') := by
                                      cases limits; simp_all
                                    have hT_T' : (rrT.toList.foldlM (init := #[]) fun acc (sr, t) =>
                                      World.runSingleRule cT sr t st { limits with maxSteps := some lim } ffi acc).run.run cT.steps = (.ok newFactsT, sT_A) := by
                                      cases limits; simp_all
                                    by_cases hle : cT.steps.toNat ≤ s1.toNat
                                    · have hrel_cs : StepRel (some lim) cT.steps s1 :=
                                        ⟨hrel12.1, hle, Nat.le_trans hrel12.2.1 hrel12.2.2⟩
                                      rcases foldlM_runSingleRule_authority_shift cT cT rrT.toList st { limits with maxSteps := some lim } ffi hrrT
                                        rfl (Nat.le_refl _) #[] cT.steps s1 hrel_cs mid' s1' hcT1' with ⟨s1'', hcT2, _⟩
                                      rw [hT_T'] at hcT2
                                      simp only [Prod.mk.injEq, Except.ok.injEq] at hcT2
                                      rw [← hcT2.1, hnfTEmpty]
                                    · have hrel_sc : StepRel (some lim) s1 cT.steps :=
                                        ⟨hrl.1, by omega, Nat.le_trans hrl.2.1 hrl.2.2⟩
                                      rcases foldlM_runSingleRule_authority_shift cT cT rrT.toList st { limits with maxSteps := some lim } ffi hrrT
                                        rfl (Nat.le_refl _) #[] s1 cT.steps hrel_sc newFactsT sT_A hT_T' with ⟨s1'', hcT2, _⟩
                                      rw [hcT1'] at hcT2
                                      simp only [Prod.mk.injEq, Except.ok.injEq] at hcT2
                                      rw [hcT2.1, hnfTEmpty]
                              rcases iterate_tail_preserves_authority_slice st limits ffi rrT rrB hrrT hrrB
                                  fuel' nextTB wTB' hfixedNext (StepRel.capRight hrelB) htb with
                                ⟨hslFin, hstFin⟩
                              exact ⟨nextT, rfl, by rw [hslNext, ← hslFin], StepRel.trans hrelB hstFin⟩
                          · simp only [hEmptyT, Bool.false_eq_true, ↓reduceIte]
                            have hNonEmptyTB : newFactsTB.isEmpty = false := by
                              cases hne : newFactsTB.isEmpty with
                              | false => rfl
                              | true =>
                                  have hszTB0 : newFactsTB.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hne
                                  have hszT0 : newFactsT.size = 0 := by omega
                                  exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hszT0) hEmptyT
                            simp only [hNonEmptyTB, Bool.false_eq_true, ↓reduceIte] at htb
                            exact ih
                              { facts := cT.facts ++ newFactsT, iterations := cT.iterations + 1, steps := sT_A }
                              { facts := cTB.facts ++ newFactsTB, iterations := cTB.iterations + 1, steps := sTB_B }
                              hslNext hszNext hrelB htb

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
  unfold World.evalChecks at hTB ⊢
  rw [← Array.foldlM_toList, Array.toList_append, List.foldlM_append] at hTB
  rw [← Array.foldlM_toList]
  have hfoldB : ∀ (cs : List ScopedCheck) (cur : World) (failed0 : Array (Origin × Nat))
      (fin : World) (failedFin : Array (Origin × Nat)),
      StepCapOk limits.maxSteps cur.steps →
      cs.foldlM (init := (cur, failed0)) (fun (cw, fl) sc => do
        let (nw, passed) ← cw.evalCheck sc st extKeys limits ffi
        .ok (nw, if passed then fl else fl.push (sc.origin, sc.checkIndex))) = .ok (fin, failedFin) →
      failed0.size ≤ failedFin.size ∧ fin.facts = cur.facts ∧ StepRel limits.maxSteps cur.steps fin.steps := by
    intro cs
    induction cs with
    | nil =>
        intro cur fl0 fin flf hc h
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨Nat.le_refl _, rfl, hc⟩
    | cons sc rest ih =>
        intro cur fl0 fin flf hc h
        simp only [List.foldlM_cons, bind, Except.bind] at h
        cases h1 : cur.evalCheck sc st extKeys limits ffi with
        | error _ => rw [h1] at h; cases h
        | ok p =>
            rcases p with ⟨nw, passed⟩
            rw [h1] at h
            rcases evalCheck_monotone cur sc st extKeys limits ffi hc nw passed h1 with ⟨hfnw, hmnw⟩
            rcases ih nw (if passed then fl0 else fl0.push (sc.origin, sc.checkIndex)) fin flf
              (StepRel.capRight hmnw) h with ⟨hsz, hff, hmf⟩
            have hsz0 : fl0.size ≤ (if passed then fl0 else fl0.push (sc.origin, sc.checkIndex)).size := by
              cases passed <;> simp
            exact ⟨Nat.le_trans hsz0 hsz, by rw [hff, hfnw], StepRel.trans hmnw hmf⟩
  cases hT2 : checksT.toList.foldlM (init := (wTB, #[])) (fun (cw, fl) sc => do
      let (nw, passed) ← cw.evalCheck sc st extKeys limits ffi
      .ok (nw, if passed then fl else fl.push (sc.origin, sc.checkIndex))) with
  | error _ => rw [hT2] at hTB; simp [bind, Except.bind] at hTB
  | ok mid =>
      rcases mid with ⟨wTB_mid, flMid⟩
      rw [hT2] at hTB
      simp only [bind, Except.bind] at hTB
      have hfoldT : ∀ (cs : List ScopedCheck) (c1 c2 : World) (fl : Array (Origin × Nat))
          (c2' : World) (fl' : Array (Origin × Nat)),
          (∀ sc ∈ cs, ∀ q ∈ sc.check.queries.toList,
            let t := resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys
            trustedSlice t c1.facts = trustedSlice t c2.facts) →
          StepRel limits.maxSteps c1.steps c2.steps →
          cs.foldlM (init := (c2, fl)) (fun (cw, f) sc => do
            let (nw, passed) ← cw.evalCheck sc st extKeys limits ffi
            .ok (nw, if passed then f else f.push (sc.origin, sc.checkIndex))) = .ok (c2', fl') →
          ∃ c1', cs.foldlM (init := (c1, fl)) (fun (cw, f) sc => do
            let (nw, passed) ← cw.evalCheck sc st extKeys limits ffi
            .ok (nw, if passed then f else f.push (sc.origin, sc.checkIndex))) = .ok (c1', fl') ∧
            c1'.facts = c1.facts ∧ c2'.facts = c2.facts ∧
            StepRel limits.maxSteps c1'.steps c2'.steps := by
        intro cs
        induction cs with
        | nil =>
            intro c1 c2 fl c2' fl' _ hr h
            simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl⟩
            exact ⟨c1, ⟨rfl, rfl⟩, rfl, rfl, hr⟩
        | cons sc rest ih =>
            intro c1 c2 fl c2' fl' hsl hr h
            simp only [List.foldlM_cons, bind, Except.bind] at h ⊢
            cases h2 : c2.evalCheck sc st extKeys limits ffi with
            | error _ => rw [h2] at h; cases h
            | ok p2 =>
                rcases p2 with ⟨nw2, passed⟩
                rw [h2] at h
                rcases evalCheck_scope_isolation c1 c2 sc st extKeys limits ffi (hsl sc (.head _)) hr nw2 passed h2 with
                  ⟨nw1, h1, hfnw1, hrnw⟩
                have hfnw2 : nw2.facts = c2.facts := (evalCheck_monotone c2 sc st extKeys limits ffi (StepRel.capRight hr) nw2 passed h2).1
                rw [h1]
                have hsl' : ∀ sc' ∈ rest, ∀ q ∈ sc'.check.queries.toList,
                    let t := resolveTrustedOrigins sc'.origin q.scopes sc'.blockScopes st.publicKeys extKeys
                    trustedSlice t nw1.facts = trustedSlice t nw2.facts := by
                  intro sc' hsc' q hq
                  rw [hfnw1, hfnw2]
                  exact hsl sc' (.tail _ hsc') q hq
                rcases ih nw1 nw2 (if passed then fl else fl.push (sc.origin, sc.checkIndex)) c2' fl' hsl' hrnw h with
                  ⟨c1', hrest1, hfc1', hfc2', hrc'⟩
                exact ⟨c1', hrest1, by rw [hfc1', hfnw1], by rw [hfc2', hfnw2], hrc'⟩
      rcases hfoldT checksT.toList wT wTB #[] wTB_mid flMid hslice hrel hT2 with
        ⟨wTc, hT1, hfwTc, hfwTBmid, hrelMid⟩
      rcases hfoldB checksB.toList wTB_mid flMid wTBc #[] (StepRel.capRight hrelMid) hTB with
        ⟨hflSize, hfwTBc, hmonoB⟩
      have hflEmpty : flMid = #[] := by
        cases flMid with
        | mk l => cases l with
          | nil => rfl
          | cons _ _ => simp at hflSize
      subst hflEmpty
      exact ⟨wTc, hT1, hfwTc, by rw [hfwTBc, hfwTBmid], StepRel.trans hrelMid hmonoB⟩

/-- Full Datalog authorization pipeline on a world: fixed-point closure, all checks pass,
    and sequential policies allow with `policyIndex`. -/
def Authorizes (w : World) (rules : Array ScopedRule) (checks : Array ScopedCheck)
    (policies : Array Policy) (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable) (policyIndex : Nat) : Prop :=
  ∃ w1 w2 w3,
    w.runRules rules st extKeys limits ffi = .ok w1 ∧
    w1.evalChecks checks st extKeys limits ffi = .ok (w2, #[]) ∧
    w2.evalPolicies policies st #[] extKeys limits ffi = .ok (w3, .allow policyIndex)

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
  rcases hallowTB with ⟨wTB1, wTB2, wTB3, hrunTB, hchkTB, hpolTB⟩
  rcases trustedSlice_addFacts_attenuation wT k hk factsB with ⟨hslice0, hsize0, hsteps0, hiter0⟩
  have hrel0 : StepRel limits.maxSteps wT.steps (wT.addFacts (.block k) factsB).steps := by
    rw [hsteps0]; exact hcap
  rcases runRules_authority_scope_isolation wT (wT.addFacts (.block k) factsB) rulesT rulesB
      st extKeys limits ffi hrulesT (fun sr hsr => ⟨k, hk, hrulesB sr hsr⟩)
      hslice0.symm hsize0 hiter0.symm hrel0 wTB1 hrunTB with ⟨wT1, hrunT, hslice1, hrel1⟩
  have hchkSlice : ∀ sc ∈ checksT.toList, ∀ q ∈ sc.check.queries.toList,
      let t := resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st.publicKeys extKeys
      trustedSlice t wT1.facts = trustedSlice t wTB1.facts := by
    intro sc hsc q hq
    have hauth := hchecksT sc hsc q hq
    unfold IsAuthorityScoped at hauth
    simpa [hauth] using hslice1
  rcases evalChecks_attenuation_monotonicity wT1 wTB1 checksT checksB st extKeys limits ffi
      hchkSlice hrel1 wTB2 hchkTB with ⟨wT2, hchkT, hfwT2, hfwTB2, hrel2⟩
  have hpolSlice : ∀ pol ∈ policies.toList, ∀ q ∈ pol.queries.toList,
      let t := resolveTrustedOrigins .authorizer q.scopes #[] st.publicKeys extKeys
      trustedSlice t wT2.facts = trustedSlice t wTB2.facts := by
    intro pol hpol q hq
    have hauth := hpolicies pol hpol q hq
    unfold IsAuthorityScoped at hauth
    simpa [hauth, hfwT2, hfwTB2] using hslice1
  rcases evalPolicies_scope_isolation wT2 wTB2 policies st #[] extKeys limits ffi
      hpolSlice hrel2 wTB3 (.allow policyIndex) hpolTB with ⟨wT3, hpolT, _⟩
  exact ⟨wT1, wT2, wT3, hrunT, hchkT, hpolT⟩

end BiscuitProofs.Datalog
