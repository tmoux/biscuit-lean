import Biscuit.Datalog.World

/-! Shared Datalog proof infrastructure:
- Origin-set algebra, `authorityTrustedOrigins`, `trustedSlice`, `IsAuthorityScoped`
- `StepRel` / `StepCapOk` step-counter relations
- Polymorphic `ExceptT ε (StateM UInt64)` monad & `List.foldlM` relational lemmas
-/

namespace BiscuitProofs.Datalog

open Biscuit.Datalog
open Biscuit.Datalog.Expr
open Biscuit.Format
open Biscuit.Crypto

/-! ### 1. Origin-Set Algebra & Trusted Origins -/

/-- The canonical authority trust set `{.authorizer, .block 0}`. -/
def authorityTrustedOrigins : TrustedOrigins :=
  { origins := #[.authorizer, .block 0] }

/-- Filtered view of `facts` visible under `trusted`. -/
def trustedSlice (trusted : TrustedOrigins) (facts : Array TaggedFact) : List TaggedFact :=
  facts.toList.filter fun tf => trusted.trusts tf.origins

/-- An authority-scoped rule/query is one whose resolved trusted origins equal `{.authorizer, .block 0}`. -/
def IsAuthorityScoped (origin : Origin) (ruleScopes blockScopes : Array Scope)
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey)) : Prop :=
  resolveTrustedOrigins origin ruleScopes blockScopes pkTable extKeys = authorityTrustedOrigins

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
      | eq => have hxy := hcmp x y hc; subst hxy; simp
      | gt => simp only [List.mem_cons, ih]; grind

theorem mem_sortDedupBy_iff {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ x y, cmp x y = .eq → x = y) (z : α) (xs : Array α) :
    z ∈ (sortDedupBy cmp xs false).toList ↔ z ∈ xs.toList := by
  unfold sortDedupBy
  have hfold : ∀ (l acc : List α),
      z ∈ l.foldl (fun a x => insertSortedBy cmp false x a) acc ↔ z ∈ l ∨ z ∈ acc := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x rest ih =>
        intro acc; simp only [List.foldl_cons, ih, mem_insertSortedBy_iff cmp hcmp, List.mem_cons]; grind
  rw [← Array.foldl_toList]
  change z ∈ xs.toList.foldl (fun a x => insertSortedBy cmp false x a) [] ↔ z ∈ xs.toList
  rw [hfold]; simp

theorem mem_insertOrigin_iff (o z : Origin) (os : Array Origin) :
    z ∈ (insertOrigin o os).toList ↔ z = o ∨ z ∈ os.toList :=
  mem_insertSortedBy_iff compareOrigin (fun x y h => (compareOrigin_eq_iff x y).mp h) o z os.toList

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
    intro l; induction l with
    | nil => intro acc; simp
    | cons o rest ih =>
        intro acc; simp only [List.foldl_cons, ih, mem_insertOrigin_iff, List.mem_cons]; grind
  rw [← Array.foldl_toList, hfold, mem_canonicalizeOrigins_iff]; grind

instance : LawfulBEq Origin where
  eq_of_beq {a b} h := by cases a <;> cases b <;> simp [BEq.beq, instBEqOrigin.beq] at h ⊢; exact h
  rfl {a} := by cases a <;> simp [BEq.beq, instBEqOrigin.beq]

theorem array_contains_iff_mem {α : Type} [BEq α] [LawfulBEq α] (xs : Array α) (x : α) :
    xs.contains x = true ↔ x ∈ xs.toList := by
  rw [Array.contains_iff_mem, Array.mem_toList_iff]

theorem originsSubset_iff (sub sup : Array Origin) :
    originsSubset sub sup = true ↔ ∀ o ∈ sub.toList, o ∈ sup.toList := by
  unfold originsSubset; rw [Array.all_eq_true]
  constructor
  · intro h o ho
    obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ho)
    rw [← heq]; exact (array_contains_iff_mem sup _).mp (h i hi)
  · intro h i hi
    exact (array_contains_iff_mem sup _).mpr (h sub[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi)))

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
  simp [authorityTrustedOrigins]; omega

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

/-- `computeCandidates` depends on `facts` ONLY through `trustedSlice trusted facts`. -/
theorem computeCandidates_eq_of_trustedSlice_eq (facts1 facts2 : Array TaggedFact)
    (body : Array Predicate) (trusted : TrustedOrigins)
    (hslice : trustedSlice trusted facts1 = trustedSlice trusted facts2) :
    computeCandidates facts1 body trusted = computeCandidates facts2 body trusted := by
  unfold computeCandidates
  apply List.map_congr_left
  intro pred _
  dsimp only; congr 1
  have hfilt (l : List TaggedFact) :
      l.filter (fun tf => tf.fact.predicate.name == pred.name &&
        tf.fact.predicate.terms.size == pred.terms.size && trusted.trusts tf.origins) =
      (l.filter fun tf => trusted.trusts tf.origins).filter (fun tf =>
        tf.fact.predicate.name == pred.name && tf.fact.predicate.terms.size == pred.terms.size) := by
    rw [List.filter_filter]
  rw [hfilt facts1.toList, hfilt facts2.toList]
  exact congrArg (List.filter _) hslice

/-! ### 2. Step-Counter Relations (`StepRel` / `StepCapOk`) -/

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

theorem StepCapOk.total {maxSteps : Option UInt64} {a b : UInt64}
    (ha : StepCapOk maxSteps a) (hb : StepCapOk maxSteps b) :
    StepRel maxSteps a b ∨ StepRel maxSteps b a := by
  cases maxSteps with
  | none => exact .inl trivial
  | some _ =>
      rcases Nat.le_total a.toNat b.toNat with h | h
      · exact .inl ⟨hb.1, h, hb.2.2⟩
      · exact .inr ⟨ha.1, h, ha.2.2⟩

theorem uint64_add_one_toNat (s : UInt64) (h : s.toNat + 1 < UInt64.size) :
    (s + 1).toNat = s.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h]

/-! ### 3. Polymorphic `ExceptT ε (StateM UInt64)` Monad & `foldlM` Lemmas -/

theorem esM_bind_run {ε α β : Type} (m : ExceptT ε (StateM UInt64) α)
    (f : α → ExceptT ε (StateM UInt64) β) (s : UInt64) :
    (m >>= f).run.run s =
      match m.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind, StateT.run]
  cases m s with | mk r s' => cases r <;> rfl

theorem esM_map_run {ε α β : Type} (f : α → β) (m : ExceptT ε (StateM UInt64) α) (s : UInt64) :
    (f <$> m).run.run s =
      match m.run.run s with
      | (.ok a, s') => (.ok (f a), s')
      | (.error e, s') => (.error e, s') := by
  simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, bind, pure, StateT.bind, StateT.run]
  cases m s with | mk r s' => cases r <;> rfl

theorem esM_pure_run {ε α : Type} (a : α) (s : UInt64) :
    (pure a : ExceptT ε (StateM UInt64) α).run.run s = (.ok a, s) := rfl

theorem esM_throw_run {ε α : Type} (e : ε) (s : UInt64) :
    (throw e : ExceptT ε (StateM UInt64) α).run.run s = (.error e, s) := rfl

theorem esM_pure_bind {ε α β : Type} (a : α) (f : α → ExceptT ε (StateM UInt64) β) (s : UInt64) :
    (pure a >>= f).run.run s = (f a).run.run s := by
  rw [esM_bind_run]; rfl

theorem esM_throw_bind {ε α β : Type} (e : ε) (f : α → ExceptT ε (StateM UInt64) β) (s : UInt64) :
    (throw e >>= f).run.run s = (.error e, s) := by
  rw [esM_bind_run]; rfl

theorem esM_tryCatch_run {ε α : Type} (m : ExceptT ε (StateM UInt64) α)
    (h : ε → ExceptT ε (StateM UInt64) α) (s : UInt64) :
    (tryCatch m h).run.run s =
      match m.run.run s with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => (h e).run.run s' := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.run,
    ExceptT.mk, bind, pure, StateT.bind, StateT.run]
  cases m s with | mk r s' => cases r <;> rfl

theorem esM_bind_elim {ε α β : Type} (m : ExceptT ε (StateM UInt64) α)
    (post : α → ExceptT ε (StateM UInt64) β) (s : UInt64) (b : β) (s' : UInt64)
    (h : (m >>= post).run.run s = (.ok b, s')) :
    ∃ a sa, m.run.run s = (.ok a, sa) ∧ (post a).run.run sa = (.ok b, s') := by
  rw [esM_bind_run] at h
  cases hm : m.run.run s with
  | mk r sa =>
      rw [hm] at h
      cases r with
      | error _ => cases h
      | ok a => exact ⟨a, sa, rfl, h⟩

theorem esM_bind_intro {ε α β : Type} (m : ExceptT ε (StateM UInt64) α)
    (post : α → ExceptT ε (StateM UInt64) β) (s sa s' : UInt64) (a : α) (b : β)
    (hm : m.run.run s = (.ok a, sa)) (hp : (post a).run.run sa = (.ok b, s')) :
    (m >>= post).run.run s = (.ok b, s') := by
  rw [esM_bind_run, hm]; exact hp

/-- Generic unary step-invariant induction for `List.foldlM` over `ExceptT ε (StateM UInt64)`. -/
theorem list_foldlM_esM_unary {ε α β : Type}
    (f : α → β → ExceptT ε (StateM UInt64) α)
    (P : α → α → UInt64 → UInt64 → Prop) (Cap : UInt64 → Prop)
    (hrefl : ∀ a s, Cap s → P a a s s)
    (htrans : ∀ a b c s1 s2 s3, P a b s1 s2 → P b c s2 s3 → P a c s1 s3)
    (hcapRight : ∀ a b s1 s2, P a b s1 s2 → Cap s2)
    (xs : List β)
    (hstep : ∀ x ∈ xs, ∀ a s a' s', Cap s → (f a x).run.run s = (.ok a', s') → P a a' s s')
    (init out : α) (s s' : UInt64) (hcap : Cap s)
    (hrun : (xs.foldlM f init).run.run s = (.ok out, s')) :
    P init out s s' := by
  induction xs generalizing init s with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      change (Except.ok init, s) = (Except.ok out, s') at hrun
      rcases Prod.mk.inj hrun with ⟨h1, rfl⟩
      cases h1; exact hrefl _ s hcap
  | cons x rest ih =>
      simp only [List.foldlM_cons] at hrun
      obtain ⟨mid, sa, h1, hrest⟩ := esM_bind_elim _ _ s out s' hrun
      have hp1 := hstep x (.head _) init s mid sa hcap h1
      exact htrans _ _ _ _ _ _ hp1
        (ih (fun y hy => hstep y (.tail _ hy)) mid sa (hcapRight _ _ _ _ hp1) hrest)

/-- Generic two-sided step-shift induction for `List.foldlM` over `ExceptT ε (StateM UInt64)`. -/
theorem list_foldlM_esM_shift {ε α β : Type}
    (f1 f2 : α → β → ExceptT ε (StateM UInt64) α)
    (maxSteps : Option UInt64) (xs : List β)
    (hstep : ∀ x ∈ xs, ∀ a s1 s2 a' s2', StepRel maxSteps s1 s2 →
      (f2 a x).run.run s2 = (.ok a', s2') →
      ∃ s1', (f1 a x).run.run s1 = (.ok a', s1') ∧ StepRel maxSteps s1' s2')
    (init out : α) (s1 s2 s2' : UInt64) (hrel : StepRel maxSteps s1 s2)
    (hrun : (xs.foldlM f2 init).run.run s2 = (.ok out, s2')) :
    ∃ s1', (xs.foldlM f1 init).run.run s1 = (.ok out, s1') ∧ StepRel maxSteps s1' s2' := by
  induction xs generalizing init s1 s2 with
  | nil =>
      simp only [List.foldlM_nil] at hrun ⊢
      change (Except.ok init, s2) = (Except.ok out, s2') at hrun
      rcases Prod.mk.inj hrun with ⟨h1, rfl⟩
      cases h1; exact ⟨s1, rfl, hrel⟩
  | cons x rest ih =>
      simp only [List.foldlM_cons] at hrun ⊢
      obtain ⟨mid, s2a, h2, hrest⟩ := esM_bind_elim _ _ s2 out s2' hrun
      obtain ⟨s1a, h1, hrela⟩ := hstep x (.head _) init s1 s2 mid s2a hrel h2
      obtain ⟨s1', hfin, hrel'⟩ := ih (fun y hy => hstep y (.tail _ hy)) mid s1a s2a hrela hrest
      exact ⟨s1', esM_bind_intro _ _ s1 s1a s1' mid out h1 hfin, hrel'⟩

/-- Generic unary invariant induction for `List.foldlM` over `Except ε`. -/
theorem list_foldlM_except_unary {ε α β : Type}
    (f : α → β → Except ε α) (P : α → α → Prop) (Inv : α → Prop)
    (hrefl : ∀ a, Inv a → P a a)
    (htrans : ∀ a b c, P a b → P b c → P a c)
    (hinvRight : ∀ a b, P a b → Inv b)
    (xs : List β)
    (hstep : ∀ x ∈ xs, ∀ a a', Inv a → f a x = .ok a' → P a a')
    (init out : α) (hinv : Inv init) (hrun : xs.foldlM f init = .ok out) :
    P init out := by
  induction xs generalizing init with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hrun
      subst hrun; exact hrefl _ hinv
  | cons x rest ih =>
      simp only [List.foldlM_cons, bind, Except.bind] at hrun
      cases h1 : f init x with
      | error _ => rw [h1] at hrun; cases hrun
      | ok mid =>
          rw [h1] at hrun
          have hp1 := hstep x (.head _) init mid hinv h1
          exact htrans _ _ _ hp1 (ih (fun y hy => hstep y (.tail _ hy)) mid (hinvRight _ _ hp1) hrun)

/-- Generic two-sided relational induction for `List.foldlM` over `Except ε`. -/
theorem list_foldlM_except_shift {ε α β : Type}
    (f : α → β → Except ε α) (R : α → α → Prop)
    (xs : List β)
    (hstep : ∀ x ∈ xs, ∀ a1 a2 a2', R a1 a2 → f a2 x = .ok a2' →
      ∃ a1', f a1 x = .ok a1' ∧ R a1' a2')
    (a1 a2 a2' : α) (hr : R a1 a2) (h2 : xs.foldlM f a2 = .ok a2') :
    ∃ a1', xs.foldlM f a1 = .ok a1' ∧ R a1' a2' := by
  induction xs generalizing a1 a2 with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h2 ⊢
      subst h2; exact ⟨a1, rfl, hr⟩
  | cons x rest ih =>
      simp only [List.foldlM_cons, bind, Except.bind] at h2 ⊢
      cases hx2 : f a2 x with
      | error _ => rw [hx2] at h2; cases h2
      | ok mid2 =>
          rw [hx2] at h2
          obtain ⟨mid1, hx1, hrm⟩ := hstep x (.head _) a1 a2 mid2 hr hx2
          rw [hx1]
          exact ih (fun y hy => hstep y (.tail _ hy)) mid1 mid2 hrm h2

/-! ### 4. Unified `tickStep` / `tickWorldStep` Run & Step Lemmas -/

theorem tickStep_run (maxSteps : Option UInt64) (s : UInt64) :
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

theorem tickWorldStep_run (maxSteps : Option UInt64) (s : UInt64) :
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

/-- Shared arithmetic core for step-shift across both `tickStep` and `tickWorldStep`. -/
theorem tick_shift_arith {limit s1 s2 : UInt64}
    (hrel : StepRel (some limit) s1 s2) :
    (s1 + 1 > limit → s2 + 1 > limit) ∧
    (¬ (s2 + 1 > limit) → StepRel (some limit) (s1 + 1) (s2 + 1)) := by
  rcases hrel with ⟨hlim, hle12, hle2⟩
  have h1 := uint64_add_one_toNat s1 (by omega)
  have h2 := uint64_add_one_toNat s2 (by omega)
  constructor
  · intro hgt
    have := UInt64.lt_iff_toNat_lt.mp hgt
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  · intro hng
    have : ¬ (limit.toNat < (s2 + 1).toNat) := fun h => hng (UInt64.lt_iff_toNat_lt.mpr h)
    exact ⟨hlim, by omega, by omega⟩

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
      obtain ⟨himp, hstep⟩ := tick_shift_arith hrel
      by_cases h2 : s2 + 1 > limit
      · by_cases h1 : s1 + 1 > limit <;> simp [h1, h2]
      · have h1 : ¬ (s1 + 1 > limit) := fun h => h2 (himp h)
        simp only [h1, h2, ↓reduceIte]
        exact hstep h2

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
      have hadd := uint64_add_one_toNat s (by omega)
      split at h
      · cases h
      · rename_i hle
        rcases Prod.mk.inj h with ⟨_, rfl⟩
        have : ¬ (limit.toNat < (s + 1).toNat) := fun hlt => hle (UInt64.lt_iff_toNat_lt.mpr hlt)
        exact ⟨hlim, by omega, by omega⟩

end BiscuitProofs.Datalog
