import BiscuitProofs.Datalog.Monotonicity
import BiscuitProofs.Format.SymbolTableSoundness

/-!
  BiscuitProofs/Datalog/SymbolInvariance.lean

  Invariance of authority-scoped Datalog evaluation (`Expr`, `World.runRules`, `World.evalChecks`,
  `World.evalPolicies`, `AuthorizesScoped`) under append-only `SymbolTable` extensions and
  additional third-party external public keys, provided all referenced symbols already resolve
  in the base table and all scopes are authority-only.
-/

namespace BiscuitProofs.Datalog

open Biscuit.Datalog
open Biscuit.Datalog.Expr
open Biscuit.Format
open Biscuit.Crypto

/-! ### 1. Authority-Only Scopes & `resolveTrustedOrigins` Independence -/

/-- Every scope entry in `scopes` is `.authority` (empty means default authority scope). -/
def AllAuthorityScopes (scopes : Array Scope) : Prop :=
  ∀ s ∈ scopes.toList, s = .authority

private theorem foldl_all_authority (f : Array Origin → Scope → Array Origin)
    (hf : ∀ a, f a .authority = insertOrigin (.block 0) a) (l : List Scope)
    (acc : Array Origin) (hacc : acc = #[.authorizer, .block 0])
    (hall : ∀ s ∈ l, s = .authority) :
    l.foldl (init := acc) f = #[.authorizer, .block 0] := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons s rest ih =>
      have hs : s = .authority := hall s (List.mem_cons_self ..)
      subst hs; subst hacc
      simp only [List.foldl_cons, hf]
      exact ih (insertOrigin (.block 0) #[.authorizer, .block 0]) (by decide)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Any `.authorizer` or `.block 0` item whose rule and block scopes contain only `.authority`
    resolves to `authorityTrustedOrigins` independently of `pkTable` and `extKeys`. -/
theorem resolveTrustedOrigins_of_allAuthorityScopes
    (origin : Origin) (ruleScopes blockScopes : Array Scope)
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey))
    (horig : origin = .authorizer ∨ origin = .block 0)
    (hrule : AllAuthorityScopes ruleScopes) (hblock : AllAuthorityScopes blockScopes) :
    IsAuthorityScoped origin ruleScopes blockScopes pkTable extKeys := by
  unfold IsAuthorityScoped resolveTrustedOrigins
  dsimp only
  generalize heffDef : (if !ruleScopes.isEmpty then ruleScopes
    else if !blockScopes.isEmpty then blockScopes
    else #[.authority]) = eff
  have heff_all : ∀ s ∈ eff.toList, s = .authority := by
    rw [← heffDef]
    split
    · exact hrule
    · split
      · exact hblock
      · intro s hs; simp at hs; exact hs
  have heff_ne : eff.toList ≠ [] := by
    rw [← heffDef]
    split
    · rename_i hr
      cases ruleScopes with | mk l => cases l with | nil => simp at hr | cons _ _ => simp
    · split
      · rename_i hb
        cases blockScopes with | mk l => cases l with | nil => simp at hb | cons _ _ => simp
      · simp
  rw [← Array.foldl_toList]
  rcases horig with rfl | rfl
  · cases heq : eff.toList with
    | nil => exact absurd heq heff_ne
    | cons s rest =>
        have hsr : s = .authority := heff_all s (heq ▸ List.mem_cons_self ..)
        subst hsr
        simp only [List.foldl_cons]
        rw [foldl_all_authority _ (fun _ => rfl) rest (insertOrigin (.block 0) #[.authorizer]) (by decide)
          (fun y hy => heff_all y (heq ▸ List.mem_cons_of_mem _ hy))]
        rfl
  · rw [foldl_all_authority _ (fun _ => rfl) eff.toList (insertOrigin (.block 0) #[.authorizer]) (by decide) heff_all]
    rfl

/-! ### 2. `SymbolTable` Extension & Symbol-Closure Predicates -/

/-- `st₂` preserves every string resolution already present in `st₁`. -/
def SymbolTableExtends (st₁ st₂ : SymbolTable) : Prop :=
  ∀ idx s, st₁.resolve? idx = some s → st₂.resolve? idx = some s

theorem SymbolTableExtends.refl (st : SymbolTable) : SymbolTableExtends st st :=
  fun _ _ h => h

theorem SymbolTableExtends.trans {a b c : SymbolTable}
    (hab : SymbolTableExtends a b) (hbc : SymbolTableExtends b c) :
    SymbolTableExtends a c :=
  fun idx s h => hbc idx s (hab idx s h)

theorem SymbolTableExtends.intern (st : SymbolTable) (s : String) :
    SymbolTableExtends st (st.intern s).1 :=
  fun idx existing h => BiscuitProofs.Format.resolve_intern_preserves st s idx existing h

/-- Symbol `idx` resolves in `st`. -/
def SymOk (st : SymbolTable) (idx : UInt64) : Prop :=
  (st.resolve? idx).isSome

theorem resolve?_eq_of_extends {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) {idx : UInt64} (hok : SymOk st₁ idx) :
    st₁.resolve? idx = st₂.resolve? idx := by
  cases h : st₁.resolve? idx with
  | none => simp [SymOk, h] at hok
  | some s => exact (hext idx s h).symm

def MapKeySymsOk (st : SymbolTable) : MapKey → Prop
  | .integer _  => True
  | .string sym => SymOk st sym

def TermSymsOk (st : SymbolTable) : Term → Prop
  | .string sym => SymOk st sym
  | .set xs     => ∀ x ∈ xs.toList, TermSymsOk st x
  | .array xs   => ∀ x ∈ xs.toList, TermSymsOk st x
  | .map xs     => ∀ k v, (k, v) ∈ xs.toList → MapKeySymsOk st k ∧ TermSymsOk st v
  | _           => True
termination_by t => sizeOf t
decreasing_by
  all_goals
    simp_wf
    have h := List.sizeOf_lt_of_mem ‹_›
    cases ‹Array _›
    try simp only [Prod.mk.sizeOf_spec] at h
    simp only [Array.mk.sizeOf_spec]
    omega

def OpUnarySymsOk (st : SymbolTable) : OpUnary → Prop
  | .ffi sym => SymOk st sym
  | _        => True

def OpBinarySymsOk (st : SymbolTable) : OpBinary → Prop
  | .ffi sym => SymOk st sym
  | _        => True

def OpSymsOk (st : SymbolTable) : Op → Prop
  | .value t      => TermSymsOk st t
  | .unary u      => OpUnarySymsOk st u
  | .binary b     => OpBinarySymsOk st b
  | .closure _ os => ∀ o ∈ os.toList, OpSymsOk st o
termination_by op => sizeOf op
decreasing_by
  simp_wf
  have h := List.sizeOf_lt_of_mem ‹_›
  cases os; dsimp only at h
  simp only [Array.mk.sizeOf_spec]
  omega

def ValueSymsOk (st : SymbolTable) : Value → Prop
  | .closure _ os => ∀ o ∈ os.toList, OpSymsOk st o
  | .set xs       => ∀ x ∈ xs.toList, ValueSymsOk st x
  | .array xs     => ∀ x ∈ xs.toList, ValueSymsOk st x
  | .map xs       => ∀ k v, (k, v) ∈ xs.toList → ValueSymsOk st v
  | _             => True
termination_by v => sizeOf v
decreasing_by
  all_goals
    simp_wf
    have h := List.sizeOf_lt_of_mem ‹_›
    cases ‹Array _›
    try simp only [Prod.mk.sizeOf_spec] at h
    simp only [Array.mk.sizeOf_spec]
    omega

/-- FFI callbacks never manufacture runtime closures containing unresolved symbol indices. -/
def FfiSymsOk (st : SymbolTable) (ffi : FfiTable) : Prop :=
  (∀ name f v r, ffi.unary name = some f → f v = .ok r → ValueSymsOk st r) ∧
  (∀ name f v1 v2 r, ffi.binary name = some f → f v1 v2 = .ok r → ValueSymsOk st r)

def ExprSymsOk (st : SymbolTable) (e : Expression) : Prop :=
  ∀ op ∈ e.ops.toList, OpSymsOk st op

def FactSymsOk (st : SymbolTable) (f : Fact) : Prop :=
  ∀ t ∈ f.predicate.terms.toList, TermSymsOk st t

def RuleSymsOk (st : SymbolTable) (r : Rule) : Prop :=
  (∀ t ∈ r.head.terms.toList, TermSymsOk st t) ∧
  (∀ e ∈ r.expressions.toList, ExprSymsOk st e)

def CheckSymsOk (st : SymbolTable) (c : Check) : Prop :=
  ∀ q ∈ c.queries.toList, RuleSymsOk st q

def PolicySymsOk (st : SymbolTable) (p : Policy) : Prop :=
  ∀ q ∈ p.queries.toList, RuleSymsOk st q

def WorldSymsOk (st : SymbolTable) (w : World) : Prop :=
  ∀ tf ∈ w.facts.toList, FactSymsOk st tf.fact

/-! ### 2b. Full Table Extension (with Public Keys), Prefix Scope Predicates, & Monotonicity -/

/-- `st₂` preserves every string AND public-key resolution already present in `st₁`. -/
def SymbolTableExtendsFull (st₁ st₂ : SymbolTable) : Prop :=
  SymbolTableExtends st₁ st₂ ∧
  ∀ idx pk, st₁.resolvePublicKey? idx = some pk → st₂.resolvePublicKey? idx = some pk

theorem SymbolTableExtendsFull.refl (st : SymbolTable) : SymbolTableExtendsFull st st :=
  ⟨SymbolTableExtends.refl st, fun _ _ h => h⟩

theorem SymbolTableExtendsFull.trans {a b c : SymbolTable}
    (hab : SymbolTableExtendsFull a b) (hbc : SymbolTableExtendsFull b c) :
    SymbolTableExtendsFull a c :=
  ⟨hab.1.trans hbc.1, fun idx pk h => hbc.2 idx pk (hab.2 idx pk h)⟩

theorem SymbolTableExtendsFull.intern (st : SymbolTable) (s : String) :
    SymbolTableExtendsFull st (st.intern s).1 := by
  refine ⟨SymbolTableExtends.intern st s, fun idx pk h => ?_⟩
  unfold SymbolTable.intern
  cases st.indexOf? s with
  | some _ => exact h
  | none => exact h

theorem SymbolTableExtendsFull.internPublicKey (st : SymbolTable) (pk : PublicKey) :
    SymbolTableExtendsFull st (st.internPublicKey pk).1 := by
  unfold SymbolTable.internPublicKey
  cases st.indexOfPublicKey? pk with
  | some _ => exact SymbolTableExtendsFull.refl st
  | none =>
      refine ⟨fun _ _ h => h, fun idx existing h => ?_⟩
      unfold SymbolTable.resolvePublicKey? at h ⊢
      have hi := (Array.getElem?_eq_some_iff.mp h).1
      dsimp only
      rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi]
      exact h

theorem SymbolTableExtendsFull.extendBlock {st st' : SymbolTable}
    {syms : Array String} {pks : Array PublicKey}
    (h : st.extendBlock syms pks = .ok st') :
    SymbolTableExtendsFull st st' :=
  ⟨fun idx s hs => BiscuitProofs.Format.resolve_extendBlock_preserves st st' syms pks idx s h hs,
   fun idx pk hp => BiscuitProofs.Format.resolvePublicKey_extendBlock_preserves st st' syms pks idx pk h hp⟩

theorem resolvePublicKey?_eq_of_extendsFull {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtendsFull st₁ st₂) {idx : Nat}
    (hok : (st₁.resolvePublicKey? idx).isSome) :
    st₁.resolvePublicKey? idx = st₂.resolvePublicKey? idx := by
  cases h : st₁.resolvePublicKey? idx with
  | none => simp [h] at hok
  | some pk => exact (hext.2 idx pk h).symm

/-- Every non-negative `.publicKey` index referenced by `s` resolves in `st`. -/
def ScopePkOk (st : SymbolTable) : Scope → Prop
  | .authority => True
  | .previous  => True
  | .publicKey pkIdx => pkIdx < 0 ∨ (st.resolvePublicKey? pkIdx.toInt.toNat).isSome

/-- Any `.publicKey` scope matching in `pkTable` does not match any suffix external key at index `> L`. -/
def ScopeNoSuffixMatch (L : Nat) (pkTable : Array PublicKey)
    (extKeys : Array (Option PublicKey)) : Scope → Prop
  | .authority => True
  | .previous  => True
  | .publicKey pkIdx =>
      pkIdx < 0 ∨
      ∀ targetPk, pkTable[pkIdx.toInt.toNat]? = some targetPk →
        ∀ i, L < i → ∀ (hi : i < extKeys.size), extKeys[i]'hi ≠ some targetPk

/-- `extKeys₂` extends `extKeys₁` (which covers blocks `0..L`) without altering entries `0..L`. -/
def ExtKeysExtendsPrefix (L : Nat) (extKeys₁ extKeys₂ : Array (Option PublicKey)) : Prop :=
  extKeys₁.size = L + 1 ∧ L + 1 ≤ extKeys₂.size ∧
  ∀ i (h1 : i < extKeys₁.size) (h2 : i < extKeys₂.size), extKeys₂[i]'h2 = extKeys₁[i]'h1

theorem SymOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {idx : UInt64}
    (h : SymOk st₁ idx) : SymOk st₂ idx := by
  unfold SymOk at h ⊢
  rw [← resolve?_eq_of_extends hext h]
  exact h

theorem MapKeySymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {k : MapKey}
    (h : MapKeySymsOk st₁ k) : MapKeySymsOk st₂ k := by
  cases k with
  | integer _ => trivial
  | string sym => exact SymOk.mono hext h

theorem TermSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) :
    ∀ (t : Term), TermSymsOk st₁ t → TermSymsOk st₂ t
  | .variable _, _ | .integer _, _ | .date _, _ | .bytes _, _ | .bool _, _ | .null, _ => by
      simp [TermSymsOk]
  | .string _, h => by
      simp only [TermSymsOk] at h ⊢
      exact SymOk.mono hext h
  | .set xs, h => by
      simp only [TermSymsOk] at h ⊢
      intro x hx
      exact TermSymsOk.mono hext x (h x hx)
  | .array xs, h => by
      simp only [TermSymsOk] at h ⊢
      intro x hx
      exact TermSymsOk.mono hext x (h x hx)
  | .map xs, h => by
      simp only [TermSymsOk] at h ⊢
      intro k v hkv
      exact ⟨MapKeySymsOk.mono hext (h k v hkv).1, TermSymsOk.mono hext v (h k v hkv).2⟩
termination_by t => sizeOf t
decreasing_by
  all_goals
    simp_wf
    have hmem := List.sizeOf_lt_of_mem ‹_›
    cases ‹Array _›
    try simp only [Prod.mk.sizeOf_spec] at hmem
    simp only [Array.mk.sizeOf_spec]
    omega

theorem OpUnarySymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {u : OpUnary}
    (h : OpUnarySymsOk st₁ u) : OpUnarySymsOk st₂ u := by
  cases u with
  | ffi sym => exact SymOk.mono hext h
  | _ => trivial

theorem OpBinarySymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {b : OpBinary}
    (h : OpBinarySymsOk st₁ b) : OpBinarySymsOk st₂ b := by
  cases b with
  | ffi sym => exact SymOk.mono hext h
  | _ => trivial

theorem OpSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) :
    ∀ (op : Op), OpSymsOk st₁ op → OpSymsOk st₂ op
  | .value t, h => by
      simp only [OpSymsOk] at h ⊢
      exact TermSymsOk.mono hext t h
  | .unary u, h => by
      simp only [OpSymsOk] at h ⊢
      exact OpUnarySymsOk.mono hext h
  | .binary b, h => by
      simp only [OpSymsOk] at h ⊢
      exact OpBinarySymsOk.mono hext h
  | .closure _ os, h => by
      simp only [OpSymsOk] at h ⊢
      intro o ho
      exact OpSymsOk.mono hext o (h o ho)
termination_by op => sizeOf op
decreasing_by
  simp_wf
  have hmem := List.sizeOf_lt_of_mem ‹_›
  cases os; dsimp only at hmem
  simp only [Array.mk.sizeOf_spec]
  omega

theorem ValueSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) :
    ∀ (v : Value), ValueSymsOk st₁ v → ValueSymsOk st₂ v
  | .closure _ os, h => by
      simp only [ValueSymsOk] at h ⊢
      intro o ho
      exact OpSymsOk.mono hext o (h o ho)
  | .set xs, h => by
      simp only [ValueSymsOk] at h ⊢
      intro x hx
      exact ValueSymsOk.mono hext x (h x hx)
  | .array xs, h => by
      simp only [ValueSymsOk] at h ⊢
      intro x hx
      exact ValueSymsOk.mono hext x (h x hx)
  | .map xs, h => by
      simp only [ValueSymsOk] at h ⊢
      intro k v hkv
      exact ValueSymsOk.mono hext v (h k v hkv)
  | .integer _, _ | .string _, _ | .date _, _ | .bytes _, _ | .bool _, _ | .null, _ => by
      simp [ValueSymsOk]
termination_by v => sizeOf v
decreasing_by
  all_goals
    simp_wf
    have hmem := List.sizeOf_lt_of_mem ‹_›
    cases ‹Array _›
    try simp only [Prod.mk.sizeOf_spec] at hmem
    simp only [Array.mk.sizeOf_spec]
    omega

theorem FfiSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {ffi : FfiTable}
    (h : FfiSymsOk st₁ ffi) : FfiSymsOk st₂ ffi :=
  ⟨fun name f v r hf hr => ValueSymsOk.mono hext r (h.1 name f v r hf hr),
   fun name f v1 v2 r hf hr => ValueSymsOk.mono hext r (h.2 name f v1 v2 r hf hr)⟩

theorem ExprSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {e : Expression}
    (h : ExprSymsOk st₁ e) : ExprSymsOk st₂ e :=
  fun op hop => OpSymsOk.mono hext op (h op hop)

theorem FactSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {f : Fact}
    (h : FactSymsOk st₁ f) : FactSymsOk st₂ f :=
  fun t ht => TermSymsOk.mono hext t (h t ht)

theorem RuleSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {r : Rule}
    (h : RuleSymsOk st₁ r) : RuleSymsOk st₂ r :=
  ⟨fun t ht => TermSymsOk.mono hext t (h.1 t ht),
   fun e he => ExprSymsOk.mono hext (h.2 e he)⟩

theorem CheckSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {c : Check}
    (h : CheckSymsOk st₁ c) : CheckSymsOk st₂ c :=
  fun q hq => RuleSymsOk.mono hext (h q hq)

theorem PolicySymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {p : Policy}
    (h : PolicySymsOk st₁ p) : PolicySymsOk st₂ p :=
  fun q hq => RuleSymsOk.mono hext (h q hq)

theorem WorldSymsOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtends st₁ st₂) {w : World}
    (h : WorldSymsOk st₁ w) : WorldSymsOk st₂ w :=
  fun tf htf => FactSymsOk.mono hext (h tf htf)

theorem ScopePkOk.mono {st₁ st₂ : SymbolTable} (hext : SymbolTableExtendsFull st₁ st₂) {s : Scope}
    (h : ScopePkOk st₁ s) : ScopePkOk st₂ s := by
  cases s with
  | authority | previous => trivial
  | publicKey pkIdx =>
      rcases h with hneg | hsome
      · exact .inl hneg
      · exact .inr (by rw [← resolvePublicKey?_eq_of_extendsFull hext hsome]; exact hsome)

/-! ### 3. Preservation of `TermSymsOk` and `ValueSymsOk` Under Canonicalization & Evaluation -/

private theorem mem_insertSortedBy_subset {α : Type} (cmp : α → α → Ordering) (rep : Bool)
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

private theorem mem_sortDedupBy_subset {α : Type} (cmp : α → α → Ordering) (rep : Bool)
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
        · rcases mem_insertSortedBy_subset cmp rep x acc ha with rfl | hb
          · exact .inl (List.mem_cons_self ..)
          · exact .inr hb
  simpa using hfold xs.toList [] hz

mutual
  private theorem canonicalizeTerm_symsOk (st : SymbolTable) :
      ∀ (t : Term), TermSymsOk st t → TermSymsOk st (canonicalizeTerm t)
    | .variable _, _ => by simp [canonicalizeTerm, TermSymsOk]
    | .integer _, _ => by simp [canonicalizeTerm, TermSymsOk]
    | .string _, h => by simpa [canonicalizeTerm] using h
    | .date _, _ => by simp [canonicalizeTerm, TermSymsOk]
    | .bytes _, _ => by simp [canonicalizeTerm, TermSymsOk]
    | .bool _, _ => by simp [canonicalizeTerm, TermSymsOk]
    | .null, _ => by simp [canonicalizeTerm, TermSymsOk]
    | .set (.mk xs), h => by
        simp only [canonicalizeTerm, TermSymsOk] at h ⊢
        intro x hx
        have hmem := mem_sortDedupBy_subset compareTerm false (canonicalizeTermList xs).toArray hx
        exact canonicalizeTermList_symsOk st xs h x (by simpa using hmem)
    | .array (.mk xs), h => by
        simp only [canonicalizeTerm, TermSymsOk] at h ⊢
        intro x hx
        exact canonicalizeTermList_symsOk st xs h x (by simpa using hx)
    | .map (.mk xs), h => by
        simp only [canonicalizeTerm, TermSymsOk] at h ⊢
        intro k v hkv
        have hmem := mem_sortDedupBy_subset (fun (a b : MapKey × Term) => compareMapKey a.1 b.1) true
          (canonicalizeMapEntryList xs).toArray hkv
        exact canonicalizeMapEntryList_symsOk st xs h k v (by simpa using hmem)
  termination_by t => sizeOf t

  private theorem canonicalizeTermList_symsOk (st : SymbolTable) :
      ∀ (l : List Term), (∀ x ∈ l, TermSymsOk st x) →
        ∀ x ∈ canonicalizeTermList l, TermSymsOk st x
    | [], _, _, hx => by simp [canonicalizeTermList] at hx
    | a :: as, h, x, hx => by
        simp only [canonicalizeTermList, List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact canonicalizeTerm_symsOk st a (h a (List.mem_cons_self ..))
        · exact canonicalizeTermList_symsOk st as (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hm
  termination_by l => sizeOf l

  private theorem canonicalizeMapEntryList_symsOk (st : SymbolTable) :
      ∀ (l : List (MapKey × Term)), (∀ k v, (k, v) ∈ l → MapKeySymsOk st k ∧ TermSymsOk st v) →
        ∀ k v, (k, v) ∈ canonicalizeMapEntryList l → MapKeySymsOk st k ∧ TermSymsOk st v
    | [], _, _, _, h => by simp [canonicalizeMapEntryList] at h
    | (k0, v0) :: as, h, k, v, hkv => by
        simp only [canonicalizeMapEntryList, List.mem_cons, Prod.mk.injEq] at hkv
        rcases hkv with ⟨hkeq, hveq⟩ | hm
        · have h0 := h k0 v0 (List.mem_cons_self ..)
          rw [hkeq, hveq]
          exact ⟨h0.1, canonicalizeTerm_symsOk st v0 h0.2⟩
        · exact canonicalizeMapEntryList_symsOk st as (fun k' v' hm' => h k' v' (List.mem_cons_of_mem _ hm')) k v hm
  termination_by l => sizeOf l
end

theorem canonicalizeFact_symsOk (st : SymbolTable) (f : Fact) (h : FactSymsOk st f) :
    FactSymsOk st (canonicalizeFact f) := by
  intro t ht
  unfold canonicalizeFact canonicalizePredicate at ht
  simp only [Array.toList_map, List.mem_map] at ht
  rcases ht with ⟨t0, ht0, rfl⟩
  exact canonicalizeTerm_symsOk st t0 (h t0 ht0)

/-! ### 4. Expression VM Symbol-Table Invariance -/

mutual
  private theorem value_ofTerm_symbolTable_eq {st₁ st₂ : SymbolTable}
      (hext : SymbolTableExtends st₁ st₂) :
      ∀ (t : Term) (bindings : ValueBindings),
        (∀ p ∈ bindings.toList, ValueSymsOk st₁ p.2) →
        TermSymsOk st₁ t →
        Value.ofTerm st₁ bindings t = Value.ofTerm st₂ bindings t ∧
        ∀ v, Value.ofTerm st₁ bindings t = .ok v → ValueSymsOk st₁ v
    | .variable id, bindings, hb, _ => by
        unfold Value.ofTerm
        refine ⟨rfl, fun v hv => ?_⟩
        cases hl : lookupBinding bindings id with
        | none => simp [hl] at hv
        | some v0 =>
            simp only [hl, Except.ok.injEq] at hv; subst hv
            unfold lookupBinding at hl
            cases hf : bindings.find? (fun p => p.1 == id) with
            | none => simp [hf] at hl
            | some p =>
                rw [hf] at hl; simp only [Option.some.injEq] at hl; subst hl
                exact hb p (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf))
    | .integer _, _, _, _ => by
        unfold Value.ofTerm
        exact ⟨rfl, fun v hv => by cases hv; simp [ValueSymsOk]⟩
    | .date _, _, _, _ => by
        unfold Value.ofTerm
        exact ⟨rfl, fun v hv => by cases hv; simp [ValueSymsOk]⟩
    | .bytes _, _, _, _ => by
        unfold Value.ofTerm
        exact ⟨rfl, fun v hv => by cases hv; simp [ValueSymsOk]⟩
    | .bool _, _, _, _ => by
        unfold Value.ofTerm
        exact ⟨rfl, fun v hv => by cases hv; simp [ValueSymsOk]⟩
    | .null, _, _, _ => by
        unfold Value.ofTerm
        exact ⟨rfl, fun v hv => by cases hv; simp [ValueSymsOk]⟩
    | .string sym, _, _, hok => by
        have hres := resolve?_eq_of_extends hext (by simpa [TermSymsOk] using hok)
        unfold Value.ofTerm resolveString
        simp only [hres]
        refine ⟨trivial, fun v hv => ?_⟩
        cases h : st₂.resolve? sym <;> simp [h, Bind.bind, Except.bind] at hv
        subst hv; simp [ValueSymsOk]
    | .set (.mk xs), _, _, hok => by
        have hok' : ∀ x ∈ xs, TermSymsOk st₁ x := by simpa [TermSymsOk] using hok
        have ⟨hEq, hVs⟩ := value_ofTermSetList_symbolTable_eq hext xs hok'
        unfold Value.ofTerm
        simp only [Bind.bind, Except.bind, hEq]
        refine ⟨trivial, fun v hv => ?_⟩
        cases h : Value.ofTermSetList st₂ xs with
        | error _ => simp [h] at hv
        | ok vs =>
            simp only [h, Except.ok.injEq] at hv; subst hv
            unfold Value.mkSet; simp only [ValueSymsOk]
            intro u hu
            have hmem := mem_sortDedupBy_subset compareValue false vs.toArray hu
            exact hVs vs (hEq.trans h) u (by simpa using hmem)
    | .array (.mk xs), _, _, hok => by
        have hok' : ∀ x ∈ xs, TermSymsOk st₁ x := by simpa [TermSymsOk] using hok
        have ⟨hEq, hVs⟩ := value_ofTermConstList_symbolTable_eq hext xs hok'
        unfold Value.ofTerm
        simp only [Bind.bind, Except.bind, hEq]
        refine ⟨trivial, fun v hv => ?_⟩
        cases h : Value.ofTermConstList st₂ xs with
        | error _ => simp [h] at hv
        | ok vs =>
            simp only [h, Except.ok.injEq] at hv; subst hv
            simp only [ValueSymsOk]
            intro u hu; exact hVs vs (hEq.trans h) u (by simpa using hu)
    | .map (.mk xs), _, _, hok => by
        have hok' : ∀ k v, (k, v) ∈ xs → MapKeySymsOk st₁ k ∧ TermSymsOk st₁ v := by
          simpa [TermSymsOk] using hok
        have ⟨hEq, hVs⟩ := value_ofTermMapList_symbolTable_eq hext xs hok'
        unfold Value.ofTerm
        simp only [Bind.bind, Except.bind, hEq]
        refine ⟨trivial, fun v hv => ?_⟩
        cases h : Value.ofTermMapList st₂ xs with
        | error _ => simp [h] at hv
        | ok kvs =>
            simp only [h, Except.ok.injEq] at hv; subst hv
            unfold Value.mkMap; simp only [ValueSymsOk]
            intro k val hkv
            have hmem := mem_sortDedupBy_subset (fun (a b : ValueMapKey × Value) => compareValueMapKey a.1 b.1)
              true kvs.toArray hkv
            exact hVs kvs (hEq.trans h) k val (by simpa using hmem)
  termination_by t => sizeOf t

  private theorem value_ofTermSetList_symbolTable_eq {st₁ st₂ : SymbolTable}
      (hext : SymbolTableExtends st₁ st₂) :
      ∀ (l : List Term), (∀ x ∈ l, TermSymsOk st₁ x) →
        Value.ofTermSetList st₁ l = Value.ofTermSetList st₂ l ∧
        ∀ vs, Value.ofTermSetList st₁ l = .ok vs → ∀ v ∈ vs, ValueSymsOk st₁ v
    | [], _ => by
        unfold Value.ofTermSetList
        exact ⟨rfl, fun _ h _ hm => by cases h; cases hm⟩
    | x :: rest, hl => by
        unfold Value.ofTermSetList
        by_cases hbad : x.isVariable || x.isSet
        · simp [hbad]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
          have ⟨hxEq, hxOk⟩ := value_ofTerm_symbolTable_eq hext x #[] (by simp) (hl x (List.mem_cons_self ..))
          have ⟨hrEq, hrOk⟩ := value_ofTermSetList_symbolTable_eq hext rest (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          rw [hxEq]
          cases h1 : Value.ofTerm st₂ #[] x with
          | error _ => simp
          | ok v =>
              rw [hrEq]
              cases h2 : Value.ofTermSetList st₂ rest with
              | error _ => simp
              | ok vs =>
                  refine ⟨rfl, fun out hout u hu => ?_⟩
                  simp only [Except.ok.injEq] at hout; subst hout
                  rcases List.mem_cons.mp hu with rfl | hum
                  · exact hxOk u (hxEq.trans h1)
                  · exact hrOk vs (hrEq.trans h2) u hum
  termination_by l => sizeOf l

  private theorem value_ofTermConstList_symbolTable_eq {st₁ st₂ : SymbolTable}
      (hext : SymbolTableExtends st₁ st₂) :
      ∀ (l : List Term), (∀ x ∈ l, TermSymsOk st₁ x) →
        Value.ofTermConstList st₁ l = Value.ofTermConstList st₂ l ∧
        ∀ vs, Value.ofTermConstList st₁ l = .ok vs → ∀ v ∈ vs, ValueSymsOk st₁ v
    | [], _ => by
        unfold Value.ofTermConstList
        exact ⟨rfl, fun _ h _ hm => by cases h; cases hm⟩
    | x :: rest, hl => by
        unfold Value.ofTermConstList
        by_cases hbad : x.isVariable
        · simp [hbad]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
          have ⟨hxEq, hxOk⟩ := value_ofTerm_symbolTable_eq hext x #[] (by simp) (hl x (List.mem_cons_self ..))
          have ⟨hrEq, hrOk⟩ := value_ofTermConstList_symbolTable_eq hext rest (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          rw [hxEq]
          cases h1 : Value.ofTerm st₂ #[] x with
          | error _ => simp
          | ok v =>
              rw [hrEq]
              cases h2 : Value.ofTermConstList st₂ rest with
              | error _ => simp
              | ok vs =>
                  refine ⟨rfl, fun out hout u hu => ?_⟩
                  simp only [Except.ok.injEq] at hout; subst hout
                  rcases List.mem_cons.mp hu with rfl | hum
                  · exact hxOk u (hxEq.trans h1)
                  · exact hrOk vs (hrEq.trans h2) u hum
  termination_by l => sizeOf l

  private theorem value_ofTermMapList_symbolTable_eq {st₁ st₂ : SymbolTable}
      (hext : SymbolTableExtends st₁ st₂) :
      ∀ (l : List (MapKey × Term)), (∀ k v, (k, v) ∈ l → MapKeySymsOk st₁ k ∧ TermSymsOk st₁ v) →
        Value.ofTermMapList st₁ l = Value.ofTermMapList st₂ l ∧
        ∀ kvs, Value.ofTermMapList st₁ l = .ok kvs → ∀ k v, (k, v) ∈ kvs → ValueSymsOk st₁ v
    | [], _ => by
        unfold Value.ofTermMapList
        exact ⟨rfl, fun _ h _ _ hm => by cases h; cases hm⟩
    | (k, v) :: rest, hl => by
        have hp := hl k v (List.mem_cons_self ..)
        unfold Value.ofTermMapList
        by_cases hbad : v.isVariable
        · simp [hbad]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
          have hkEq : resolveMapKey st₁ k = resolveMapKey st₂ k := by
            cases k with
            | integer _ => rfl
            | string sym =>
                unfold resolveMapKey resolveString
                dsimp only
                rw [resolve?_eq_of_extends hext hp.1]
          have ⟨hvEq, hvOk⟩ := value_ofTerm_symbolTable_eq hext v #[] (by simp) hp.2
          have ⟨hrEq, hrOk⟩ := value_ofTermMapList_symbolTable_eq hext rest (fun k' v' hm' => hl k' v' (List.mem_cons_of_mem _ hm'))
          rw [hkEq]
          cases h0 : resolveMapKey st₂ k with
          | error _ => simp
          | ok rk =>
              rw [hvEq]
              cases h1 : Value.ofTerm st₂ #[] v with
              | error _ => simp
              | ok rv =>
                  rw [hrEq]
                  cases h2 : Value.ofTermMapList st₂ rest with
                  | error _ => simp
                  | ok kvs =>
                      refine ⟨rfl, fun out hout k' v' hkv => ?_⟩
                      simp only [Except.ok.injEq] at hout; subst hout
                      simp only [List.mem_cons, Prod.mk.injEq] at hkv
                      rcases hkv with ⟨_, rfl⟩ | hum
                      · exact hvOk v' (hvEq.trans h1)
                      · exact hrOk kvs (hrEq.trans h2) k' v' hum
  termination_by l => sizeOf l
end

private theorem resolveBindings_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (bindings : Bindings)
    (hb : ∀ p ∈ bindings.toList, TermSymsOk st₁ p.2) :
    resolveBindings st₁ bindings = resolveBindings st₂ bindings ∧
    ∀ vb, resolveBindings st₁ bindings = .ok vb → ∀ p ∈ vb.toList, ValueSymsOk st₁ p.2 := by
  unfold resolveBindings
  rw [← Array.foldlM_toList, ← Array.foldlM_toList]
  suffices h : ∀ (l : List (UInt32 × Term)) (acc : ValueBindings),
      (∀ p ∈ l, TermSymsOk st₁ p.2) →
      (∀ p ∈ acc.toList, ValueSymsOk st₁ p.2) →
      l.foldlM (init := acc) (fun a (id, t) => do let v ← Value.ofTerm st₁ #[] t; .ok (a.push (id, v))) =
      l.foldlM (init := acc) (fun a (id, t) => do let v ← Value.ofTerm st₂ #[] t; .ok (a.push (id, v))) ∧
      ∀ vb, l.foldlM (init := acc) (fun a (id, t) => do let v ← Value.ofTerm st₁ #[] t; .ok (a.push (id, v))) = .ok vb →
        ∀ p ∈ vb.toList, ValueSymsOk st₁ p.2 from
    h bindings.toList #[] hb (by simp)
  intro l; induction l with
  | nil => intro acc _ ha; exact ⟨rfl, fun vb hvb => by cases hvb; exact ha⟩
  | cons p rest ih =>
      rcases p with ⟨id, t⟩
      intro acc hl ha
      simp only [List.foldlM_cons, Bind.bind, Except.bind]
      have ⟨htEq, htOk⟩ := value_ofTerm_symbolTable_eq hext t #[] (by simp) (hl (id, t) (List.mem_cons_self ..))
      rw [htEq]
      cases hv : Value.ofTerm st₂ #[] t with
      | error _ => simp
      | ok v =>
          have ha' : ∀ q ∈ (acc.push (id, v)).toList, ValueSymsOk st₁ q.2 := by
            intro q hq
            rw [Array.toList_push, List.mem_append] at hq
            rcases hq with hq | hq
            · exact ha q hq
            · simp at hq; subst hq; exact htOk v (htEq.trans hv)
          exact ih (acc.push (id, v)) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) ha'

private theorem evalUnary_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (u : OpUnary) (v : Value) (ffi : FfiTable)
    (hu : OpUnarySymsOk st₁ u) (hv : ValueSymsOk st₁ v) (hffi : FfiSymsOk st₁ ffi) :
    evalUnary u v st₁ ffi = evalUnary u v st₂ ffi ∧
    ∀ r, evalUnary u v st₁ ffi = .ok r → ValueSymsOk st₁ r := by
  cases u with
  | negate =>
      exact ⟨rfl, fun r hr => by unfold evalUnary at hr; cases v <;> simp at hr; subst hr; simp [ValueSymsOk]⟩
  | parens =>
      refine ⟨rfl, fun r hr => ?_⟩
      unfold evalUnary at hr; dsimp only at hr
      split at hr
      · cases hr
      · simp only [Except.ok.injEq] at hr; subst hr; exact hv
  | length =>
      exact ⟨rfl, fun r hr => by unfold evalUnary at hr; cases v <;> simp at hr; all_goals (subst hr; simp [ValueSymsOk])⟩
  | typeOf =>
      exact ⟨rfl, fun r hr => by
        unfold evalUnary at hr; simp only [Bind.bind, Except.bind] at hr
        cases h : v.typeName <;> simp [h] at hr; subst hr; simp [ValueSymsOk]⟩
  | ffi sym =>
      have hres := resolve?_eq_of_extends hext (by simpa [OpUnarySymsOk] using hu)
      unfold evalUnary
      simp only [resolveString, hres]
      refine ⟨trivial, fun r hr => ?_⟩
      simp only [Bind.bind, Except.bind] at hr
      split at hr
      · simp [throw, throwThe, MonadExceptOf.throw] at hr
      · cases hs : st₂.resolve? sym with
        | none => simp [hs] at hr
        | some fnName =>
            simp only [hs] at hr
            cases hf : ffi.unary fnName with
            | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hr
            | some f =>
                simp only [hf] at hr
                cases hfr : f v with
                | error _ => simp [hfr, throw, throwThe, MonadExceptOf.throw] at hr
                | ok res =>
                    simp only [hfr] at hr
                    split at hr
                    · simp [throw, throwThe, MonadExceptOf.throw] at hr
                    · simp only [Except.ok.injEq] at hr; subst hr; exact hffi.1 fnName f v res hf hfr

private theorem evalBinarySimple_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (b : OpBinary) (lhs rhs : Value) (ffi : FfiTable)
    (hb : OpBinarySymsOk st₁ b) (hl : ValueSymsOk st₁ lhs) (hr : ValueSymsOk st₁ rhs)
    (hffi : FfiSymsOk st₁ ffi) :
    evalBinarySimple b lhs rhs st₁ ffi = evalBinarySimple b lhs rhs st₂ ffi ∧
    ∀ res, evalBinarySimple b lhs rhs st₁ ffi = .ok res → ValueSymsOk st₁ res := by
  cases b with
  | ffi sym =>
      have hres := resolve?_eq_of_extends hext (by simpa [OpBinarySymsOk] using hb)
      unfold evalBinarySimple
      simp only [resolveString, hres]
      refine ⟨trivial, fun res hres' => ?_⟩
      simp only [Bind.bind, Except.bind] at hres'
      split at hres'
      · simp [throw, throwThe, MonadExceptOf.throw] at hres'
      · cases hs : st₂.resolve? sym with
        | none => simp [hs] at hres'
        | some fnName =>
            simp only [hs] at hres'
            cases hf : ffi.binary fnName with
            | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at hres'
            | some f =>
                simp only [hf] at hres'
                cases hfr : f lhs rhs with
                | error _ => simp [hfr, throw, throwThe, MonadExceptOf.throw] at hres'
                | ok r =>
                    simp only [hfr] at hres'
                    split at hres'
                    · simp [throw, throwThe, MonadExceptOf.throw] at hres'
                    · simp only [Except.ok.injEq] at hres'; subst hres'; exact hffi.2 fnName f lhs rhs r hf hfr
  | intersection =>
      refine ⟨rfl, fun res hres' => ?_⟩
      unfold evalBinarySimple at hres'
      cases lhs <;> cases rhs <;> simp at hres'
      subst hres'; simp only [ValueSymsOk] at hl ⊢
      intro x hx
      have hm := (Array.mem_toList_iff.mp hx)
      rw [Array.mem_filter] at hm
      exact hl x (Array.mem_toList_iff.mpr hm.1)
  | union =>
      refine ⟨rfl, fun res hres' => ?_⟩
      unfold evalBinarySimple at hres'
      cases lhs <;> cases rhs <;> simp at hres'
      subst hres'; unfold Value.mkSet; simp only [ValueSymsOk] at hl hr ⊢
      intro x hx
      have hm := mem_sortDedupBy_subset compareValue false _ hx
      rw [Array.toList_append, List.mem_append] at hm
      exact hm.elim (hl x) (hr x)
  | get =>
      refine ⟨rfl, fun res hres' => ?_⟩
      unfold evalBinarySimple at hres'
      cases lhs with
      | array elems =>
          cases rhs with
          | integer idx =>
              dsimp only at hres'
              split at hres'
              · cases hres'; simp [ValueSymsOk]
              · cases hg : elems[idx.toInt.toNat]? with
                | none => rw [hg] at hres'; cases hres'; simp [ValueSymsOk]
                | some v =>
                    rw [hg] at hres'; cases hres'
                    simp only [ValueSymsOk] at hl
                    have hi := Array.getElem?_eq_some_iff.mp hg
                    rcases hi with ⟨hlt, hget⟩
                    rw [← hget]
                    exact hl _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
          | _ => cases hres'
      | map entries =>
          cases rhs with
          | integer k =>
              dsimp only at hres'
              cases hf : entries.find? (fun p => p.1 == .integer k) with
              | none => rw [hf] at hres'; cases hres'; simp [ValueSymsOk]
              | some kv =>
                  rw [hf] at hres'; cases hres'
                  simp only [ValueSymsOk] at hl
                  exact hl kv.1 kv.2 (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf))
          | string k =>
              dsimp only at hres'
              cases hf : entries.find? (fun p => p.1 == .string k) with
              | none => rw [hf] at hres'; cases hres'; simp [ValueSymsOk]
              | some kv =>
                  rw [hf] at hres'; cases hres'
                  simp only [ValueSymsOk] at hl
                  exact hl kv.1 kv.2 (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf))
          | _ => cases hres'
      | _ => cases hres'
  | add | sub | mul | div =>
      refine ⟨rfl, fun res hres' => ?_⟩
      unfold evalBinarySimple at hres'
      cases lhs <;> cases rhs
      all_goals
        try simp only [Functor.map, Except.map] at hres'
        try cases hres'
        try (split at hres' <;> cases hres')
        try simp [ValueSymsOk]
  | regex =>
      refine ⟨rfl, fun res hres' => ?_⟩
      unfold evalBinarySimple at hres'
      cases lhs <;> cases rhs <;> simp at hres'
      rename_i s1 s2
      cases h : Regex.parse s2 <;> simp [h] at hres'
      subst hres'; simp [ValueSymsOk]
  | lessThan | greaterThan | lessOrEqual | greaterOrEqual | equal | notEqual
  | heterogeneousEqual | heterogeneousNotEqual | contains | prefixOp | suffixOp
  | and | or | bitwiseAnd | bitwiseOr | bitwiseXor
  | lazyAnd | lazyOr | all | any | tryOr =>
      refine ⟨rfl, fun res hres' => ?_⟩
      unfold evalBinarySimple at hres'
      cases lhs <;> cases rhs <;> simp at hres'
      all_goals
        try (subst hres'; simp [ValueSymsOk])
        try (split at hres' <;> cases hres'; simp [ValueSymsOk])

private theorem bindClosureParams_symsOk (st : SymbolTable) (bindings : ValueBindings)
    (params : Array UInt32) (args : Array Value) (out : ValueBindings)
    (hb : ∀ p ∈ bindings.toList, ValueSymsOk st p.2)
    (ha : ∀ a ∈ args.toList, ValueSymsOk st a)
    (hbind : bindClosureParams bindings params args = .ok out) :
    ∀ p ∈ out.toList, ValueSymsOk st p.2 := by
  unfold bindClosureParams at hbind
  split at hbind
  · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hbind
  · simp only [Pure.pure, Except.pure] at hbind
    have hzip : ∀ p ∈ params.toList.zip args.toList, ValueSymsOk st p.2 :=
      fun p hp => ha p.2 (List.of_mem_zip hp).2
    exact list_foldlM_except_unary
      (fun (a : ValueBindings) (kv : UInt32 × Value) =>
        if hasBinding a kv.1 then throw (EvalError.shadowedVariable kv.1) else pure (a.push (kv.1, kv.2)))
      (fun (_ b : ValueBindings) => ∀ q ∈ b.toList, ValueSymsOk st q.2)
      (fun (a : ValueBindings) => ∀ q ∈ a.toList, ValueSymsOk st q.2)
      (fun _ h => h) (fun _ _ _ _ h => h) (fun _ _ h => h)
      (params.toList.zip args.toList)
      (fun ⟨id, v⟩ hmem a a' ha' hstep => by
        split at hstep
        · cases hstep
        · simp only [pure, Except.pure, Except.ok.injEq] at hstep
          subst hstep
          intro q hq
          rw [Array.toList_push, List.mem_append] at hq
          rcases hq with hq | hq
          · exact ha' q hq
          · simp only [List.mem_singleton] at hq; rw [hq]; exact hzip (id, v) hmem)
      bindings out hb hbind

private theorem quantifierItems_symsOk (st : SymbolTable) (isAll : Bool) (v : Value)
    (hv : ValueSymsOk st v) (s s' : UInt64) (items : List Value)
    (hq : (quantifierItems isAll v).run.run s = (.ok items, s')) :
    ∀ x ∈ items, ValueSymsOk st x := by
  unfold quantifierItems at hq
  cases v with
  | set elems =>
      simp only [esM_pure_run] at hq
      have ⟨h1, _⟩ := Prod.mk.inj hq; have h2 := Except.ok.inj h1; subst h2
      simpa [ValueSymsOk] using hv
  | array elems =>
      simp only [esM_pure_run] at hq
      have ⟨h1, _⟩ := Prod.mk.inj hq; have h2 := Except.ok.inj h1; subst h2
      simpa [ValueSymsOk] using hv
  | map entries =>
      simp only [esM_pure_run] at hq
      have ⟨h1, _⟩ := Prod.mk.inj hq; have h2 := Except.ok.inj h1; subst h2
      simp only [ValueSymsOk] at hv
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨⟨k, val⟩, hmem, rfl⟩
      simp only [ValueSymsOk, List.mem_cons, List.not_mem_nil, or_false]
      intro y hy
      rcases hy with rfl | rfl
      · cases k <;> simp [ValueMapKey.toValue, ValueSymsOk]
      · exact hv k y hmem
  | integer _ | string _ | date _ | bytes _ | bool _ | null | closure _ _ =>
      simp only [esM_throw_run] at hq; cases hq

private theorem esM_eq_bind {ε α β : Type} {P : α → Prop} {Q : β → Prop}
    {m₁ m₂ : ExceptT ε (StateM UInt64) α} {f₁ f₂ : α → ExceptT ε (StateM UInt64) β} {s : UInt64}
    (hm : m₁.run.run s = m₂.run.run s ∧ ∀ a s', m₁.run.run s = (.ok a, s') → P a)
    (hf : ∀ a s', P a →
      (f₁ a).run.run s' = (f₂ a).run.run s' ∧ ∀ b s'', (f₁ a).run.run s' = (.ok b, s'') → Q b) :
    (m₁ >>= f₁).run.run s = (m₂ >>= f₂).run.run s ∧
    ∀ b s'', (m₁ >>= f₁).run.run s = (.ok b, s'') → Q b := by
  simp only [esM_bind_run, hm.1]
  cases h : m₂.run.run s with
  | mk r s' =>
      cases r with
      | error _ => exact ⟨rfl, fun _ _ h0 => by cases h0⟩
      | ok a => exact hf a s' (hm.2 a s' (hm.1.trans h))

private theorem esM_eq_pure {ε α : Type} {P : α → Prop} {a : α} {s : UInt64} (ha : P a) :
    (pure a : ExceptT ε (StateM UInt64) α).run.run s = (pure a : ExceptT ε (StateM UInt64) α).run.run s ∧
    ∀ x s', (pure a : ExceptT ε (StateM UInt64) α).run.run s = (.ok x, s') → P x :=
  ⟨rfl, fun _ _ h => by have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact ha⟩

private theorem esM_eq_throw {ε α : Type} {P : α → Prop} {e : ε} {s : UInt64} :
    (throw e : ExceptT ε (StateM UInt64) α).run.run s = (throw e : ExceptT ε (StateM UInt64) α).run.run s ∧
    ∀ x s', (throw e : ExceptT ε (StateM UInt64) α).run.run s = (.ok x, s') → P x :=
  ⟨rfl, fun _ _ h => by cases h⟩

private theorem esM_eq_throw_bind {ε α β : Type} {Q : β → Prop} {e : ε}
    {f₁ f₂ : α → ExceptT ε (StateM UInt64) β} {s : UInt64} :
    (throw e >>= f₁).run.run s = (throw e >>= f₂).run.run s ∧
    ∀ b s', (throw e >>= f₁).run.run s = (.ok b, s') → Q b := by
  simp only [esM_throw_bind]; exact ⟨trivial, fun _ _ h => by cases h⟩

private theorem evalOps_step_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (ffi : FfiTable) (maxSteps : Option UInt64)
    (hffi : FfiSymsOk st₁ ffi) (depth : Nat)
    (happly : ∀ (params : Array UInt32) (bodyOps : Array Op) (args : Array Value)
        (bindings : ValueBindings) (s : UInt64),
        (∀ op ∈ bodyOps.toList, OpSymsOk st₁ op) →
        (∀ a ∈ args.toList, ValueSymsOk st₁ a) →
        (∀ p ∈ bindings.toList, ValueSymsOk st₁ p.2) →
        (applyClosureAux depth params bodyOps args bindings st₁ ffi maxSteps).run.run s =
        (applyClosureAux depth params bodyOps args bindings st₂ ffi maxSteps).run.run s ∧
        ∀ v s', (applyClosureAux depth params bodyOps args bindings st₁ ffi maxSteps).run.run s = (.ok v, s') →
          ValueSymsOk st₁ v) :
    (∀ (isAll : Bool) (items : List Value) (params : Array UInt32) (bodyOps : Array Op)
       (bindings : ValueBindings) (s : UInt64),
      (∀ op ∈ bodyOps.toList, OpSymsOk st₁ op) →
      (∀ x ∈ items, ValueSymsOk st₁ x) →
      (∀ p ∈ bindings.toList, ValueSymsOk st₁ p.2) →
      (evalQuantifierLoop isAll depth items params bodyOps bindings st₁ ffi maxSteps).run.run s =
      (evalQuantifierLoop isAll depth items params bodyOps bindings st₂ ffi maxSteps).run.run s ∧
      ∀ v s', (evalQuantifierLoop isAll depth items params bodyOps bindings st₁ ffi maxSteps).run.run s = (.ok v, s') →
        ValueSymsOk st₁ v) ∧
    (∀ (ops : List Op) (stack : List Value) (bindings : ValueBindings) (s : UInt64),
      (∀ op ∈ ops, OpSymsOk st₁ op) →
      (∀ v ∈ stack, ValueSymsOk st₁ v) →
      (∀ p ∈ bindings.toList, ValueSymsOk st₁ p.2) →
      (evalOpsAux depth ops stack bindings st₁ ffi maxSteps).run.run s =
      (evalOpsAux depth ops stack bindings st₂ ffi maxSteps).run.run s ∧
      ∀ out s', (evalOpsAux depth ops stack bindings st₁ ffi maxSteps).run.run s = (.ok out, s') →
        ∀ v ∈ out, ValueSymsOk st₁ v) := by
  have hquant : ∀ (isAll : Bool) (items : List Value) (params : Array UInt32) (bodyOps : Array Op)
      (bindings : ValueBindings) (s : UInt64),
      (∀ op ∈ bodyOps.toList, OpSymsOk st₁ op) →
      (∀ x ∈ items, ValueSymsOk st₁ x) →
      (∀ p ∈ bindings.toList, ValueSymsOk st₁ p.2) →
      (evalQuantifierLoop isAll depth items params bodyOps bindings st₁ ffi maxSteps).run.run s =
      (evalQuantifierLoop isAll depth items params bodyOps bindings st₂ ffi maxSteps).run.run s ∧
      ∀ v s', (evalQuantifierLoop isAll depth items params bodyOps bindings st₁ ffi maxSteps).run.run s = (.ok v, s') →
        ValueSymsOk st₁ v := by
    intro isAll items params bodyOps bindings
    induction items with
    | nil =>
        intro s _ _ _; unfold evalQuantifierLoop
        refine ⟨rfl, fun v _ h => ?_⟩
        simp only [esM_pure_run] at h
        have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; simp [ValueSymsOk]
    | cons item more ihq =>
        intro s hbo hit hb
        unfold evalQuantifierLoop; simp only [esM_bind_run]
        have ha : ∀ a ∈ (#[item] : Array Value).toList, ValueSymsOk st₁ a := by
          intro a ha; simp at ha; rw [ha]; exact hit item (List.mem_cons_self ..)
        have ⟨heq, _⟩ := happly params bodyOps #[item] bindings s hbo ha hb
        rw [heq]
        cases h1 : (applyClosureAux depth params bodyOps #[item] bindings st₂ ffi maxSteps).run.run s with
        | mk r s1 =>
            cases r with
            | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
            | ok res =>
                cases res with
                | bool b =>
                    dsimp only
                    split
                    · split
                      · exact ⟨rfl, fun _ _ h => by
                          simp only [esM_pure_run] at h
                          have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; simp [ValueSymsOk]⟩
                      · exact ihq s1 hbo (fun x hx => hit x (List.mem_cons_of_mem _ hx)) hb
                    · split
                      · exact ⟨rfl, fun _ _ h => by
                          simp only [esM_pure_run] at h
                          have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; simp [ValueSymsOk]⟩
                      · exact ihq s1 hbo (fun x hx => hit x (List.mem_cons_of_mem _ hx)) hb
                | _ => exact ⟨rfl, fun _ _ h => by simp only [esM_throw_run] at h; cases h⟩
  refine ⟨hquant, ?_⟩
  intro ops; induction ops with
  | nil =>
      intro stack bindings s _ hst _
      unfold evalOpsAux
      refine ⟨rfl, fun out _ h => ?_⟩
      simp only [esM_pure_run] at h
      have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact hst
  | cons op rest iho =>
      intro stack bindings s hops hst hb
      have hop := hops op (List.mem_cons_self ..)
      have hrest := fun o ho => hops o (List.mem_cons_of_mem _ ho)
      unfold evalOpsAux
      cases op with
      | value t =>
          dsimp only
          have ⟨hvEq, hvOk⟩ := value_ofTerm_symbolTable_eq hext t bindings hb (by simpa [OpSymsOk] using hop)
          rw [hvEq]
          cases h : Value.ofTerm st₂ bindings t with
          | error _ => exact esM_eq_throw_bind
          | ok v =>
              rw [esM_pure_bind, esM_pure_bind]
              exact iho (v :: stack) bindings s hrest
                (fun x hx => (List.mem_cons.mp hx).elim (fun hxv => by rw [hxv]; exact hvOk v (hvEq.trans h)) (hst x)) hb
      | closure ps bodyOps =>
          exact iho (.closure ps bodyOps :: stack) bindings s hrest
            (fun x hx => (List.mem_cons.mp hx).elim (fun hxc => by rw [hxc]; simpa [OpSymsOk, ValueSymsOk] using hop) (hst x)) hb
      | unary u =>
          dsimp only
          refine esM_eq_bind (P := fun _ => True) ⟨rfl, fun _ _ _ => trivial⟩ fun _ s1 _ => ?_
          cases stack with
          | nil => exact esM_eq_throw
          | cons v stack' =>
              dsimp only
              have ⟨huEq, huOk⟩ := evalUnary_symbolTable_eq hext u v ffi (by simpa [OpSymsOk] using hop)
                (hst v (List.mem_cons_self ..)) hffi
              rw [huEq]
              cases hr : evalUnary u v st₂ ffi with
              | error _ => exact esM_eq_throw_bind
              | ok r =>
                  dsimp only
                  rw [esM_pure_bind, esM_pure_bind]
                  exact iho (r :: stack') bindings s1 hrest
                    (fun x hx => (List.mem_cons.mp hx).elim
                      (fun hxr => by rw [hxr]; exact huOk r (huEq.trans hr))
                      (fun hx' => hst x (List.mem_cons_of_mem _ hx'))) hb
      | binary b =>
          dsimp only
          refine esM_eq_bind (P := fun _ => True) ⟨rfl, fun _ _ _ => trivial⟩ fun _ s1 _ => ?_
          cases stack with
          | nil => exact esM_eq_throw
          | cons rhs stack0 =>
              cases stack0 with
              | nil => exact esM_eq_throw
              | cons lhs stack' =>
                  dsimp only
                  have hrhs := hst rhs (List.mem_cons_self ..)
                  have hlhs := hst lhs (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                  have hst' := fun x hx => hst x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
                  have hcont : ∀ (r : Value) (s2 : UInt64), ValueSymsOk st₁ r →
                      (evalOpsAux depth rest (r :: stack') bindings st₁ ffi maxSteps).run.run s2 =
                      (evalOpsAux depth rest (r :: stack') bindings st₂ ffi maxSteps).run.run s2 ∧
                      ∀ out s', (evalOpsAux depth rest (r :: stack') bindings st₁ ffi maxSteps).run.run s2 = (.ok out, s') →
                        ∀ v ∈ out, ValueSymsOk st₁ v :=
                    fun r s2 hr => iho (r :: stack') bindings s2 hrest
                      (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hr) (hst' x)) hb
                  have hlazyShort : ∀ (bv : Bool) (tag : String) (ps : Array UInt32),
                      let f (st : SymbolTable) : EvalM (List Value) :=
                        if ps.isEmpty = true then do
                          let r ← pure (.bool bv)
                          evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
                        else do
                          let r ← throw (.typeMismatch tag)
                          evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
                      (f st₁).run.run s1 = (f st₂).run.run s1 ∧
                      ∀ out s', (f st₁).run.run s1 = (.ok out, s') → ∀ v ∈ out, ValueSymsOk st₁ v := by
                    intro bv tag ps
                    dsimp only; split
                    · rw [esM_pure_bind, esM_pure_bind]; exact hcont (.bool bv) s1 (by simp [ValueSymsOk])
                    · exact esM_eq_throw_bind
                  have hlazyEval : ∀ (tag : String) (ps : Array UInt32) (bodyOps : Array Op),
                      ValueSymsOk st₁ (.closure ps bodyOps) →
                      let f (st : SymbolTable) : EvalM (List Value) :=
                        if (!ps.isEmpty) = true then do
                          let r ← throw (.typeMismatch tag)
                          evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
                        else do
                          let v ← applyClosureAux depth ps bodyOps #[] bindings st ffi maxSteps
                          match v with
                          | .bool b2 => do
                              let r ← pure (.bool b2)
                              evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
                          | _ => do
                              let r ← throw (.typeMismatch tag)
                              evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
                      (f st₁).run.run s1 = (f st₂).run.run s1 ∧
                      ∀ out s', (f st₁).run.run s1 = (.ok out, s') → ∀ v ∈ out, ValueSymsOk st₁ v := by
                    intro tag ps bodyOps hcl
                    dsimp only; split
                    · exact esM_eq_throw_bind
                    · refine esM_eq_bind (happly ps bodyOps #[] bindings s1
                        (by simpa [ValueSymsOk] using hcl) (by simp) hb) fun v s2 _ => ?_
                      cases v with
                      | bool b2 =>
                          dsimp only; rw [esM_pure_bind, esM_pure_bind]
                          exact hcont (.bool b2) s2 (by simp [ValueSymsOk])
                      | _ => exact esM_eq_throw_bind
                  have hquantOp : ∀ (isAll : Bool) (tag : String) (rv : Value),
                      ValueSymsOk st₁ rv →
                      let f (st : SymbolTable) : EvalM (List Value) :=
                        match rv with
                        | .closure ps bodyOps =>
                            if (ps.size != 1) = true then do
                              let r ← throw (.typeMismatch tag)
                              evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
                            else do
                              let items ← quantifierItems isAll lhs
                              let r ← evalQuantifierLoop isAll depth items ps bodyOps bindings st ffi maxSteps
                              evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
                        | _ => do
                            let r ← throw (.typeMismatch tag)
                            evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
                      (f st₁).run.run s1 = (f st₂).run.run s1 ∧
                      ∀ out s', (f st₁).run.run s1 = (.ok out, s') → ∀ v ∈ out, ValueSymsOk st₁ v := by
                    intro isAll tag rv hrv
                    dsimp only
                    cases rv
                    all_goals try exact esM_eq_throw_bind
                    rename_i ps bodyOps
                    dsimp only; split
                    · exact esM_eq_throw_bind
                    · refine esM_eq_bind (P := fun items => ∀ x ∈ items, ValueSymsOk st₁ x)
                        ⟨rfl, fun items s2 hq => quantifierItems_symsOk st₁ isAll lhs hlhs s1 s2 items hq⟩
                        fun items s2 hit =>
                          esM_eq_bind (hquant isAll items ps bodyOps bindings s2
                            (by simpa [ValueSymsOk] using hrv) hit hb) hcont
                  cases hb_eq : b with
                  | lazyAnd =>
                      cases lhs with
                      | bool bv =>
                          cases bv with
                          | false =>
                              cases rhs with
                              | closure ps _ => dsimp only; exact hlazyShort false "lazyAnd" ps
                              | _ => dsimp only; exact esM_eq_throw_bind
                          | true =>
                              cases rhs with
                              | closure ps bodyOps => dsimp only; exact hlazyEval "lazyAnd" ps bodyOps hrhs
                              | _ => dsimp only; exact esM_eq_throw_bind
                      | _ => dsimp only; exact esM_eq_throw_bind
                  | lazyOr =>
                      cases lhs with
                      | bool bv =>
                          cases bv with
                          | false =>
                              cases rhs with
                              | closure ps bodyOps => dsimp only; exact hlazyEval "lazyOr" ps bodyOps hrhs
                              | _ => dsimp only; exact esM_eq_throw_bind
                          | true =>
                              cases rhs with
                              | closure ps _ => dsimp only; exact hlazyShort true "lazyOr" ps
                              | _ => dsimp only; exact esM_eq_throw_bind
                      | _ => dsimp only; exact esM_eq_throw_bind
                  | all => dsimp only; exact hquantOp true "all" rhs hrhs
                  | any => dsimp only; exact hquantOp false "any" rhs hrhs
                  | tryOr =>
                      cases lhs
                      all_goals try exact esM_eq_throw_bind
                      rename_i ps bodyOps
                      dsimp only; split
                      · exact esM_eq_throw_bind
                      · refine esM_eq_bind (P := ValueSymsOk st₁) ?_ hcont
                        rw [esM_tryCatch_run, esM_tryCatch_run]
                        have ⟨haEq, haOk⟩ := happly ps bodyOps #[] bindings s1
                          (by simpa [ValueSymsOk] using hlhs) (by simp) hb
                        rw [haEq]
                        cases ha : (applyClosureAux depth ps bodyOps #[] bindings st₂ ffi maxSteps).run.run s1 with
                        | mk ra s2 =>
                            cases ra with
                            | ok r =>
                                refine ⟨rfl, fun out _ hout => ?_⟩
                                have h1 := Except.ok.inj (Prod.mk.inj hout).1; subst h1
                                exact haOk r s2 (haEq.trans ha)
                            | error e =>
                                cases e with
                                | tooManySteps => exact esM_eq_throw
                                | _ => exact esM_eq_pure hrhs
                  | _ =>
                      have ⟨hbEq, hbOk⟩ := evalBinarySimple_symbolTable_eq hext b lhs rhs ffi
                        (by simpa [OpSymsOk] using hop) hlhs hrhs hffi
                      rw [hb_eq] at hbEq hbOk
                      rw [hbEq]
                      cases hr : evalBinarySimple _ lhs rhs st₂ ffi with
                      | error _ => exact esM_eq_throw_bind
                      | ok r =>
                          dsimp only
                          rw [esM_pure_bind, esM_pure_bind]
                          exact hcont r s1 (hbOk r (hbEq.trans hr))

private theorem evalOpsAux_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (ffi : FfiTable) (maxSteps : Option UInt64)
    (hffi : FfiSymsOk st₁ ffi) (depth : Nat) :
    ∀ (ops : List Op) (stack : List Value) (bindings : ValueBindings) (s : UInt64),
      (∀ op ∈ ops, OpSymsOk st₁ op) →
      (∀ v ∈ stack, ValueSymsOk st₁ v) →
      (∀ p ∈ bindings.toList, ValueSymsOk st₁ p.2) →
      (evalOpsAux depth ops stack bindings st₁ ffi maxSteps).run.run s =
      (evalOpsAux depth ops stack bindings st₂ ffi maxSteps).run.run s ∧
      ∀ out s', (evalOpsAux depth ops stack bindings st₁ ffi maxSteps).run.run s = (.ok out, s') →
        ∀ v ∈ out, ValueSymsOk st₁ v := by
  induction depth with
  | zero =>
      refine (evalOps_step_symbolTable_eq hext ffi maxSteps hffi 0 ?_).2
      intro params bodyOps args bindings s _ _ _
      unfold applyClosureAux
      refine esM_eq_bind (P := fun _ => True) ⟨rfl, fun _ _ _ => trivial⟩ fun _ s1 _ => ?_
      cases bindClosureParams bindings params args with
      | error _ => exact esM_eq_throw_bind
      | ok _ => rw [esM_pure_bind]; exact esM_eq_throw
  | succ depth' ih =>
      refine (evalOps_step_symbolTable_eq hext ffi maxSteps hffi (depth' + 1) ?_).2
      intro params bodyOps args bindings s hbo ha hb
      unfold applyClosureAux
      refine esM_eq_bind (P := fun _ => True) ⟨rfl, fun _ _ _ => trivial⟩ fun _ s1 _ => ?_
      cases hbp : bindClosureParams bindings params args with
      | error _ => exact esM_eq_throw_bind
      | ok bindings' =>
          dsimp only
          rw [esM_pure_bind, esM_pure_bind]
          have hb' := bindClosureParams_symsOk st₁ bindings params args bindings' hb ha hbp
          refine esM_eq_bind (ih bodyOps.toList [] bindings' s1 hbo (by simp) hb')
            fun finalStack s2 hfs => ?_
          cases finalStack with
          | nil => exact esM_eq_throw
          | cons v rest =>
              cases rest with
              | nil =>
                  dsimp only
                  split
                  · exact esM_eq_throw
                  · exact esM_eq_pure (hfs v (List.mem_cons_self ..))
              | cons _ _ => exact esM_eq_throw

theorem evalWithSteps_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (expr : Expression) (bindings : Bindings)
    (ffi : FfiTable) (maxSteps : Option UInt64) (steps : UInt64)
    (he : ExprSymsOk st₁ expr) (hb : ∀ p ∈ bindings.toList, TermSymsOk st₁ p.2)
    (hffi : FfiSymsOk st₁ ffi) :
    Expr.evalWithSteps expr bindings st₁ ffi maxSteps steps =
    Expr.evalWithSteps expr bindings st₂ ffi maxSteps steps := by
  unfold Expr.evalWithSteps
  dsimp only
  cases Op.checkShadowingList (bindings.map (·.1)) expr.ops.toList with
  | error e => cases e <;> simp only [esM_throw_bind]
  | ok u =>
      dsimp only
      have ⟨hrbEq, hrbOk⟩ := resolveBindings_symbolTable_eq hext bindings hb
      rw [hrbEq]
      cases hrb : resolveBindings st₂ bindings with
      | error _ => simp only [esM_throw_bind]
      | ok vb =>
          dsimp only
          rw [esM_pure_bind, esM_pure_bind]
          have hvb := hrbOk vb (hrbEq.trans hrb)
          rw [esM_bind_run, esM_bind_run, (evalOpsAux_symbolTable_eq hext ffi maxSteps hffi
            (opsClosureDepth expr.ops.toList + 1) expr.ops.toList [] vb steps he (by simp) hvb).1]

/-- Expression evaluation is identical under any `SymbolTable` extension when all symbols in
    `expr`, `bindings`, and `ffi` outputs resolve in `st₁`. -/
theorem evalBoolWithSteps_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (expr : Expression) (bindings : Bindings)
    (ffi : FfiTable) (maxSteps : Option UInt64) (steps : UInt64)
    (he : ExprSymsOk st₁ expr) (hb : ∀ p ∈ bindings.toList, TermSymsOk st₁ p.2)
    (hffi : FfiSymsOk st₁ ffi) :
    Expr.evalBoolWithSteps expr bindings st₁ ffi maxSteps steps =
    Expr.evalBoolWithSteps expr bindings st₂ ffi maxSteps steps := by
  unfold Expr.evalBoolWithSteps
  rw [evalWithSteps_symbolTable_eq hext expr bindings ffi maxSteps steps he hb hffi]

/-! ### 5. World-Level Symbol-Table & Scope Invariance -/

private theorem unifyPredicate_symsOk (st : SymbolTable) (pat ground : Predicate)
    (bindings out : Bindings)
    (hg : ∀ t ∈ ground.terms.toList, TermSymsOk st t)
    (hb : ∀ p ∈ bindings.toList, TermSymsOk st p.2)
    (hu : unifyPredicate pat ground bindings = some out) :
    ∀ p ∈ out.toList, TermSymsOk st p.2 := by
  unfold unifyPredicate at hu
  split at hu
  · cases hu
  · suffices hgo : ∀ (fuel i : Nat) (acc : Bindings),
        pat.terms.size - i ≤ fuel →
        (∀ p ∈ acc.toList, TermSymsOk st p.2) →
        unifyPredicate.go pat ground i acc = some out →
        ∀ p ∈ out.toList, TermSymsOk st p.2 from
      hgo pat.terms.size 0 bindings (Nat.le_refl _) hb hu
    intro fuel; induction fuel with
    | zero =>
        intro i acc hle hacc h
        unfold unifyPredicate.go at h
        have hnot : ¬ (i < pat.terms.size) := by omega
        simp only [hnot, ↓reduceDIte, Option.some.injEq] at h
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
                  | some bound =>
                      rw [hlk] at h; dsimp only at h
                      split at h
                      · exact ih (i + 1) acc (by omega) hacc h
                      · cases h
                  | none =>
                      rw [hlk] at h; dsimp only at h
                      refine ih (i + 1) (acc.push (id, gt)) (by omega) ?_ h
                      intro p hp
                      rw [Array.toList_push, List.mem_append] at hp
                      rcases hp with hp | hp
                      · exact hacc p hp
                      · simp only [List.mem_singleton] at hp; rw [hp]
                        obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hgt
                        rw [← heq]; exact hg _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
              | integer _ | string _ | date _ | bytes _ | bool _ | set _ | null | array _ | map _ =>
                  rw [hpt] at h; dsimp only at h
                  split at h
                  · exact ih (i + 1) acc (by omega) hacc h
                  · cases h
        · simp only [hi, ↓reduceDIte, Option.some.injEq] at h
          subst h; exact hacc

private theorem instantiateHead_symsOk (st : SymbolTable) (head : Predicate) (bindings : Bindings) (f : Fact)
    (hh : ∀ t ∈ head.terms.toList, TermSymsOk st t)
    (hb : ∀ p ∈ bindings.toList, TermSymsOk st p.2)
    (hi : instantiateHead head bindings = .ok f) :
    FactSymsOk st f := by
  unfold instantiateHead at hi
  simp only [Bind.bind, Except.bind] at hi
  split at hi
  · cases hi
  · rename_i terms hm
    cases hi
    intro t ht
    rw [Array.mapM_eq_mapM_toList] at hm
    suffices hlist : ∀ (l : List Term) (out : List Term),
        (∀ x ∈ l, TermSymsOk st x) →
        l.mapM (m := Except EvalError) (fun x => match x with
          | .variable id => match lookupTermBinding bindings id with
              | some v => .ok (canonicalizeTerm v) | none => .error (.unboundVariable id)
          | _ => .ok (canonicalizeTerm x)) = .ok out →
        ∀ y ∈ out, TermSymsOk st y by
      cases hml : head.terms.toList.mapM (m := Except EvalError) _ with
      | error _ => rw [hml] at hm; cases hm
      | ok ol =>
          rw [hml] at hm; simp only [Functor.map, Except.map, Except.ok.injEq] at hm
          rw [← hm] at ht
          exact hlist head.terms.toList ol hh hml t (by simpa using ht)
    intro l; induction l with
    | nil => intro out _ h; cases h; intro _ hy; cases hy
    | cons x xs ih =>
        intro out hl h
        simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        split at h
        · cases h
        · rename_i y hx
          split at h
          · cases h
          · rename_i ys hxs
            cases h
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hzm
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
                          exact canonicalizeTerm_symsOk st p.2
                            (hb p (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf)))
              | integer _ | string _ | date _ | bytes _ | bool _ | set _ | null | array _ | map _ =>
                  cases hx; exact canonicalizeTerm_symsOk st _ (hl _ (List.mem_cons_self ..))
            · exact ih ys (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hxs z hzm

private theorem evalRuleExpressions_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (exprs : List Expression) (bindings : Bindings)
    (ffi : FfiTable) (maxSteps : Option UInt64) (s : UInt64)
    (he : ∀ e ∈ exprs, ExprSymsOk st₁ e)
    (hb : ∀ p ∈ bindings.toList, TermSymsOk st₁ p.2)
    (hffi : FfiSymsOk st₁ ffi) :
    (evalRuleExpressions exprs bindings st₁ ffi maxSteps).run.run s =
    (evalRuleExpressions exprs bindings st₂ ffi maxSteps).run.run s := by
  induction exprs generalizing s with
  | nil => rfl
  | cons e rest ih =>
      unfold evalRuleExpressions
      simp only [esM_bind_run]
      have hget : (get : WorldM UInt64).run.run s = (.ok s, s) := rfl
      have hset : ∀ s', (set s' : WorldM Unit).run.run s = (.ok (), s') := fun _ => rfl
      rw [hget]
      dsimp only
      rw [evalBoolWithSteps_symbolTable_eq hext e bindings ffi maxSteps s
        (he e (List.mem_cons_self ..)) hb hffi]
      cases Expr.evalBoolWithSteps e bindings st₂ ffi maxSteps s with
      | mk r s' =>
          simp only [hset]
          cases r with
          | error err => cases err <;> simp only [esM_throw_run]
          | ok b =>
              cases b
              · simp only [esM_pure_run]
              · exact ih s' (fun x hx => he x (List.mem_cons_of_mem _ hx))

private theorem foldBodyMatches_symbolTable_congr {α : Type} (st : SymbolTable)
    (cands : List (Predicate × List TaggedFact))
    (hcands : ∀ p ∈ cands, ∀ tf ∈ p.2, FactSymsOk st tf.fact)
    (onMatch₁ onMatch₂ : Bindings → Array Origin → α → WorldM (MatchControl α))
    (P : α → Prop)
    (hon : ∀ b o a s, (∀ p ∈ b.toList, TermSymsOk st p.2) → P a →
      (onMatch₁ b o a).run.run s = (onMatch₂ b o a).run.run s ∧
      ∀ res s', (onMatch₁ b o a).run.run s = (.ok res, s') →
        P (matchCtrlVal res)) :
    ∀ (bindings : Bindings) (origins : Array Origin) (maxSteps : Option UInt64) (acc : α) (s : UInt64),
      (∀ p ∈ bindings.toList, TermSymsOk st p.2) → P acc →
      (foldBodyMatches cands bindings origins maxSteps acc onMatch₁).run.run s =
      (foldBodyMatches cands bindings origins maxSteps acc onMatch₂).run.run s ∧
      ∀ res s', (foldBodyMatches cands bindings origins maxSteps acc onMatch₁).run.run s = (.ok res, s') →
        P (matchCtrlVal res) := by
  induction cands with
  | nil =>
      intro bindings origins maxSteps acc s hb hacc
      unfold foldBodyMatches
      exact hon bindings origins acc s hb hacc
  | cons p rest ih =>
      rcases p with ⟨pred, predCands⟩
      intro bindings origins maxSteps acc s hb hacc
      have hpCands : ∀ tf ∈ predCands, FactSymsOk st tf.fact := hcands (pred, predCands) (List.mem_cons_self ..)
      have hrestCands : ∀ q ∈ rest, ∀ tf ∈ q.2, FactSymsOk st tf.fact :=
        fun q hq => hcands q (List.mem_cons_of_mem _ hq)
      unfold foldBodyMatches
      suffices htry : ∀ (cs : List TaggedFact) (cur : α) (sc : UInt64),
          (∀ tf ∈ cs, FactSymsOk st tf.fact) → P cur →
          (foldBodyMatches.tryCands bindings origins maxSteps onMatch₁ pred rest cs cur).run.run sc =
          (foldBodyMatches.tryCands bindings origins maxSteps onMatch₂ pred rest cs cur).run.run sc ∧
          ∀ res s', (foldBodyMatches.tryCands bindings origins maxSteps onMatch₁ pred rest cs cur).run.run sc = (.ok res, s') →
            P (matchCtrlVal res) from
        htry predCands acc s hpCands hacc
      intro cs; induction cs with
      | nil =>
          intro cur sc _ hcur
          unfold foldBodyMatches.tryCands
          refine ⟨rfl, fun res _ h => ?_⟩
          simp only [esM_pure_run] at h
          have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact hcur
      | cons tf more iht =>
          intro cur sc hcs hcur
          unfold foldBodyMatches.tryCands
          simp only [esM_bind_run]
          cases htick : (tickWorldStep maxSteps).run.run sc with
          | mk rt s1 =>
              cases rt with
              | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
              | ok _ =>
                  cases hu : unifyPredicate pred tf.fact.predicate bindings with
                  | none =>
                      exact iht cur s1 (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hcur
                  | some bindings' =>
                      have hb' := unifyPredicate_symsOk st pred tf.fact.predicate bindings bindings'
                        (hcs tf (List.mem_cons_self ..)) hb hu
                      simp only [esM_bind_run]
                      have ⟨hrEq, hrOk⟩ := ih hrestCands bindings' (unionOrigins origins tf.origins)
                        maxSteps cur s1 hb' hcur
                      rw [hrEq]
                      cases hf : (foldBodyMatches rest bindings' (unionOrigins origins tf.origins)
                          maxSteps cur onMatch₂).run.run s1 with
                      | mk rf s2 =>
                          cases rf with
                          | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
                          | ok ctrl =>
                              have hok := hrOk ctrl s2 (hrEq.trans hf)
                              cases ctrl with
                              | stop final =>
                                  refine ⟨rfl, fun res _ h => ?_⟩
                                  simp only [esM_pure_run] at h
                                  have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact hok
                              | cont next =>
                                  exact iht next s2 (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hok

private theorem computeCandidates_symsOk (st : SymbolTable) (w : World) (body : Array Predicate)
    (trusted : TrustedOrigins) (hw : WorldSymsOk st w) :
    ∀ p ∈ computeCandidates w.facts body trusted, ∀ tf ∈ p.2, FactSymsOk st tf.fact := by
  intro p hp tf htf
  unfold computeCandidates at hp
  rw [List.mem_map] at hp
  rcases hp with ⟨pred, _, rfl⟩
  exact hw tf (List.mem_filter.mp htf).1

private theorem runSingleRule_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (limits : RunLimits) (ffi : FfiTable) (pending : Array TaggedFact) (s : UInt64)
    (hw : WorldSymsOk st₁ w) (hsr : RuleSymsOk st₁ sr.rule) (hffi : FfiSymsOk st₁ ffi)
    (hp : ∀ tf ∈ pending.toList, FactSymsOk st₁ tf.fact) :
    (w.runSingleRule sr trusted st₁ limits ffi pending).run.run s =
    (w.runSingleRule sr trusted st₂ limits ffi pending).run.run s ∧
    ∀ out s', (w.runSingleRule sr trusted st₁ limits ffi pending).run.run s = (.ok out, s') →
      ∀ tf ∈ out.toList, FactSymsOk st₁ tf.fact := by
  unfold World.runSingleRule
  dsimp only
  refine esM_eq_bind (P := fun (ctrl : MatchControl (Array TaggedFact)) =>
      (fun (acc : Array TaggedFact) => ∀ tf ∈ acc.toList, FactSymsOk st₁ tf.fact) (matchCtrlVal ctrl)) ?_
    fun ctrl s1 hctrl => by cases ctrl <;> exact esM_eq_pure hctrl
  apply foldBodyMatches_symbolTable_congr st₁
      (computeCandidates w.facts sr.rule.body trusted)
      (computeCandidates_symsOk st₁ w sr.rule.body trusted hw)
      _ _ (fun (acc : Array TaggedFact) => ∀ tf ∈ acc.toList, FactSymsOk st₁ tf.fact)
  · intro b o a sc hb ha
    refine esM_eq_bind (P := fun _ => True)
      ⟨evalRuleExpressions_symbolTable_eq hext sr.rule.expressions.toList b ffi limits.maxSteps sc hsr.2 hb hffi,
        fun _ _ _ => trivial⟩ fun ok s1 _ => ?_
    cases ok
    · simp only [Bool.not_false, ↓reduceIte]
      refine ⟨trivial, fun res _ h => ?_⟩
      rw [esM_pure_run] at h
      have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact ha
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun res _ h => ?_⟩
      cases hi : instantiateHead sr.rule.head b with
      | error _ => rw [hi] at h; dsimp only at h; rw [esM_throw_bind] at h; cases h
      | ok hf =>
          have hfh := instantiateHead_symsOk st₁ sr.rule.head b hf hsr.1 hb hi
          rw [hi] at h; dsimp only at h; rw [esM_pure_bind] at h
          split at h
          · rw [esM_pure_run] at h
            have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact ha
          · split at h
            · rw [esM_throw_run] at h; cases h
            · rw [esM_pure_run] at h
              have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1
              intro tf htf
              dsimp only [matchCtrlVal] at htf
              rw [Array.toList_push, List.mem_append] at htf
              rcases htf with htf | htf
              · exact ha tf htf
              · simp only [List.mem_singleton] at htf; rw [htf]; exact hfh
  · simp
  · exact hp

private theorem list_foldlM_esM_eq {ε α β : Type} {P : α → Prop}
    (f₁ f₂ : α → β → ExceptT ε (StateM UInt64) α) (xs : List β)
    (hstep : ∀ x ∈ xs, ∀ a s, P a →
      (f₁ a x).run.run s = (f₂ a x).run.run s ∧
      ∀ a' s', (f₁ a x).run.run s = (.ok a', s') → P a')
    (init : α) (s : UInt64) (hinit : P init) :
    (xs.foldlM f₁ init).run.run s = (xs.foldlM f₂ init).run.run s ∧
    ∀ out s', (xs.foldlM f₁ init).run.run s = (.ok out, s') → P out := by
  induction xs generalizing init s with
  | nil =>
      refine ⟨rfl, fun out _ h => ?_⟩
      simp only [List.foldlM_nil, esM_pure_run] at h
      have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact hinit
  | cons x rest ih =>
      simp only [List.foldlM_cons]
      exact esM_eq_bind (hstep x (List.mem_cons_self ..) init s hinit) fun mid s1 hmid =>
        ih (fun y hy => hstep y (List.mem_cons_of_mem _ hy)) mid s1 hmid

private theorem list_foldlM_except_ok_congr {ε α β : Type} {Inv : α → Prop}
    (f₁ f₂ : α → β → Except ε α) (xs : List β)
    (hstep : ∀ x ∈ xs, ∀ a a', Inv a → f₂ a x = .ok a' → f₁ a x = .ok a' ∧ Inv a')
    (init out : α) (hinit : Inv init) (h2 : xs.foldlM f₂ init = .ok out) :
    xs.foldlM f₁ init = .ok out := by
  induction xs generalizing init with
  | nil => exact h2
  | cons x rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at h2 ⊢
      cases hx : f₂ init x with
      | error _ => rw [hx] at h2; cases h2
      | ok mid =>
          rw [hx] at h2
          obtain ⟨hx1, hmid⟩ := hstep x (List.mem_cons_self ..) init mid hinit hx
          rw [hx1]
          exact ih (fun y hy => hstep y (List.mem_cons_of_mem _ hy)) mid hmid h2

private theorem foldlM_runSingleRule_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (cur : World) (limits : RunLimits) (ffi : FfiTable)
    (hcur : WorldSymsOk st₁ cur) (hffi : FfiSymsOk st₁ ffi)
    (l : List (ScopedRule × TrustedOrigins)) (pend : Array TaggedFact) (sc : UInt64)
    (hl : ∀ p ∈ l, RuleSymsOk st₁ p.1.rule)
    (hp : ∀ tf ∈ pend.toList, FactSymsOk st₁ tf.fact) :
    (l.foldlM (init := pend) fun a (sr, tr) => cur.runSingleRule sr tr st₁ limits ffi a).run.run sc =
    (l.foldlM (init := pend) fun a (sr, tr) => cur.runSingleRule sr tr st₂ limits ffi a).run.run sc ∧
    ∀ out s', (l.foldlM (init := pend) fun a (sr, tr) => cur.runSingleRule sr tr st₁ limits ffi a).run.run sc = (.ok out, s') →
      ∀ tf ∈ out.toList, FactSymsOk st₁ tf.fact :=
  list_foldlM_esM_eq (P := fun acc => ∀ tf ∈ acc.toList, FactSymsOk st₁ tf.fact)
    (fun a (sr, tr) => cur.runSingleRule sr tr st₁ limits ffi a)
    (fun a (sr, tr) => cur.runSingleRule sr tr st₂ limits ffi a) l
    (fun p hp' a s ha => runSingleRule_symbolTable_eq hext cur p.1 p.2 limits ffi a s hcur (hl p hp') hffi ha)
    pend sc hp

private theorem runRules_iterate_symbolTable_ok {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (limits : RunLimits) (ffi : FfiTable)
    (rr : Array (ScopedRule × TrustedOrigins))
    (hrr : ∀ p ∈ rr.toList, RuleSymsOk st₁ p.1.rule) (hffi : FfiSymsOk st₁ ffi)
    (fuel : Nat) (cur w' : World) (hcur : WorldSymsOk st₁ cur)
    (h2 : World.runRules.iterate st₂ limits ffi rr fuel cur = .ok w') :
    World.runRules.iterate st₁ limits ffi rr fuel cur = .ok w' ∧ WorldSymsOk st₁ w' := by
  induction fuel generalizing cur with
  | zero => simp [World.runRules.iterate] at h2
  | succ fuel' ih =>
      rw [World.runRules.iterate.eq_2] at h2 ⊢
      dsimp only at h2 ⊢
      have ⟨hfoldEq, hfoldOk⟩ := foldlM_runSingleRule_symbolTable_eq hext cur limits ffi hcur hffi
        rr.toList #[] cur.steps hrr (by simp)
      rw [← Array.foldlM_toList] at h2 ⊢
      cases hf : (rr.toList.foldlM (init := #[]) fun a (sr, tr) => cur.runSingleRule sr tr st₂ limits ffi a).run.run cur.steps with
      | mk rf sf =>
          rw [hf] at h2
          rw [hfoldEq.trans hf]
          cases rf with
          | error _ => cases h2
          | ok newFacts =>
              have hnew := hfoldOk newFacts sf (hfoldEq.trans hf)
              have hnextOk : WorldSymsOk st₁ { facts := cur.facts ++ newFacts, iterations := cur.iterations + 1, steps := sf } := by
                intro tf htf; rw [Array.toList_append, List.mem_append] at htf
                exact htf.elim (hcur tf) (hnew tf)
              dsimp only at h2 ⊢
              by_cases hne : newFacts.isEmpty = true
              · simp only [hne, ↓reduceIte, Except.ok.injEq] at h2 ⊢
                subst h2; exact ⟨rfl, hnextOk⟩
              · simp only [hne] at h2 ⊢
                exact ih _ hnextOk h2

private theorem runRules_symbolTable_ok_of_resolve {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (rules : Array ScopedRule)
    (extKeys₁ extKeys₂ : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hrules : ∀ sr ∈ rules.toList,
      resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st₁.publicKeys extKeys₁ =
      resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st₂.publicKeys extKeys₂ ∧
      RuleSymsOk st₁ sr.rule)
    (hffi : FfiSymsOk st₁ ffi)
    {w' : World} (hrun2 : w.runRules rules st₂ extKeys₂ limits ffi = .ok w') :
    w.runRules rules st₁ extKeys₁ limits ffi = .ok w' ∧ WorldSymsOk st₁ w' := by
  unfold World.runRules at hrun2 ⊢
  by_cases hmax : w.facts.size > limits.maxFacts.toNat
  · simp [hmax, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hrun2
  · simp only [hmax, ↓reduceIte] at hrun2 ⊢
    by_cases hempty : rules.isEmpty
    · simp only [hempty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hrun2 ⊢
      subst hrun2; exact ⟨rfl, hw⟩
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hrun2 ⊢
      have hmap :
          (rules.map fun sr => (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st₁.publicKeys extKeys₁)) =
          (rules.map fun sr => (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st₂.publicKeys extKeys₂)) := by
        apply Array.ext'
        simp only [Array.toList_map]
        apply List.map_congr_left
        intro sr hsr
        rw [(hrules sr hsr).1]
      rw [hmap]
      have hrr : ∀ p ∈ (rules.map fun sr => (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st₂.publicKeys extKeys₂)).toList,
          RuleSymsOk st₁ p.1.rule := by
        intro p hp; rw [Array.toList_map, List.mem_map] at hp
        rcases hp with ⟨sr, hsr, rfl⟩; exact (hrules sr hsr).2
      exact runRules_iterate_symbolTable_ok hext limits ffi _ hrr hffi _ w w' hw hrun2

theorem runRules_symbolTable_ok {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (rules : Array ScopedRule)
    (extKeys₁ extKeys₂ : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hrules : ∀ sr ∈ rules.toList,
      (sr.origin = .authorizer ∨ sr.origin = .block 0) ∧
      AllAuthorityScopes sr.rule.scopes ∧ AllAuthorityScopes sr.blockScopes ∧
      RuleSymsOk st₁ sr.rule)
    (hffi : FfiSymsOk st₁ ffi)
    {w' : World} (hrun2 : w.runRules rules st₂ extKeys₂ limits ffi = .ok w') :
    w.runRules rules st₁ extKeys₁ limits ffi = .ok w' ∧ WorldSymsOk st₁ w' :=
  runRules_symbolTable_ok_of_resolve hext w rules extKeys₁ extKeys₂ limits ffi hw
    (fun sr hsr => by
      obtain ⟨horig, hrs, hbs, hsyms⟩ := hrules sr hsr
      exact ⟨(resolveTrustedOrigins_of_allAuthorityScopes sr.origin sr.rule.scopes sr.blockScopes
                st₁.publicKeys extKeys₁ horig hrs hbs).trans
             (resolveTrustedOrigins_of_allAuthorityScopes sr.origin sr.rule.scopes sr.blockScopes
                st₂.publicKeys extKeys₂ horig hrs hbs).symm,
             hsyms⟩)
    hffi hrun2

private theorem matchQuery_fold_symbolTable_eq {α : Type} {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (q : Rule) (trusted : TrustedOrigins)
    (limits : RunLimits) (ffi : FfiTable) (init : α) (onEval : Bool → WorldM (MatchControl α))
    (post : MatchControl α → WorldM Bool) (s : UInt64)
    (hw : WorldSymsOk st₁ w) (hq : RuleSymsOk st₁ q) (hffi : FfiSymsOk st₁ ffi) :
    ((do
        let ctrl ← foldBodyMatches (computeCandidates w.facts q.body trusted) #[] #[]
          limits.maxSteps init (fun b _ _ => do
            let ok ← evalRuleExpressions q.expressions.toList b st₁ ffi limits.maxSteps
            onEval ok)
        post ctrl).run.run s) =
    ((do
        let ctrl ← foldBodyMatches (computeCandidates w.facts q.body trusted) #[] #[]
          limits.maxSteps init (fun b _ _ => do
            let ok ← evalRuleExpressions q.expressions.toList b st₂ ffi limits.maxSteps
            onEval ok)
        post ctrl).run.run s) := by
  have hEq := (foldBodyMatches_symbolTable_congr st₁ (computeCandidates w.facts q.body trusted)
    (computeCandidates_symsOk st₁ w q.body trusted hw)
    (fun b _ _ => do let ok ← evalRuleExpressions q.expressions.toList b st₁ ffi limits.maxSteps; onEval ok)
    (fun b _ _ => do let ok ← evalRuleExpressions q.expressions.toList b st₂ ffi limits.maxSteps; onEval ok)
    (fun _ => True)
    (fun b _ _ sc hb _ => by
      simp only [esM_bind_run]
      rw [evalRuleExpressions_symbolTable_eq hext q.expressions.toList b ffi limits.maxSteps sc hq.2 hb hffi]
      exact ⟨rfl, fun res _ _ => by cases res <;> trivial⟩)
    #[] #[] limits.maxSteps init s (by simp) trivial).1
  rw [esM_bind_run, esM_bind_run, hEq]

private theorem matchQueryOne_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (q : Rule) (trusted : TrustedOrigins)
    (limits : RunLimits) (ffi : FfiTable) (s : UInt64)
    (hw : WorldSymsOk st₁ w) (hq : RuleSymsOk st₁ q) (hffi : FfiSymsOk st₁ ffi) :
    (w.matchQueryOne q trusted st₁ limits ffi).run.run s =
    (w.matchQueryOne q trusted st₂ limits ffi).run.run s := by
  unfold World.matchQueryOne; dsimp only
  exact matchQuery_fold_symbolTable_eq hext w q trusted limits ffi false
    (fun ok => if ok then pure (.stop true) else pure (.cont false))
    (fun | .stop b => pure b | .cont b => pure b) s hw hq hffi

private theorem matchQueryAll_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (q : Rule) (trusted : TrustedOrigins)
    (limits : RunLimits) (ffi : FfiTable) (s : UInt64)
    (hw : WorldSymsOk st₁ w) (hq : RuleSymsOk st₁ q) (hffi : FfiSymsOk st₁ ffi) :
    (w.matchQueryAll q trusted st₁ limits ffi).run.run s =
    (w.matchQueryAll q trusted st₂ limits ffi).run.run s := by
  unfold World.matchQueryAll; dsimp only
  exact matchQuery_fold_symbolTable_eq hext w q trusted limits ffi (false, true)
    (fun ok => if ok then pure (.cont (true, true)) else pure (.stop (true, false)))
    (fun | .stop (saw, ok) => pure (saw && ok) | .cont (saw, ok) => pure (saw && ok)) s hw hq hffi

private theorem matchAnyQuery_symbolTable_eq_of_resolve {st₁ st₂ : SymbolTable}
    (origin : Origin) (blockScopes : Array Scope)
    (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (m₁ m₂ : Rule → TrustedOrigins → WorldM Bool) (qs : List Rule) (s : UInt64)
    (hqs : ∀ q ∈ qs,
      resolveTrustedOrigins origin q.scopes blockScopes st₁.publicKeys extKeys₁ =
      resolveTrustedOrigins origin q.scopes blockScopes st₂.publicKeys extKeys₂ ∧
      ∀ sc,
        (m₁ q (resolveTrustedOrigins origin q.scopes blockScopes st₂.publicKeys extKeys₂)).run.run sc =
        (m₂ q (resolveTrustedOrigins origin q.scopes blockScopes st₂.publicKeys extKeys₂)).run.run sc) :
    (World.matchAnyQuery origin blockScopes st₁.publicKeys extKeys₁ m₁ qs).run.run s =
    (World.matchAnyQuery origin blockScopes st₂.publicKeys extKeys₂ m₂ qs).run.run s := by
  induction qs generalizing s with
  | nil => rfl
  | cons q rest ih =>
      unfold World.matchAnyQuery
      have ⟨htrEq, hm0⟩ := hqs q (List.mem_cons_self ..)
      rw [htrEq]
      simp only [esM_bind_run, hm0 s]
      cases (m₂ q (resolveTrustedOrigins origin q.scopes blockScopes st₂.publicKeys extKeys₂)).run.run s with
      | mk r s' =>
          cases r with
          | error _ => rfl
          | ok b =>
              cases b
              · exact ih s' (fun x hx => hqs x (List.mem_cons_of_mem _ hx))
              · simp only [↓reduceIte]

private theorem evalCheck_facts_eq (w nw : World) (sc : ScopedCheck) (st : SymbolTable)
    (extKeys : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable) (p : Bool)
    (hc : w.evalCheck sc st extKeys limits ffi = .ok (nw, p)) :
    nw.facts = w.facts := by
  unfold World.evalCheck at hc; dsimp only at hc
  split at hc
  · cases hc
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hc; rw [← hc.1]

private theorem evalChecks_facts_eq (w w' : World) (checks : Array ScopedCheck)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable) (failed : Array (Origin × Nat))
    (hchk : w.evalChecks checks st extKeys limits ffi = .ok (w', failed)) :
    w'.facts = w.facts := by
  unfold World.evalChecks at hchk
  rw [← Array.foldlM_toList] at hchk
  exact list_foldlM_except_unary _
    (fun a b : World × Array (Origin × Nat) => b.1.facts = a.1.facts) (fun _ => True)
    (fun _ _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ => trivial)
    checks.toList
    (fun sc _ acc out _ hstep => by
      simp only [Bind.bind, Except.bind] at hstep
      cases hc : acc.1.evalCheck sc st extKeys limits ffi with
      | error _ => rw [hc] at hstep; cases hstep
      | ok res =>
          rw [hc] at hstep; cases hstep
          exact evalCheck_facts_eq acc.1 res.1 sc st extKeys limits ffi res.2 hc)
    (w, #[]) (w', failed) trivial hchk

private theorem evalCheck_symbolTable_ok_of_resolve {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (cw : World) (sc : ScopedCheck)
    (extKeys₁ extKeys₂ : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hcw : WorldSymsOk st₁ cw)
    (hresolve : ∀ q ∈ sc.check.queries.toList,
      resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st₁.publicKeys extKeys₁ =
      resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st₂.publicKeys extKeys₂)
    (hcs : CheckSymsOk st₁ sc.check) (hffi : FfiSymsOk st₁ ffi)
    {out : World × Bool} (hc2 : cw.evalCheck sc st₂ extKeys₂ limits ffi = .ok out) :
    cw.evalCheck sc st₁ extKeys₁ limits ffi = .ok out := by
  have hrun : ∀ (m₁ m₂ : Rule → TrustedOrigins → WorldM Bool),
      (∀ q ∈ sc.check.queries.toList, ∀ t s, (m₁ q t).run.run s = (m₂ q t).run.run s) →
      (World.matchAnyQuery sc.origin sc.blockScopes st₁.publicKeys extKeys₁ m₁ sc.check.queries.toList).run.run cw.steps =
      (World.matchAnyQuery sc.origin sc.blockScopes st₂.publicKeys extKeys₂ m₂ sc.check.queries.toList).run.run cw.steps :=
    fun m₁ m₂ hm =>
      matchAnyQuery_symbolTable_eq_of_resolve (st₁ := st₁) (st₂ := st₂)
        sc.origin sc.blockScopes extKeys₁ extKeys₂ m₁ m₂ sc.check.queries.toList cw.steps
        (fun q hq => ⟨hresolve q hq, fun s => hm q hq _ s⟩)
  unfold World.evalCheck at hc2 ⊢; dsimp only at hc2 ⊢
  cases hk : sc.check.kind with
  | one =>
      simp only [hk] at hc2 ⊢
      rw [hrun _ _ (fun q hq t s => matchQueryOne_symbolTable_eq hext cw q t limits ffi s hcw (hcs q hq) hffi)]
      exact hc2
  | all =>
      simp only [hk] at hc2 ⊢
      rw [hrun _ _ (fun q hq t s => matchQueryAll_symbolTable_eq hext cw q t limits ffi s hcw (hcs q hq) hffi)]
      exact hc2
  | reject =>
      simp only [hk, esM_map_run] at hc2 ⊢
      rw [hrun _ _ (fun q hq t s => matchQueryOne_symbolTable_eq hext cw q t limits ffi s hcw (hcs q hq) hffi)]
      exact hc2

private theorem evalChecks_symbolTable_ok_of_resolve {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (checks : Array ScopedCheck)
    (extKeys₁ extKeys₂ : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hchecks : ∀ sc ∈ checks.toList,
      (∀ q ∈ sc.check.queries.toList,
        resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st₁.publicKeys extKeys₁ =
        resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st₂.publicKeys extKeys₂) ∧
      CheckSymsOk st₁ sc.check)
    (hffi : FfiSymsOk st₁ ffi)
    {res : World × Array (Origin × Nat)}
    (hchk2 : w.evalChecks checks st₂ extKeys₂ limits ffi = .ok res) :
    w.evalChecks checks st₁ extKeys₁ limits ffi = .ok res := by
  unfold World.evalChecks at hchk2 ⊢
  rw [← Array.foldlM_toList] at hchk2 ⊢
  exact list_foldlM_except_ok_congr (Inv := fun acc => WorldSymsOk st₁ acc.1)
    (fun (curW, failed) sc => do
      let (nextW, passed) ← curW.evalCheck sc st₁ extKeys₁ limits ffi
      let failed' := if passed then failed else failed.push (sc.origin, sc.checkIndex)
      .ok (nextW, failed'))
    (fun (curW, failed) sc => do
      let (nextW, passed) ← curW.evalCheck sc st₂ extKeys₂ limits ffi
      let failed' := if passed then failed else failed.push (sc.origin, sc.checkIndex)
      .ok (nextW, failed'))
    checks.toList
    (fun sc hsc acc acc' hacc h2 => by
      dsimp only [Bind.bind, Except.bind] at h2 ⊢
      cases hc : acc.1.evalCheck sc st₂ extKeys₂ limits ffi with
      | error _ => rw [hc] at h2; cases h2
      | ok mid =>
          rw [hc] at h2
          simp only [Except.ok.injEq] at h2; subst h2
          obtain ⟨hres, hcs⟩ := hchecks sc hsc
          rw [evalCheck_symbolTable_ok_of_resolve hext acc.1 sc extKeys₁ extKeys₂ limits ffi hacc hres hcs hffi hc]
          have hfeq := evalCheck_facts_eq acc.1 mid.1 sc st₂ extKeys₂ limits ffi mid.2 hc
          exact ⟨rfl, fun tf htf => hacc tf (hfeq ▸ htf)⟩)
    (w, #[]) res hw hchk2

theorem evalChecks_symbolTable_ok {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (checks : Array ScopedCheck)
    (extKeys₁ extKeys₂ : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hchecks : ∀ sc ∈ checks.toList,
      (sc.origin = .authorizer ∨ sc.origin = .block 0) ∧
      AllAuthorityScopes sc.blockScopes ∧
      (∀ q ∈ sc.check.queries.toList, AllAuthorityScopes q.scopes) ∧
      CheckSymsOk st₁ sc.check)
    (hffi : FfiSymsOk st₁ ffi)
    {res : World × Array (Origin × Nat)}
    (hchk2 : w.evalChecks checks st₂ extKeys₂ limits ffi = .ok res) :
    w.evalChecks checks st₁ extKeys₁ limits ffi = .ok res :=
  evalChecks_symbolTable_ok_of_resolve hext w checks extKeys₁ extKeys₂ limits ffi hw
    (fun sc hsc => by
      obtain ⟨horig, hbs, hqs, hcs⟩ := hchecks sc hsc
      exact ⟨fun q hq =>
        (resolveTrustedOrigins_of_allAuthorityScopes sc.origin q.scopes sc.blockScopes
          st₁.publicKeys extKeys₁ horig (hqs q hq) hbs).trans
        (resolveTrustedOrigins_of_allAuthorityScopes sc.origin q.scopes sc.blockScopes
          st₂.publicKeys extKeys₂ horig (hqs q hq) hbs).symm,
        hcs⟩)
    hffi hchk2

private theorem evalPolicies_symbolTable_ok_of_resolve {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (policies : Array Policy)
    (authorizerScopes : Array Scope)
    (extKeys₁ extKeys₂ : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hpols : ∀ pol ∈ policies.toList,
      (∀ q ∈ pol.queries.toList,
        resolveTrustedOrigins .authorizer q.scopes authorizerScopes st₁.publicKeys extKeys₁ =
        resolveTrustedOrigins .authorizer q.scopes authorizerScopes st₂.publicKeys extKeys₂) ∧
      PolicySymsOk st₁ pol)
    (hffi : FfiSymsOk st₁ ffi)
    {res : World × PolicyOutcome}
    (hpol2 : w.evalPolicies policies st₂ authorizerScopes extKeys₂ limits ffi = .ok res) :
    w.evalPolicies policies st₁ authorizerScopes extKeys₁ limits ffi = .ok res := by
  unfold World.evalPolicies at hpol2 ⊢; dsimp only at hpol2 ⊢
  suffices hloop : ∀ (idx : Nat) (ps : List Policy) (s : UInt64),
      (∀ pol ∈ ps,
        (∀ q ∈ pol.queries.toList,
          resolveTrustedOrigins .authorizer q.scopes authorizerScopes st₁.publicKeys extKeys₁ =
          resolveTrustedOrigins .authorizer q.scopes authorizerScopes st₂.publicKeys extKeys₂) ∧
        PolicySymsOk st₁ pol) →
      (World.evalPolicies.loop w st₁ authorizerScopes extKeys₁ limits ffi idx ps).run.run s =
      (World.evalPolicies.loop w st₂ authorizerScopes extKeys₂ limits ffi idx ps).run.run s by
    rw [hloop 0 policies.toList w.steps hpols]; exact hpol2
  intro idx ps; induction ps generalizing idx with
  | nil => intro s _; rfl
  | cons pol rest ih =>
      intro s hps
      unfold World.evalPolicies.loop
      simp only [esM_bind_run]
      obtain ⟨hres, hpsyms⟩ := hps pol (List.mem_cons_self ..)
      rw [matchAnyQuery_symbolTable_eq_of_resolve (st₁ := st₁) (st₂ := st₂) .authorizer authorizerScopes extKeys₁ extKeys₂
        (fun q t => w.matchQueryOne q t st₁ limits ffi) (fun q t => w.matchQueryOne q t st₂ limits ffi)
        pol.queries.toList s
        (fun q hq => ⟨hres q hq,
          fun sc => matchQueryOne_symbolTable_eq hext w q _ limits ffi sc hw (hpsyms q hq) hffi⟩)]
      cases (World.matchAnyQuery .authorizer authorizerScopes st₂.publicKeys extKeys₂
          (fun q t => w.matchQueryOne q t st₂ limits ffi) pol.queries.toList).run.run s with
      | mk r s' =>
          cases r with
          | error _ => rfl
          | ok matched =>
              cases matched
              · exact ih (idx + 1) s' (fun p hp => hps p (List.mem_cons_of_mem _ hp))
              · cases pol.kind <;> simp only [↓reduceIte]

theorem evalPolicies_symbolTable_ok {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World) (policies : Array Policy)
    (authorizerScopes : Array Scope)
    (extKeys₁ extKeys₂ : Array (Option PublicKey)) (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hauthScopes : AllAuthorityScopes authorizerScopes)
    (hpols : ∀ pol ∈ policies.toList,
      (∀ q ∈ pol.queries.toList, AllAuthorityScopes q.scopes) ∧ PolicySymsOk st₁ pol)
    (hffi : FfiSymsOk st₁ ffi)
    {res : World × PolicyOutcome}
    (hpol2 : w.evalPolicies policies st₂ authorizerScopes extKeys₂ limits ffi = .ok res) :
    w.evalPolicies policies st₁ authorizerScopes extKeys₁ limits ffi = .ok res :=
  evalPolicies_symbolTable_ok_of_resolve hext w policies authorizerScopes extKeys₁ extKeys₂ limits ffi hw
    (fun pol hpol => by
      obtain ⟨hqs, hpsyms⟩ := hpols pol hpol
      exact ⟨fun q hq =>
        (resolveTrustedOrigins_of_allAuthorityScopes .authorizer q.scopes authorizerScopes
          st₁.publicKeys extKeys₁ (.inl rfl) (hqs q hq) hauthScopes).trans
        (resolveTrustedOrigins_of_allAuthorityScopes .authorizer q.scopes authorizerScopes
          st₂.publicKeys extKeys₂ (.inl rfl) (hqs q hq) hauthScopes).symm,
        hpsyms⟩)
    hffi hpol2

private theorem authorizesScoped_symbolTable_eq_of_resolve {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World)
    (rules : Array ScopedRule) (checks : Array ScopedCheck) (policies : Array Policy)
    (authorizerScopes : Array Scope) (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable) (idx : Nat)
    (hw : WorldSymsOk st₁ w)
    (hrules : ∀ sr ∈ rules.toList,
      resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st₁.publicKeys extKeys₁ =
      resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st₂.publicKeys extKeys₂ ∧
      RuleSymsOk st₁ sr.rule)
    (hchecks : ∀ sc ∈ checks.toList,
      (∀ q ∈ sc.check.queries.toList,
        resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st₁.publicKeys extKeys₁ =
        resolveTrustedOrigins sc.origin q.scopes sc.blockScopes st₂.publicKeys extKeys₂) ∧
      CheckSymsOk st₁ sc.check)
    (hpols : ∀ pol ∈ policies.toList,
      (∀ q ∈ pol.queries.toList,
        resolveTrustedOrigins .authorizer q.scopes authorizerScopes st₁.publicKeys extKeys₁ =
        resolveTrustedOrigins .authorizer q.scopes authorizerScopes st₂.publicKeys extKeys₂) ∧
      PolicySymsOk st₁ pol)
    (hffi : FfiSymsOk st₁ ffi) :
    AuthorizesScoped w rules checks policies st₂ authorizerScopes extKeys₂ limits ffi idx →
    AuthorizesScoped w rules checks policies st₁ authorizerScopes extKeys₁ limits ffi idx := by
  rintro ⟨w1, w2, w3, hrun, hchk, hpol⟩
  obtain ⟨hrun1, hw1⟩ := runRules_symbolTable_ok_of_resolve hext w rules extKeys₁ extKeys₂ limits ffi hw hrules hffi hrun
  have hchk1 := evalChecks_symbolTable_ok_of_resolve hext w1 checks extKeys₁ extKeys₂ limits ffi hw1 hchecks hffi hchk
  have hfeq := evalChecks_facts_eq w1 w2 checks st₁ extKeys₁ limits ffi #[] hchk1
  have hw2 : WorldSymsOk st₁ w2 := fun tf htf => hw1 tf (hfeq ▸ htf)
  have hpol1 := evalPolicies_symbolTable_ok_of_resolve hext w2 policies authorizerScopes extKeys₁ extKeys₂ limits ffi hw2 hpols hffi hpol
  exact ⟨w1, w2, w3, hrun1, hchk1, hpol1⟩

/-- Full `AuthorizesScoped` invariance under append-only `SymbolTable` extension and extra
    third-party external keys, for authority-scoped, symbol-closed programs. -/
theorem authorizesScoped_symbolTable_eq {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtends st₁ st₂) (w : World)
    (rules : Array ScopedRule) (checks : Array ScopedCheck) (policies : Array Policy)
    (authorizerScopes : Array Scope) (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable) (idx : Nat)
    (hw : WorldSymsOk st₁ w)
    (hauthScopes : AllAuthorityScopes authorizerScopes)
    (hrules : ∀ sr ∈ rules.toList,
      (sr.origin = .authorizer ∨ sr.origin = .block 0) ∧
      AllAuthorityScopes sr.rule.scopes ∧ AllAuthorityScopes sr.blockScopes ∧
      RuleSymsOk st₁ sr.rule)
    (hchecks : ∀ sc ∈ checks.toList,
      (sc.origin = .authorizer ∨ sc.origin = .block 0) ∧
      AllAuthorityScopes sc.blockScopes ∧
      (∀ q ∈ sc.check.queries.toList, AllAuthorityScopes q.scopes) ∧
      CheckSymsOk st₁ sc.check)
    (hpols : ∀ pol ∈ policies.toList,
      (∀ q ∈ pol.queries.toList, AllAuthorityScopes q.scopes) ∧ PolicySymsOk st₁ pol)
    (hffi : FfiSymsOk st₁ ffi) :
    AuthorizesScoped w rules checks policies st₂ authorizerScopes extKeys₂ limits ffi idx →
    AuthorizesScoped w rules checks policies st₁ authorizerScopes extKeys₁ limits ffi idx :=
  authorizesScoped_symbolTable_eq_of_resolve hext w rules checks policies authorizerScopes
    extKeys₁ extKeys₂ limits ffi idx hw
    (fun sr hsr => by
      obtain ⟨horig, hrs, hbs, hsyms⟩ := hrules sr hsr
      exact ⟨(resolveTrustedOrigins_of_allAuthorityScopes sr.origin sr.rule.scopes sr.blockScopes
                st₁.publicKeys extKeys₁ horig hrs hbs).trans
             (resolveTrustedOrigins_of_allAuthorityScopes sr.origin sr.rule.scopes sr.blockScopes
                st₂.publicKeys extKeys₂ horig hrs hbs).symm, hsyms⟩)
    (fun sc hsc => by
      obtain ⟨horig, hbs, hqs, hcs⟩ := hchecks sc hsc
      exact ⟨fun q hq =>
        (resolveTrustedOrigins_of_allAuthorityScopes sc.origin q.scopes sc.blockScopes
          st₁.publicKeys extKeys₁ horig (hqs q hq) hbs).trans
        (resolveTrustedOrigins_of_allAuthorityScopes sc.origin q.scopes sc.blockScopes
          st₂.publicKeys extKeys₂ horig (hqs q hq) hbs).symm, hcs⟩)
    (fun pol hpol => by
      obtain ⟨hqs, hpsyms⟩ := hpols pol hpol
      exact ⟨fun q hq =>
        (resolveTrustedOrigins_of_allAuthorityScopes .authorizer q.scopes authorizerScopes
          st₁.publicKeys extKeys₁ (.inl rfl) (hqs q hq) hauthScopes).trans
        (resolveTrustedOrigins_of_allAuthorityScopes .authorizer q.scopes authorizerScopes
          st₂.publicKeys extKeys₂ (.inl rfl) (hqs q hq) hauthScopes).symm, hpsyms⟩)
    hffi

/-! ### 6. `(L + 1)`-Block Prefix Scope Resolution & Symbol-Table Invariance -/

private theorem publicKey_eq_of_beq {a b : PublicKey} (h : (a == b) = true) : a = b := by
  cases a with | mk alg1 bs1 =>
  cases b with | mk alg2 bs2 =>
  cases bs1 with | mk arr1 =>
  cases bs2 with | mk arr2 =>
  simp only [BEq.beq, instBEqPublicKey.beq, Bool.and_eq_true] at h
  have h1 := h.1
  have halg : alg1 = alg2 := by
    cases alg1 <;> cases alg2 <;> first | rfl | (exfalso; revert h1; decide)
  have harr : arr1 = arr2 := eq_of_beq h.2
  subst halg; subst harr; rfl

private theorem addMatching_isPrefix (extKeys : Array (Option PublicKey)) (targetPk : PublicKey)
    (L i : Nat) (a : Array Origin)
    (ha : ∀ o ∈ a.toList, IsPrefixOrigin L o)
    (hno : ∀ j, i ≤ j → L < j → ∀ (hj : j < extKeys.size), extKeys[j]'hj ≠ some targetPk) :
    ∀ o ∈ (resolveTrustedOrigins.addMatching extKeys targetPk i a).toList, IsPrefixOrigin L o := by
  suffices hgo : ∀ (fuel idx : Nat) (acc : Array Origin),
      extKeys.size - idx ≤ fuel →
      (∀ o ∈ acc.toList, IsPrefixOrigin L o) →
      (∀ j, idx ≤ j → L < j → ∀ (hj : j < extKeys.size), extKeys[j]'hj ≠ some targetPk) →
      ∀ o ∈ (resolveTrustedOrigins.addMatching extKeys targetPk idx acc).toList, IsPrefixOrigin L o from
    hgo (extKeys.size - i) i a (Nat.le_refl _) ha hno
  intro fuel
  induction fuel with
  | zero =>
      intro idx acc hle hacc _
      rw [resolveTrustedOrigins.addMatching.eq_def]
      have hnot : ¬ (idx < extKeys.size) := by omega
      simp only [hnot, ↓reduceDIte]
      exact hacc
  | succ fuel' ih =>
      intro idx acc hle hacc hno'
      rw [resolveTrustedOrigins.addMatching.eq_def]
      by_cases hi : idx < extKeys.size
      · simp only [hi, ↓reduceDIte]
        have hnoNext : ∀ j, idx + 1 ≤ j → L < j → ∀ (hj : j < extKeys.size),
            extKeys[j]'hj ≠ some targetPk :=
          fun j hj => hno' j (by omega)
        have hacc' : ∀ o ∈ (match extKeys[idx] with
            | some extPk => if extPk == targetPk then insertOrigin (.block idx) acc else acc
            | none => acc).toList, IsPrefixOrigin L o := by
          cases hek : extKeys[idx] with
          | none => exact hacc
          | some extPk =>
              by_cases hbeq : (extPk == targetPk) = true
              · simp only [hbeq, ↓reduceIte]
                have heqPk : extPk = targetPk := publicKey_eq_of_beq hbeq
                have hidxLe : idx ≤ L := Nat.le_of_not_lt fun hgt =>
                  hno' idx (Nat.le_refl _) hgt hi (by simpa [heqPk] using hek)
                intro o ho
                exact ((mem_insertOrigin_iff (.block idx) o acc).mp ho).elim
                  (fun heq => .inr ⟨idx, hidxLe, heq⟩) (hacc o)
              · simp only [hbeq]
                exact hacc
        exact ih (idx + 1) _ (by omega) hacc' hnoNext
      · simp only [hi, ↓reduceDIte]
        exact hacc

private theorem addMatching_noop (extKeys : Array (Option PublicKey)) (targetPk : PublicKey)
    (i : Nat) (a : Array Origin)
    (hno : ∀ j, i ≤ j → ∀ (hj : j < extKeys.size), extKeys[j]'hj ≠ some targetPk) :
    resolveTrustedOrigins.addMatching extKeys targetPk i a = a := by
  suffices hgo : ∀ (fuel idx : Nat) (acc : Array Origin),
      extKeys.size - idx ≤ fuel →
      (∀ j, idx ≤ j → ∀ (hj : j < extKeys.size), extKeys[j]'hj ≠ some targetPk) →
      resolveTrustedOrigins.addMatching extKeys targetPk idx acc = acc from
    hgo (extKeys.size - i) i a (Nat.le_refl _) hno
  intro fuel
  induction fuel with
  | zero =>
      intro idx acc hle _
      rw [resolveTrustedOrigins.addMatching.eq_def]
      have hnot : ¬ (idx < extKeys.size) := by omega
      simp only [hnot, ↓reduceDIte]
  | succ fuel' ih =>
      intro idx acc hle hno'
      rw [resolveTrustedOrigins.addMatching.eq_def]
      by_cases hi : idx < extKeys.size
      · simp only [hi, ↓reduceDIte]
        cases hek : extKeys[idx] with
        | none =>
            exact ih (idx + 1) acc (by omega) (fun j hj => hno' j (by omega))
        | some extPk =>
            by_cases hbeq : (extPk == targetPk) = true
            · have heqPk : extPk = targetPk := publicKey_eq_of_beq hbeq
              exact absurd (by simpa [heqPk] using hek) (hno' idx (Nat.le_refl _) hi)
            · simp only [hbeq]
              exact ih (idx + 1) acc (by omega) (fun j hj => hno' j (by omega))
      · simp only [hi, ↓reduceDIte]

private theorem addMatching_prefix_eq (L : Nat)
    (extKeys₁ extKeys₂ : Array (Option PublicKey)) (targetPk : PublicKey)
    (i : Nat) (a : Array Origin)
    (hextKeys : ExtKeysExtendsPrefix L extKeys₁ extKeys₂)
    (hiLe : i ≤ L + 1)
    (hno : ∀ j, L < j → ∀ (hj : j < extKeys₂.size), extKeys₂[j]'hj ≠ some targetPk) :
    resolveTrustedOrigins.addMatching extKeys₁ targetPk i a =
    resolveTrustedOrigins.addMatching extKeys₂ targetPk i a := by
  suffices hgo : ∀ (fuel idx : Nat) (acc : Array Origin),
      L + 1 - idx ≤ fuel →
      idx ≤ L + 1 →
      resolveTrustedOrigins.addMatching extKeys₁ targetPk idx acc =
      resolveTrustedOrigins.addMatching extKeys₂ targetPk idx acc from
    hgo (L + 1 - i) i a (Nat.le_refl _) hiLe
  intro fuel
  induction fuel with
  | zero =>
      intro idx acc hle hidxLe
      have hidxEq : idx = L + 1 := by omega
      subst hidxEq
      have hnot1 : ¬ (L + 1 < extKeys₁.size) := by have := hextKeys.1; omega
      have hlhs : resolveTrustedOrigins.addMatching extKeys₁ targetPk (L + 1) acc = acc := by
        rw [resolveTrustedOrigins.addMatching.eq_def]; simp [hnot1]
      have hrhs : resolveTrustedOrigins.addMatching extKeys₂ targetPk (L + 1) acc = acc :=
        addMatching_noop extKeys₂ targetPk (L + 1) acc (fun j hj => hno j (by omega))
      exact hlhs.trans hrhs.symm
  | succ fuel' ih =>
      intro idx acc hle hidxLe
      by_cases hlt : idx < L + 1
      · have h1 : idx < extKeys₁.size := by have := hextKeys.1; omega
        have h2 : idx < extKeys₂.size := by have := hextKeys.2.1; omega
        have heqEntry : extKeys₂[idx]'h2 = extKeys₁[idx]'h1 := hextKeys.2.2 idx h1 h2
        rw [resolveTrustedOrigins.addMatching.eq_def, resolveTrustedOrigins.addMatching.eq_def]
        simp only [h1, h2, ↓reduceDIte, heqEntry]
        exact ih (idx + 1) _ (by omega) (by omega)
      · have hidxEq : idx = L + 1 := by omega
        subst hidxEq
        have hnot1 : ¬ (L + 1 < extKeys₁.size) := by have := hextKeys.1; omega
        have hlhs : resolveTrustedOrigins.addMatching extKeys₁ targetPk (L + 1) acc = acc := by
          rw [resolveTrustedOrigins.addMatching.eq_def]; simp [hnot1]
        have hrhs : resolveTrustedOrigins.addMatching extKeys₂ targetPk (L + 1) acc = acc :=
          addMatching_noop extKeys₂ targetPk (L + 1) acc (fun j hj => hno j (by omega))
        exact hlhs.trans hrhs.symm

private theorem foldl_range_insertOrigin_isPrefix (L k : Nat) (hk : k ≤ L) (acc : Array Origin)
    (hacc : ∀ o ∈ acc.toList, IsPrefixOrigin L o) :
    ∀ o ∈ ((List.range (k + 1)).foldl (init := acc) fun a i => insertOrigin (.block i) a).toList,
      IsPrefixOrigin L o := by
  suffices hgo : ∀ (l : List Nat) (a : Array Origin),
      (∀ i ∈ l, i ≤ L) →
      (∀ o ∈ a.toList, IsPrefixOrigin L o) →
      ∀ o ∈ (l.foldl (init := a) fun x i => insertOrigin (.block i) x).toList, IsPrefixOrigin L o from
    hgo (List.range (k + 1)) acc (fun i hi => by have := List.mem_range.mp hi; omega) hacc
  intro l
  induction l with
  | nil => intro a _ ha; exact ha
  | cons i rest ih =>
      intro a hl ha
      exact ih (insertOrigin (.block i) a)
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (fun o ho => ((mem_insertOrigin_iff (.block i) o a).mp ho).elim
          (fun heq => .inr ⟨i, hl i (List.mem_cons_self ..), heq⟩) (ha o))

private def resolveScopeStep (origin : Origin) (pkTable : Array PublicKey)
    (extKeys : Array (Option PublicKey)) (acc : Array Origin) (sc : Scope) : Array Origin :=
  match sc with
  | .authority => insertOrigin (.block 0) acc
  | .previous =>
      match origin with
      | .authorizer => acc
      | .block k => (List.range (k + 1)).foldl (init := acc) fun a i => insertOrigin (.block i) a
  | .publicKey pkIdx =>
      if pkIdx < 0 then acc
      else
        match pkTable[pkIdx.toInt.toNat]? with
        | none => acc
        | some targetPk => resolveTrustedOrigins.addMatching extKeys targetPk 0 acc

private theorem isPrefixOrigin_block_le {L k : Nat} (h : IsPrefixOrigin L (.block k)) : k ≤ L := by
  rcases h with hauth | ⟨i, hi, heq⟩
  · cases hauth
  · cases heq; exact hi

private theorem resolveScopeFold_isPrefix (L : Nat) (origin : Origin)
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey))
    (horig : IsPrefixOrigin L origin) (l : List Scope) (acc : Array Origin)
    (hl : ∀ s ∈ l, ScopeNoSuffixMatch L pkTable extKeys s)
    (hacc : ∀ x ∈ acc.toList, IsPrefixOrigin L x) :
    ∀ x ∈ (l.foldl (resolveScopeStep origin pkTable extKeys) acc).toList, IsPrefixOrigin L x := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons sc rest ih =>
      simp only [List.foldl_cons]
      refine ih _ (fun s hs => hl s (List.mem_cons_of_mem _ hs)) ?_
      have hsc := hl sc (List.mem_cons_self ..)
      unfold resolveScopeStep
      cases sc with
      | authority =>
          intro x hx
          exact ((mem_insertOrigin_iff (.block 0) x acc).mp hx).elim
            (fun heq => .inr ⟨0, Nat.zero_le L, heq⟩) (hacc x)
      | previous =>
          cases origin with
          | authorizer => exact hacc
          | block k =>
              exact foldl_range_insertOrigin_isPrefix L k (isPrefixOrigin_block_le horig) acc hacc
      | publicKey pkIdx =>
          dsimp only
          split
          · exact hacc
          · rename_i hnonneg
            cases hpk : pkTable[pkIdx.toInt.toNat]? with
            | none => exact hacc
            | some targetPk =>
                have hno : ∀ j, 0 ≤ j → L < j → ∀ (hj : j < extKeys.size),
                    extKeys[j]'hj ≠ some targetPk :=
                  fun j _ hgt hj => (hsc.resolve_left hnonneg) targetPk hpk j hgt hj
                exact addMatching_isPrefix extKeys targetPk L 0 acc hacc hno

private theorem resolveScopeFold_prefix_eq (L : Nat) {st₁ st₂ : SymbolTable}
    (origin : Origin) (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (hext : SymbolTableExtendsFull st₁ st₂)
    (hextKeys : ExtKeysExtendsPrefix L extKeys₁ extKeys₂)
    (l : List Scope) (acc : Array Origin)
    (hl : ∀ s ∈ l, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) :
    l.foldl (resolveScopeStep origin st₁.publicKeys extKeys₁) acc =
    l.foldl (resolveScopeStep origin st₂.publicKeys extKeys₂) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons sc rest ih =>
      simp only [List.foldl_cons]
      have ⟨hpk, hnm⟩ := hl sc (List.mem_cons_self ..)
      have hstep :
          resolveScopeStep origin st₁.publicKeys extKeys₁ acc sc =
          resolveScopeStep origin st₂.publicKeys extKeys₂ acc sc := by
        unfold resolveScopeStep
        cases sc with
        | authority | previous => rfl
        | publicKey pkIdx =>
            dsimp only
            split
            · rfl
            · rename_i hnonneg
              have hsome : (st₁.resolvePublicKey? pkIdx.toInt.toNat).isSome :=
                hpk.resolve_left hnonneg
              have hno' := hnm.resolve_left hnonneg
              have hpkEq : st₁.publicKeys[pkIdx.toInt.toNat]? = st₂.publicKeys[pkIdx.toInt.toNat]? :=
                resolvePublicKey?_eq_of_extendsFull hext hsome
              rw [← hpkEq]
              cases htarget : st₁.publicKeys[pkIdx.toInt.toNat]? with
              | none => rfl
              | some targetPk =>
                  exact addMatching_prefix_eq L extKeys₁ extKeys₂ targetPk 0 acc hextKeys
                    (Nat.zero_le _) (hno' targetPk htarget)
      rw [hstep]
      exact ih _ (fun s hs => hl s (List.mem_cons_of_mem _ hs))

private def resolveBase : Origin → Array Origin
  | .authorizer => #[.authorizer]
  | .block id   => insertOrigin (.block id) #[.authorizer]

private theorem resolveTrustedOrigins_eq_resolveScopeFold (origin : Origin)
    (ruleScopes blockScopes : Array Scope) (pkTable : Array PublicKey)
    (extKeys : Array (Option PublicKey)) :
    resolveTrustedOrigins origin ruleScopes blockScopes pkTable extKeys =
    { origins := canonicalizeOrigins
        ((if !ruleScopes.isEmpty then ruleScopes
          else if !blockScopes.isEmpty then blockScopes
          else #[.authority]).toList.foldl
          (resolveScopeStep origin pkTable extKeys)
          (resolveBase origin)) } := by
  unfold resolveTrustedOrigins
  dsimp only
  rw [← Array.foldl_toList]
  rfl

/-- Any origin in the `(L + 1)`-block prefix whose rule and block scopes satisfy
    `ScopeNoSuffixMatch L pkTable extKeys` resolves to an `IsPrefixScoped L` origin set. -/
theorem resolveTrustedOrigins_isPrefixScoped (L : Nat)
    (origin : Origin) (ruleScopes blockScopes : Array Scope)
    (pkTable : Array PublicKey) (extKeys : Array (Option PublicKey))
    (horig : IsPrefixOrigin L origin)
    (hrule : ∀ s ∈ ruleScopes.toList, ScopeNoSuffixMatch L pkTable extKeys s)
    (hblock : ∀ s ∈ blockScopes.toList, ScopeNoSuffixMatch L pkTable extKeys s) :
    IsPrefixScoped L origin ruleScopes blockScopes pkTable extKeys := by
  unfold IsPrefixScoped IsPrefixTrusted
  rw [resolveTrustedOrigins_eq_resolveScopeFold]
  dsimp only
  intro o ho
  rw [mem_canonicalizeOrigins_iff] at ho
  have hbase : ∀ x ∈ (resolveBase origin).toList, IsPrefixOrigin L x := by
    cases origin with
    | authorizer => intro x hx; simp [resolveBase] at hx; exact .inl hx
    | block id =>
        have hid := isPrefixOrigin_block_le horig
        intro x hx
        exact ((mem_insertOrigin_iff (.block id) x #[.authorizer]).mp hx).elim
          (fun heq => .inr ⟨id, hid, heq⟩)
          (fun hx' => by simp at hx'; exact .inl hx')
  have heff : ∀ s ∈ (if !ruleScopes.isEmpty then ruleScopes
      else if !blockScopes.isEmpty then blockScopes
      else #[.authority]).toList, ScopeNoSuffixMatch L pkTable extKeys s := by
    split
    · exact hrule
    · split
      · exact hblock
      · intro s hs; simp at hs; subst hs; trivial
  exact resolveScopeFold_isPrefix L origin pkTable extKeys horig _ _ heff hbase o ho

/-- Under `SymbolTableExtendsFull st₁ st₂` and `ExtKeysExtendsPrefix L extKeys₁ extKeys₂`,
    any prefix-origin item whose scopes resolve in `st₁` and have no suffix external-key matches
    in `extKeys₂` resolves identically in `(st₁, extKeys₁)` and `(st₂, extKeys₂)`, and stays
    within the `(L + 1)`-block prefix. -/
theorem resolveTrustedOrigins_prefix_eq (L : Nat)
    {st₁ st₂ : SymbolTable}
    (origin : Origin) (ruleScopes blockScopes : Array Scope)
    (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (horig : IsPrefixOrigin L origin)
    (hext : SymbolTableExtendsFull st₁ st₂)
    (hextKeys : ExtKeysExtendsPrefix L extKeys₁ extKeys₂)
    (hrule : ∀ s ∈ ruleScopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s)
    (hblock : ∀ s ∈ blockScopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) :
    resolveTrustedOrigins origin ruleScopes blockScopes st₁.publicKeys extKeys₁ =
    resolveTrustedOrigins origin ruleScopes blockScopes st₂.publicKeys extKeys₂ ∧
    IsPrefixScoped L origin ruleScopes blockScopes st₂.publicKeys extKeys₂ := by
  have hscope_no_st2 : ∀ s,
      ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s →
      ScopeNoSuffixMatch L st₂.publicKeys extKeys₂ s := by
    intro s ⟨hpk, hnm⟩
    cases s with
    | authority | previous => trivial
    | publicKey pkIdx =>
        by_cases hneg : pkIdx < 0
        · exact .inl hneg
        · right
          intro targetPk h2 j hgt hj
          have hsome : (st₁.resolvePublicKey? pkIdx.toInt.toNat).isSome :=
            hpk.resolve_left hneg
          have h12 : st₁.publicKeys[pkIdx.toInt.toNat]? = st₂.publicKeys[pkIdx.toInt.toNat]? :=
            resolvePublicKey?_eq_of_extendsFull hext hsome
          exact (hnm.resolve_left hneg) targetPk (h12.trans h2) j hgt hj
  have hscoped2 : IsPrefixScoped L origin ruleScopes blockScopes st₂.publicKeys extKeys₂ :=
    resolveTrustedOrigins_isPrefixScoped L origin ruleScopes blockScopes st₂.publicKeys extKeys₂
      horig (fun s hs => hscope_no_st2 s (hrule s hs)) (fun s hs => hscope_no_st2 s (hblock s hs))
  refine ⟨?_, hscoped2⟩
  rw [resolveTrustedOrigins_eq_resolveScopeFold, resolveTrustedOrigins_eq_resolveScopeFold]
  have heff : ∀ s ∈ (if !ruleScopes.isEmpty then ruleScopes
      else if !blockScopes.isEmpty then blockScopes
      else #[.authority]).toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s := by
    split
    · exact hrule
    · split
      · exact hblock
      · intro s hs; simp at hs; subst hs; exact ⟨trivial, trivial⟩
  rw [resolveScopeFold_prefix_eq L origin extKeys₁ extKeys₂ hext hextKeys _ (resolveBase origin) heff]

theorem runRules_prefix_symbolTable_ok (L : Nat) {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtendsFull st₁ st₂) (w : World) (rules : Array ScopedRule)
    (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (hextKeys : ExtKeysExtendsPrefix L extKeys₁ extKeys₂)
    (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hrules : ∀ sr ∈ rules.toList,
      IsPrefixOrigin L sr.origin ∧
      (∀ s ∈ sr.rule.scopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      (∀ s ∈ sr.blockScopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      RuleSymsOk st₁ sr.rule)
    (hffi : FfiSymsOk st₁ ffi)
    {w' : World} (hrun2 : w.runRules rules st₂ extKeys₂ limits ffi = .ok w') :
    w.runRules rules st₁ extKeys₁ limits ffi = .ok w' ∧ WorldSymsOk st₁ w' :=
  runRules_symbolTable_ok_of_resolve hext.1 w rules extKeys₁ extKeys₂ limits ffi hw
    (fun sr hsr => by
      obtain ⟨horig, hrs, hbs, hsyms⟩ := hrules sr hsr
      exact ⟨(resolveTrustedOrigins_prefix_eq L sr.origin sr.rule.scopes sr.blockScopes
                extKeys₁ extKeys₂ horig hext hextKeys hrs hbs).1, hsyms⟩)
    hffi hrun2

theorem evalChecks_prefix_symbolTable_ok (L : Nat) {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtendsFull st₁ st₂) (w : World) (checks : Array ScopedCheck)
    (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (hextKeys : ExtKeysExtendsPrefix L extKeys₁ extKeys₂)
    (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hchecks : ∀ sc ∈ checks.toList,
      IsPrefixOrigin L sc.origin ∧
      (∀ s ∈ sc.blockScopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      (∀ q ∈ sc.check.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      CheckSymsOk st₁ sc.check)
    (hffi : FfiSymsOk st₁ ffi)
    {res : World × Array (Origin × Nat)}
    (hchk2 : w.evalChecks checks st₂ extKeys₂ limits ffi = .ok res) :
    w.evalChecks checks st₁ extKeys₁ limits ffi = .ok res :=
  evalChecks_symbolTable_ok_of_resolve hext.1 w checks extKeys₁ extKeys₂ limits ffi hw
    (fun sc hsc => by
      obtain ⟨horig, hbs, hqs, hcs⟩ := hchecks sc hsc
      exact ⟨fun q hq =>
        (resolveTrustedOrigins_prefix_eq L sc.origin q.scopes sc.blockScopes
          extKeys₁ extKeys₂ horig hext hextKeys (hqs q hq) hbs).1, hcs⟩)
    hffi hchk2

theorem evalPolicies_prefix_symbolTable_ok (L : Nat) {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtendsFull st₁ st₂) (w : World) (policies : Array Policy)
    (authorizerScopes : Array Scope)
    (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (hextKeys : ExtKeysExtendsPrefix L extKeys₁ extKeys₂)
    (limits : RunLimits) (ffi : FfiTable)
    (hw : WorldSymsOk st₁ w)
    (hauthScopes : ∀ s ∈ authorizerScopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s)
    (hpols : ∀ pol ∈ policies.toList,
      (∀ q ∈ pol.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      PolicySymsOk st₁ pol)
    (hffi : FfiSymsOk st₁ ffi)
    {res : World × PolicyOutcome}
    (hpol2 : w.evalPolicies policies st₂ authorizerScopes extKeys₂ limits ffi = .ok res) :
    w.evalPolicies policies st₁ authorizerScopes extKeys₁ limits ffi = .ok res :=
  evalPolicies_symbolTable_ok_of_resolve hext.1 w policies authorizerScopes extKeys₁ extKeys₂ limits ffi hw
    (fun pol hpol => by
      obtain ⟨hqs, hpsyms⟩ := hpols pol hpol
      exact ⟨fun q hq =>
        (resolveTrustedOrigins_prefix_eq L .authorizer q.scopes authorizerScopes
          extKeys₁ extKeys₂ (.inl rfl) hext hextKeys (hqs q hq) hauthScopes).1, hpsyms⟩)
    hffi hpol2

/-- Full `AuthorizesScoped` invariance under `SymbolTableExtendsFull` and `ExtKeysExtendsPrefix L`
    for prefix-origin, symbol-closed programs whose `.publicKey` scopes do not match suffix keys. -/
theorem authorizesScoped_prefix_symbolTable_eq (L : Nat) {st₁ st₂ : SymbolTable}
    (hext : SymbolTableExtendsFull st₁ st₂) (w : World)
    (rules : Array ScopedRule) (checks : Array ScopedCheck) (policies : Array Policy)
    (authorizerScopes : Array Scope) (extKeys₁ extKeys₂ : Array (Option PublicKey))
    (hextKeys : ExtKeysExtendsPrefix L extKeys₁ extKeys₂)
    (limits : RunLimits) (ffi : FfiTable) (idx : Nat)
    (hw : WorldSymsOk st₁ w)
    (hauthScopes : ∀ s ∈ authorizerScopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s)
    (hrules : ∀ sr ∈ rules.toList,
      IsPrefixOrigin L sr.origin ∧
      (∀ s ∈ sr.rule.scopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      (∀ s ∈ sr.blockScopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      RuleSymsOk st₁ sr.rule)
    (hchecks : ∀ sc ∈ checks.toList,
      IsPrefixOrigin L sc.origin ∧
      (∀ s ∈ sc.blockScopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      (∀ q ∈ sc.check.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      CheckSymsOk st₁ sc.check)
    (hpols : ∀ pol ∈ policies.toList,
      (∀ q ∈ pol.queries.toList, ∀ s ∈ q.scopes.toList, ScopePkOk st₁ s ∧ ScopeNoSuffixMatch L st₁.publicKeys extKeys₂ s) ∧
      PolicySymsOk st₁ pol)
    (hffi : FfiSymsOk st₁ ffi) :
    AuthorizesScoped w rules checks policies st₂ authorizerScopes extKeys₂ limits ffi idx →
    AuthorizesScoped w rules checks policies st₁ authorizerScopes extKeys₁ limits ffi idx :=
  authorizesScoped_symbolTable_eq_of_resolve hext.1 w rules checks policies authorizerScopes
    extKeys₁ extKeys₂ limits ffi idx hw
    (fun sr hsr => by
      obtain ⟨horig, hrs, hbs, hsyms⟩ := hrules sr hsr
      exact ⟨(resolveTrustedOrigins_prefix_eq L sr.origin sr.rule.scopes sr.blockScopes
                extKeys₁ extKeys₂ horig hext hextKeys hrs hbs).1, hsyms⟩)
    (fun sc hsc => by
      obtain ⟨horig, hbs, hqs, hcs⟩ := hchecks sc hsc
      exact ⟨fun q hq =>
        (resolveTrustedOrigins_prefix_eq L sc.origin q.scopes sc.blockScopes
          extKeys₁ extKeys₂ horig hext hextKeys (hqs q hq) hbs).1, hcs⟩)
    (fun pol hpol => by
      obtain ⟨hqs, hpsyms⟩ := hpols pol hpol
      exact ⟨fun q hq =>
        (resolveTrustedOrigins_prefix_eq L .authorizer q.scopes authorizerScopes
          extKeys₁ extKeys₂ (.inl rfl) hext hextKeys (hqs q hq) hauthScopes).1, hpsyms⟩)
    hffi

/-! ### 7. Convergence, Canonicalization, Validation, & Symbol-Closure Invariants -/

private theorem rule_validate_head_ok {r : Rule} (hr : r.validate = .ok ()) :
    r.head.validate = .ok () := by
  unfold Rule.validate at hr
  simp only [Bind.bind, Except.bind] at hr
  cases hh : r.head.validate with
  | error _ => rw [hh] at hr; cases hr
  | ok u => cases u; rfl

private theorem instantiateHead_pred_name {head : Predicate} {bindings : Bindings} {f : Fact}
    (hi : instantiateHead head bindings = .ok f) : f.predicate.name = head.name := by
  unfold instantiateHead at hi
  simp only [Bind.bind, Except.bind] at hi
  split at hi
  · cases hi
  · cases hi; rfl

private theorem foldBodyMatches_inv {α : Type}
    (cands : List (Predicate × List TaggedFact))
    (BP : Bindings → Prop) (OP : Array Origin → Prop) (AP : α → Prop)
    (onMatch : Bindings → Array Origin → α → WorldM (MatchControl α))
    (hcands : ∀ p ∈ cands, ∀ tf ∈ p.2,
      ∀ b o, BP b → OP o →
        (∀ b', unifyPredicate p.1 tf.fact.predicate b = some b' → BP b') ∧
        OP (unionOrigins o tf.origins))
    (hon : ∀ b o a s res s', BP b → OP o → AP a →
      (onMatch b o a).run.run s = (.ok res, s') → AP (matchCtrlVal res)) :
    ∀ (b : Bindings) (o : Array Origin) (maxSteps : Option UInt64) (acc : α) (s : UInt64)
      (res : MatchControl α) (s' : UInt64),
      BP b → OP o → AP acc →
      (foldBodyMatches cands b o maxSteps acc onMatch).run.run s = (.ok res, s') →
      AP (matchCtrlVal res) := by
  induction cands with
  | nil =>
      intro b o _ acc s res s' hb ho ha h
      unfold foldBodyMatches at h
      exact hon b o acc s res s' hb ho ha h
  | cons p rest ih =>
      rcases p with ⟨pred, predCands⟩
      intro b o maxSteps acc s res s' hb ho ha h
      have hpCands := hcands (pred, predCands) (List.mem_cons_self ..)
      have hrestCands : ∀ q ∈ rest, ∀ tf ∈ q.2,
          ∀ b0 o0, BP b0 → OP o0 →
            (∀ b', unifyPredicate q.1 tf.fact.predicate b0 = some b' → BP b') ∧
            OP (unionOrigins o0 tf.origins) :=
        fun q hq => hcands q (List.mem_cons_of_mem _ hq)
      unfold foldBodyMatches at h
      suffices htry : ∀ (cs : List TaggedFact) (cur : α) (sc : UInt64) (out : MatchControl α) (sOut : UInt64),
          (∀ tf ∈ cs, ∀ b0 o0, BP b0 → OP o0 →
            (∀ b', unifyPredicate pred tf.fact.predicate b0 = some b' → BP b') ∧
            OP (unionOrigins o0 tf.origins)) →
          AP cur →
          (foldBodyMatches.tryCands b o maxSteps onMatch pred rest cs cur).run.run sc = (.ok out, sOut) →
          AP (matchCtrlVal out) from
        htry predCands acc s res s' hpCands ha h
      intro cs; induction cs with
      | nil =>
          intro cur sc out sOut _ hcur hstep
          unfold foldBodyMatches.tryCands at hstep
          rw [esM_pure_run] at hstep
          have h1 := Except.ok.inj (Prod.mk.inj hstep).1; subst h1; exact hcur
      | cons tf more iht =>
          intro cur sc out sOut hcs hcur hstep
          unfold foldBodyMatches.tryCands at hstep
          rw [esM_bind_run] at hstep
          cases htick : (tickWorldStep maxSteps).run.run sc with
          | mk rt s1 =>
              rw [htick] at hstep; dsimp only at hstep
              cases rt with
              | error _ => cases hstep
              | ok _ =>
                  dsimp only at hstep
                  cases hu : unifyPredicate pred tf.fact.predicate b with
                  | none =>
                      rw [hu] at hstep; dsimp only at hstep
                      exact iht cur s1 out sOut (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hcur hstep
                  | some b' =>
                      rw [hu] at hstep; dsimp only at hstep
                      have ⟨hb'fn, ho'⟩ := hcs tf (List.mem_cons_self ..) b o hb ho
                      rw [esM_bind_run] at hstep
                      cases hf : (foldBodyMatches rest b' (unionOrigins o tf.origins)
                          maxSteps cur onMatch).run.run s1 with
                      | mk rf s2 =>
                          rw [hf] at hstep
                          cases rf with
                          | error _ => cases hstep
                          | ok ctrl =>
                              dsimp only at hstep
                              have hok := ih hrestCands b' (unionOrigins o tf.origins)
                                maxSteps cur s1 ctrl s2 (hb'fn b' hu) ho' hcur hf
                              cases ctrl with
                              | stop final =>
                                  dsimp only at hstep
                                  rw [esM_pure_run] at hstep
                                  have h1 := Except.ok.inj (Prod.mk.inj hstep).1; subst h1; exact hok
                              | cont next =>
                                  dsimp only at hstep
                                  exact iht next s2 out sOut
                                    (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hok hstep

private theorem runSingleRule_inv (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (BP : Bindings → Prop) (OP : Array Origin → Prop) (FP : TaggedFact → Prop)
    (hcands : ∀ p ∈ computeCandidates w.facts sr.rule.body trusted, ∀ tf ∈ p.2,
      ∀ b o, BP b → OP o →
        (∀ b', unifyPredicate p.1 tf.fact.predicate b = some b' → BP b') ∧
        OP (unionOrigins o tf.origins))
    (hb0 : BP #[]) (ho0 : OP #[])
    (hderive : ∀ b o f, BP b → OP o → instantiateHead sr.rule.head b = .ok f →
      FP { origins := insertOrigin sr.origin o, fact := f })
    (pending out : Array TaggedFact) (s s' : UInt64)
    (hp : ∀ tf ∈ pending.toList, FP tf)
    (hrun : (w.runSingleRule sr trusted st limits ffi pending).run.run s = (.ok out, s')) :
    ∀ tf ∈ out.toList, FP tf := by
  unfold World.runSingleRule at hrun
  dsimp only at hrun
  rw [esM_bind_run] at hrun
  split at hrun
  · rename_i ctrl s1 hf
    have hctrl := foldBodyMatches_inv (computeCandidates w.facts sr.rule.body trusted)
      BP OP (fun acc => ∀ tf ∈ acc.toList, FP tf) _ hcands
      (fun b o a sc res sc' hb ho ha h => by
        rw [esM_bind_run] at h
        cases hev : (evalRuleExpressions sr.rule.expressions.toList b st ffi limits.maxSteps).run.run sc with
        | mk rev s2 =>
            rw [hev] at h
            cases rev with
            | error _ => cases h
            | ok ok =>
                cases ok
                · simp only [Bool.not_false, ↓reduceIte, esM_pure_run] at h
                  have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact ha
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hi : instantiateHead sr.rule.head b with
                  | error _ => rw [hi] at h; dsimp only at h; rw [esM_throw_bind] at h; cases h
                  | ok headFact =>
                      rw [hi] at h; dsimp only at h; rw [esM_pure_bind] at h
                      split at h
                      · rw [esM_pure_run] at h
                        have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact ha
                      · split at h
                        · rw [esM_throw_run] at h; cases h
                        · rw [esM_pure_run] at h
                          have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1
                          intro tf htf
                          dsimp only [matchCtrlVal] at htf
                          rw [Array.toList_push, List.mem_append, List.mem_singleton] at htf
                          exact htf.elim (ha tf) (fun heq => heq ▸ hderive b o headFact hb ho hi))
      #[] #[] limits.maxSteps pending s ctrl s1 hb0 ho0 hp hf
    cases ctrl <;> (rw [esM_pure_run] at hrun; cases hrun; exact hctrl)
  · cases hrun

private theorem foldlM_runSingleRule_inv (cur : World) (st : SymbolTable)
    (limits : RunLimits) (ffi : FfiTable) (FP : TaggedFact → Prop)
    (l : List (ScopedRule × TrustedOrigins)) (pend out : Array TaggedFact) (s s' : UInt64)
    (hl : ∀ p ∈ l, ∀ a sc a' sc', (∀ tf ∈ a.toList, FP tf) →
      (cur.runSingleRule p.1 p.2 st limits ffi a).run.run sc = (.ok a', sc') →
      ∀ tf ∈ a'.toList, FP tf)
    (hp : ∀ tf ∈ pend.toList, FP tf)
    (h : (l.foldlM (init := pend) fun a (sr, tr) => cur.runSingleRule sr tr st limits ffi a).run.run s = (.ok out, s')) :
    ∀ tf ∈ out.toList, FP tf := by
  induction l generalizing pend s with
  | nil =>
      simp only [List.foldlM_nil, esM_pure_run] at h
      have h1 := Except.ok.inj (Prod.mk.inj h).1; subst h1; exact hp
  | cons p rest ih =>
      simp only [List.foldlM_cons, esM_bind_run] at h
      cases h1 : (cur.runSingleRule p.1 p.2 st limits ffi pend).run.run s with
      | mk r s1 =>
          rw [h1] at h
          cases r with
          | error _ => cases h
          | ok mid =>
              exact ih mid s1 (fun q hq => hl q (List.mem_cons_of_mem _ hq))
                (hl p (List.mem_cons_self ..) pend s mid s1 hp h1) h

private theorem runSingleRule_canonical (cur : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (pend out : Array TaggedFact) (s s' : UInt64)
    (hp : ∀ tf ∈ pend.toList, World.canonicalizeTaggedFact tf = tf ∧ tf.origins.isEmpty = false)
    (h : (cur.runSingleRule sr trusted st limits ffi pend).run.run s = (.ok out, s')) :
    ∀ tf ∈ out.toList, World.canonicalizeTaggedFact tf = tf ∧ tf.origins.isEmpty = false :=
  runSingleRule_inv cur sr trusted st limits ffi
    (fun _ => True)
    (fun o => o.toList.Pairwise (fun a b => compareOrigin a b = .lt))
    (fun tf => World.canonicalizeTaggedFact tf = tf ∧ tf.origins.isEmpty = false)
    (fun _ _ tf _ _ _ _ _ => ⟨fun _ _ => trivial, unionOrigins_sorted _ _⟩)
    trivial (by simp)
    (fun b o f _ ho hi => by
      constructor
      · unfold World.canonicalizeTaggedFact
        dsimp only
        rw [canonicalizeOrigins_eq_self_of_sorted (insertOrigin_sorted sr.origin ho),
            instantiateHead_canonical sr.rule.head b f hi]
      · dsimp only
        apply Bool.eq_false_iff.mpr
        intro hsz
        rw [Array.isEmpty_iff_size_eq_zero] at hsz
        have hmem := mem_insertOrigin_self sr.origin o
        have hlen : (insertOrigin sr.origin o).toList.length = 0 := by simpa using hsz
        rw [List.eq_nil_of_length_eq_zero hlen] at hmem
        cases hmem)
    pend out s s' hp h

private theorem runSingleRule_derived_ok (hmap : MapValidateNodup) (numBlocks : Nat)
    (cur : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : SymbolTable) (limits : RunLimits) (ffi : FfiTable)
    (hcur : ∀ tf ∈ cur.facts.toList,
      tf.fact.validate = .ok () ∧
      (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
      SymOk st tf.fact.predicate.name ∧
      FactSymsOk st tf.fact)
    (hsr_val : sr.rule.validate = .ok ())
    (hsr_orig : ∀ k, sr.origin = .block k → k < numBlocks)
    (hsr_pred : SymOk st sr.rule.head.name)
    (hsr_syms : RuleSymsOk st sr.rule)
    (pend out : Array TaggedFact) (s s' : UInt64)
    (hp : ∀ tf ∈ pend.toList,
      tf.fact.validate = .ok () ∧
      (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
      SymOk st tf.fact.predicate.name ∧
      FactSymsOk st tf.fact)
    (h : (cur.runSingleRule sr trusted st limits ffi pend).run.run s = (.ok out, s')) :
    ∀ tf ∈ out.toList,
      tf.fact.validate = .ok () ∧
      (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
      SymOk st tf.fact.predicate.name ∧
      FactSymsOk st tf.fact :=
  runSingleRule_inv cur sr trusted st limits ffi
    (fun b => ∀ p ∈ b.toList, p.2.isConstant = true ∧ Term.validate p.2 = .ok () ∧ TermSymsOk st p.2)
    (fun o => ∀ k, .block k ∈ o.toList → k < numBlocks)
    (fun tf =>
      tf.fact.validate = .ok () ∧
      (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
      SymOk st tf.fact.predicate.name ∧
      FactSymsOk st tf.fact)
    (fun p hp' tf htf b o hb ho => by
      have htf_cur : tf ∈ cur.facts.toList := by
        unfold computeCandidates at hp'; rw [List.mem_map] at hp'
        rcases hp' with ⟨_, _, rfl⟩; exact (List.mem_filter.mp htf).1
      obtain ⟨hval, horig, _, hsyms⟩ := hcur tf htf_cur
      constructor
      · intro b' hu
        have hv' := unifyPredicate_valid p.1 tf.fact.predicate b b'
          ((fact_validate_iff tf.fact).mp hval) (fun x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩) hu
        have hs' := unifyPredicate_symsOk st p.1 tf.fact.predicate b b' hsyms (fun x hx => (hb x hx).2.2) hu
        exact fun x hx => ⟨(hv' x hx).1, (hv' x hx).2, hs' x hx⟩
      · intro k hk
        exact ((mem_unionOrigins_iff (.block k) o tf.origins).mp hk).elim (ho k) (horig k))
    (by simp) (by simp)
    (fun b o f hb ho hi =>
      ⟨instantiateHead_validate hmap sr.rule.head b f (rule_validate_head_ok hsr_val)
          (fun x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩) hi,
       fun k hk =>
          ((mem_insertOrigin_iff sr.origin (.block k) o).mp hk).elim
            (fun heq => hsr_orig k heq.symm) (ho k),
       by rw [instantiateHead_pred_name hi]; exact hsr_pred,
       instantiateHead_symsOk st sr.rule.head b f hsr_syms.1 (fun x hx => (hb x hx).2.2) hi⟩)
    pend out s s' hp h

/-- Convergence, monotonicity, canonicalization, origin non-emptiness, AST-validity, origin-bound,
    and symbol-closure invariants for `World.runRules`. -/
theorem runRules_convergence_props (w0 w1 : World) (rules : Array ScopedRule)
    (st : SymbolTable) (extKeys : Array (Option PublicKey))
    (limits : RunLimits) (ffi : FfiTable)
    (hrun : w0.runRules rules st extKeys limits ffi = .ok w1) :
    (w1.iterations > 0 ∨ (rules.isEmpty = true ∧ w1 = w0 ∧ w1.facts.size ≤ limits.maxFacts.toNat)) ∧
    (∀ tf ∈ w0.facts.toList, tf ∈ w1.facts.toList) ∧
    (∀ tf ∈ w1.facts.toList, tf ∉ w0.facts.toList →
      World.canonicalizeTaggedFact tf = tf ∧
      tf.origins.isEmpty = false) ∧
    (MapValidateNodup → ∀ (numBlocks : Nat),
      (∀ tf ∈ w0.facts.toList,
        tf.fact.validate = .ok () ∧
        (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
        SymOk st tf.fact.predicate.name ∧
        FactSymsOk st tf.fact) →
      (∀ sr ∈ rules.toList,
        sr.rule.validate = .ok () ∧
        (∀ k, sr.origin = .block k → k < numBlocks) ∧
        SymOk st sr.rule.head.name ∧
        RuleSymsOk st sr.rule) →
      ∀ tf ∈ w1.facts.toList,
        tf.fact.validate = .ok () ∧
        (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
        SymOk st tf.fact.predicate.name ∧
        FactSymsOk st tf.fact) := by
  unfold World.runRules at hrun
  by_cases hmax : w0.facts.size > limits.maxFacts.toNat
  · simp [hmax, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hrun
  · simp only [hmax, ↓reduceIte] at hrun
    by_cases hempty : rules.isEmpty
    · simp only [hempty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hrun
      subst hrun
      exact ⟨.inr ⟨hempty, rfl, Nat.le_of_not_lt hmax⟩, fun _ h => h,
             fun _ h1 h0 => absurd h1 h0, fun _ _ hbase _ => hbase⟩
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hrun
      let rr := rules.map fun sr =>
        (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st.publicKeys extKeys)
      have hiter_ok : ∀ (fuel : Nat) (cur : World),
          cur.iterations.toNat + fuel = limits.maxIterations.toNat →
          (∀ tf ∈ w0.facts.toList, tf ∈ cur.facts.toList) →
          (∀ tf ∈ cur.facts.toList, tf ∈ w0.facts.toList ∨
            (World.canonicalizeTaggedFact tf = tf ∧ tf.origins.isEmpty = false)) →
          World.runRules.iterate st limits ffi rr fuel cur = .ok w1 →
          w1.iterations > 0 ∧
          (∀ tf ∈ w0.facts.toList, tf ∈ w1.facts.toList) ∧
          (∀ tf ∈ w1.facts.toList, tf ∉ w0.facts.toList →
            World.canonicalizeTaggedFact tf = tf ∧ tf.origins.isEmpty = false) ∧
          (MapValidateNodup → ∀ (numBlocks : Nat),
            (∀ tf ∈ cur.facts.toList,
              tf.fact.validate = .ok () ∧
              (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
              SymOk st tf.fact.predicate.name ∧
              FactSymsOk st tf.fact) →
            (∀ sr ∈ rules.toList,
              sr.rule.validate = .ok () ∧
              (∀ k, sr.origin = .block k → k < numBlocks) ∧
              SymOk st sr.rule.head.name ∧
              RuleSymsOk st sr.rule) →
            ∀ tf ∈ w1.facts.toList,
              tf.fact.validate = .ok () ∧
              (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
              SymOk st tf.fact.predicate.name ∧
              FactSymsOk st tf.fact) := by
        intro fuel
        induction fuel with
        | zero => intro cur _ _ _ h; simp [World.runRules.iterate] at h
        | succ fuel' ih =>
            intro cur hbudget hsub hcan h
            rw [World.runRules.iterate.eq_2] at h
            dsimp only at h
            rw [← Array.foldlM_toList] at h
            cases hf : (rr.toList.foldlM (init := #[]) fun a (sr, tr) =>
                cur.runSingleRule sr tr st limits ffi a).run.run cur.steps with
            | mk rf sf =>
                rw [hf] at h
                cases rf with
                | error _ => cases h
                | ok newFacts =>
                    have hnew_can := foldlM_runSingleRule_inv cur st limits ffi
                      (fun tf => World.canonicalizeTaggedFact tf = tf ∧ tf.origins.isEmpty = false)
                      rr.toList #[] newFacts cur.steps sf
                      (fun p _ a sc a' sc' ha hstep =>
                        runSingleRule_canonical cur p.1 p.2 st limits ffi a a' sc sc' ha hstep)
                      (by simp) hf
                    have hnext_toNat : (cur.iterations + 1).toNat = cur.iterations.toNat + 1 := by
                      have hlt : cur.iterations.toNat + 1 < UInt64.size :=
                        Nat.lt_of_le_of_lt (by omega) limits.maxIterations.toNat_lt
                      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt hlt]
                    have hnext_pos : cur.iterations + 1 > 0 := by
                      change 0 < cur.iterations + 1
                      rw [UInt64.lt_iff_toNat_lt, show (0 : UInt64).toNat = 0 from rfl, hnext_toNat]
                      omega
                    have hnext_sub : ∀ tf ∈ w0.facts.toList, tf ∈ (cur.facts ++ newFacts).toList := by
                      intro tf htf; rw [Array.toList_append, List.mem_append]; exact .inl (hsub tf htf)
                    have hnext_can : ∀ tf ∈ (cur.facts ++ newFacts).toList, tf ∈ w0.facts.toList ∨
                        (World.canonicalizeTaggedFact tf = tf ∧ tf.origins.isEmpty = false) := by
                      intro tf htf; rw [Array.toList_append, List.mem_append] at htf
                      exact htf.elim (hcan tf) (fun hn => .inr (hnew_can tf hn))
                    have hnext_ok : ∀ (hmap : MapValidateNodup) (numBlocks : Nat),
                        (∀ tf ∈ cur.facts.toList,
                          tf.fact.validate = .ok () ∧
                          (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
                          SymOk st tf.fact.predicate.name ∧
                          FactSymsOk st tf.fact) →
                        (∀ sr ∈ rules.toList,
                          sr.rule.validate = .ok () ∧
                          (∀ k, sr.origin = .block k → k < numBlocks) ∧
                          SymOk st sr.rule.head.name ∧
                          RuleSymsOk st sr.rule) →
                        ∀ tf ∈ (cur.facts ++ newFacts).toList,
                          tf.fact.validate = .ok () ∧
                          (∀ k, .block k ∈ tf.origins.toList → k < numBlocks) ∧
                          SymOk st tf.fact.predicate.name ∧
                          FactSymsOk st tf.fact := by
                      intro hmap numBlocks hcur_ok hrules_ok tf htf
                      have hnew_ok := foldlM_runSingleRule_inv cur st limits ffi
                        (fun t =>
                          t.fact.validate = .ok () ∧
                          (∀ k, .block k ∈ t.origins.toList → k < numBlocks) ∧
                          SymOk st t.fact.predicate.name ∧
                          FactSymsOk st t.fact)
                        rr.toList #[] newFacts cur.steps sf
                        (fun p hp a sc a' sc' ha hstep => by
                          simp only [rr, Array.toList_map, List.mem_map] at hp
                          rcases hp with ⟨sr, hsr, rfl⟩
                          obtain ⟨hval, horig, hpred, hsyms⟩ := hrules_ok sr hsr
                          exact runSingleRule_derived_ok hmap numBlocks cur sr _ st limits ffi
                            hcur_ok hval horig hpred hsyms a a' sc sc' ha hstep)
                        (by simp) hf
                      rw [Array.toList_append, List.mem_append] at htf
                      exact htf.elim (hcur_ok tf) (hnew_ok tf)
                    dsimp only at h
                    by_cases hne : newFacts.isEmpty = true
                    · simp only [hne, ↓reduceIte, Except.ok.injEq] at h
                      subst h
                      exact ⟨hnext_pos, hnext_sub,
                             fun tf htf hnot => (hnext_can tf htf).resolve_left hnot,
                             hnext_ok⟩
                    · simp only [hne] at h
                      have ⟨hp1, hp2, hp3, hp4⟩ := ih
                        { facts := cur.facts ++ newFacts, iterations := cur.iterations + 1, steps := sf }
                        (by dsimp only; omega) hnext_sub hnext_can h
                      exact ⟨hp1, hp2, hp3, fun hmap numBlocks hcur_ok hrules_ok =>
                        hp4 hmap numBlocks (hnext_ok hmap numBlocks hcur_ok hrules_ok) hrules_ok⟩
      by_cases hge : w0.iterations >= limits.maxIterations
      · simp [hge, World.runRules.iterate] at hrun
      · have hle : w0.iterations ≤ limits.maxIterations :=
          Nat.le_of_lt (Nat.lt_of_not_ge fun hge' => hge (UInt64.le_iff_toNat_le.mpr hge'))
        have hbudget : w0.iterations.toNat + (limits.maxIterations - w0.iterations).toNat =
            limits.maxIterations.toNat := by
          rw [UInt64.toNat_sub_of_le _ _ hle]
          have hle' : w0.iterations.toNat ≤ limits.maxIterations.toNat := UInt64.le_iff_toNat_le.mp hle
          omega
        simp only [hge, ↓reduceIte] at hrun
        obtain ⟨hp1, hp2, hp3, hp4⟩ := hiter_ok (limits.maxIterations - w0.iterations).toNat w0
          hbudget (fun _ h => h) (fun _ h => .inl h) hrun
        exact ⟨.inl hp1, hp2, hp3, hp4⟩

end BiscuitProofs.Datalog