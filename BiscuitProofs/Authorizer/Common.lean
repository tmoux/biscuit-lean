import Biscuit.Authorizer
import BiscuitProofs.Crypto.VerifySpec
import BiscuitProofs.Format.SymbolTableSoundness
import BiscuitProofs.Datalog.Common
import BiscuitProofs.Datalog.SymbolInvariance

/-!
# Shared Authorizer Proof Infrastructure (`BiscuitProofs.Authorizer.Common`)

Reusable lemmas for `Completeness`, `Stateful`, `Snapshot`, and `Pipeline`:
1. Lookup specs (`SymbolTable.*`) and pure AST renaming (`mapSyms`).
2. Validation & `RemapM` combinators.
3. `SymbolTableWF`, `isolated_self`, and `symMapFn`/`varMapFn`/`pkMapFn`.
4. `*RemapOk`, parameterized `RemapSpec` (totality, WF, `SymbolTableExtendsFull`, self-identity,
   exact `mapSyms` postcondition, monotonicity), and `remap_ok_of_validateBlockSymbols`.
5. `minVersionFor*` and `validate*` invariance under `mapSyms`.
-/

namespace Biscuit.Format.SymbolTable
open Biscuit.Crypto

theorem resolve?_eq_some_iff (st : SymbolTable) (idx : UInt64) (s : String) :
    st.resolve? idx = some s ↔
    (idx.toNat < defaultSymbolOffset ∧ st.defaultSymbols[idx.toNat]? = some s) ∨
    (defaultSymbolOffset ≤ idx.toNat ∧ st.symbols[idx.toNat - defaultSymbolOffset]? = some s) := by
  unfold resolve?; dsimp only; split <;> rename_i h
  · simp [h, show ¬ defaultSymbolOffset ≤ idx.toNat by omega]
  · simp [h, show defaultSymbolOffset ≤ idx.toNat by omega]

theorem resolvePublicKey?_eq_some_iff (st : SymbolTable) (idx : Nat) (pk : PublicKey) :
    st.resolvePublicKey? idx = some pk ↔ st.publicKeys[idx]? = some pk := Iff.rfl

theorem indexOf?_eq_some_iff (st : SymbolTable) (s : String) (idx : UInt64) :
    st.indexOf? s = some idx ↔
    (∃ i, st.defaultSymbols.findIdx? (· == s) = some i ∧ idx = i.toUInt64) ∨
    (st.defaultSymbols.findIdx? (· == s) = none ∧
     ∃ i, st.symbols.findIdx? (· == s) = some i ∧ idx = (defaultSymbolOffset + i).toUInt64) := by
  unfold indexOf?
  cases st.defaultSymbols.findIdx? (· == s) with
  | some _ => simp [eq_comm]
  | none => cases st.symbols.findIdx? (· == s) <;> simp [eq_comm]

end Biscuit.Format.SymbolTable

namespace Biscuit.Datalog

def MapKey.mapSyms (σ : UInt64 → UInt64) : MapKey → MapKey
  | .integer v => .integer v | .string sym => .string (σ sym)

mutual
  def Term.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) : Term → Term
    | .variable id => .variable (ν id) | .integer v => .integer v
    | .string sym => .string (σ sym) | .date ts => .date ts
    | .bytes bs => .bytes bs | .bool b => .bool b | .null => .null
    | .set (.mk xs) => .set (Term.mapSymsList σ ν xs).toArray
    | .array (.mk xs) => .array (Term.mapSymsList σ ν xs).toArray
    | .map (.mk xs) => .map (Term.mapSymsMapEntries σ ν xs).toArray
  termination_by t => sizeOf t
  def Term.mapSymsList (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) : List Term → List Term
    | [] => [] | x :: xs => Term.mapSyms σ ν x :: Term.mapSymsList σ ν xs
  termination_by l => sizeOf l
  def Term.mapSymsMapEntries (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) :
      List (MapKey × Term) → List (MapKey × Term)
    | [] => [] | (k, v) :: xs => (k.mapSyms σ, Term.mapSyms σ ν v) :: Term.mapSymsMapEntries σ ν xs
  termination_by l => sizeOf l
end

theorem Term.mapSymsList_eq_map (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (xs : List Term) :
    Term.mapSymsList σ ν xs = xs.map (Term.mapSyms σ ν) := by
  induction xs with | nil => simp [Term.mapSymsList] | cons x xs ih => simp [Term.mapSymsList, ih]
theorem Term.mapSymsMapEntries_eq_map (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (xs : List (MapKey × Term)) :
    Term.mapSymsMapEntries σ ν xs = xs.map (fun kv => (kv.1.mapSyms σ, Term.mapSyms σ ν kv.2)) := by
  induction xs with | nil => simp [Term.mapSymsMapEntries] | cons kv xs ih => cases kv; simp [Term.mapSymsMapEntries, ih]

def Predicate.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (p : Predicate) : Predicate :=
  { name := σ p.name, terms := p.terms.map (Term.mapSyms σ ν) }
def Fact.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (f : Fact) : Fact :=
  { predicate := f.predicate.mapSyms σ ν }
def OpUnary.mapSyms (σ : UInt64 → UInt64) : OpUnary → OpUnary
  | .ffi name => .ffi (σ name) | u => u
def OpBinary.mapSyms (σ : UInt64 → UInt64) : OpBinary → OpBinary
  | .ffi name => .ffi (σ name) | b => b

mutual
  def Op.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) : Op → Op
    | .value t => .value (t.mapSyms σ ν) | .unary u => .unary (u.mapSyms σ)
    | .binary b => .binary (b.mapSyms σ)
    | .closure ps (.mk os) => .closure (ps.map ν) (Op.mapSymsList σ ν os).toArray
  termination_by op => sizeOf op
  def Op.mapSymsList (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) : List Op → List Op
    | [] => [] | op :: ops => Op.mapSyms σ ν op :: Op.mapSymsList σ ν ops
  termination_by l => sizeOf l
end

theorem Op.mapSymsList_eq_map (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (ops : List Op) :
    Op.mapSymsList σ ν ops = ops.map (Op.mapSyms σ ν) := by
  induction ops with | nil => simp [Op.mapSymsList] | cons o os ih => simp [Op.mapSymsList, ih]

def Expression.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (e : Expression) : Expression :=
  { ops := e.ops.map (Op.mapSyms σ ν) }
def Scope.mapSyms (κ : Int64 → Int64) : Scope → Scope
  | .authority => .authority | .previous => .previous | .publicKey idx => .publicKey (κ idx)
def Rule.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (κ : Int64 → Int64) (r : Rule) : Rule :=
  { head := r.head.mapSyms σ ν, body := r.body.map (Predicate.mapSyms σ ν),
    expressions := r.expressions.map (Expression.mapSyms σ ν), scopes := r.scopes.map (Scope.mapSyms κ) }
def Check.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (κ : Int64 → Int64) (c : Check) : Check :=
  { c with queries := c.queries.map (Rule.mapSyms σ ν κ) }
def Policy.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (κ : Int64 → Int64) (p : Policy) : Policy :=
  { p with queries := p.queries.map (Rule.mapSyms σ ν κ) }

end Biscuit.Datalog

namespace Biscuit.Format.Protobuf
open Biscuit.Datalog
def Block.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (κ : Int64 → Int64) (blk : Block) : Block :=
  { blk with
    facts := blk.facts.map (Fact.mapSyms σ ν)
    rules := blk.rules.map (Rule.mapSyms σ ν κ)
    checks := blk.checks.map (Check.mapSyms σ ν κ)
    scope := blk.scope.map (Scope.mapSyms κ) }
end Biscuit.Format.Protobuf

namespace Biscuit
open Biscuit.Datalog
def LoadedBlock.mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (κ : Int64 → Int64)
    (lb : LoadedBlock) : LoadedBlock :=
  { lb with
    facts := lb.facts.map (Fact.mapSyms σ ν)
    rules := lb.rules.map (Rule.mapSyms σ ν κ)
    checks := lb.checks.map (Check.mapSyms σ ν κ)
    scopes := lb.scopes.map (Scope.mapSyms κ) }
end Biscuit

namespace BiscuitProofs.Authorizer

open Biscuit Biscuit.Crypto Biscuit.Format Biscuit.Format.Protobuf Biscuit.Datalog
open BiscuitProofs.Crypto BiscuitProofs.Format BiscuitProofs.Datalog

private theorem u64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h)
private theorem u32_ext {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; exact congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq h)
private theorem i64_ext {a b : Int64} (h : a.toInt = b.toInt) : a = b := by
  cases a; cases b; exact congrArg Int64.ofBitVec (BitVec.eq_of_toInt_eq h)
private theorem int64_toInt_ofNat {n : Nat} (hn : n < 2 ^ 63) : (Int64.ofNat n).toInt = n := by
  have h1 : (Int64.ofNat n).toInt = (BitVec.ofNat 64 n).toInt := rfl
  rw [h1, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
private theorem scope_beq_eq_iff (a b : Scope) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqScope.beq]
private theorem array_forall_map_iff {α β : Type} (xs : Array α) (f : α → β) (P : β → Prop) :
    (∀ y ∈ (xs.map f).toList, P y) ↔ ∀ x ∈ xs.toList, P (f x) := by
  simp only [Array.toList_map, List.mem_map]
  exact ⟨fun h x hx => h (f x) ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-! ### 1. Validation & `RemapM` Combinators -/

theorem except_bind_ok_iff {ε α β : Type} (m : Except ε α) (f : α → Except ε β) (b : β) :
    (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by cases m <;> simp [Bind.bind, Except.bind]
private theorem except_unit_bind_ok_iff {ε β : Type} (m : Except ε Unit) (f : Unit → Except ε β) (b : β) :
    (m >>= f) = .ok b ↔ m = .ok () ∧ f () = .ok b := by cases m <;> simp [Bind.bind, Except.bind]

theorem validateArrayIdx_go_ok_iff {α ε : Type} (check : Nat → α → Except ε Unit) :
    ∀ (i : Nat) (xs : List α),
      validateArrayIdx.go check i xs = .ok () ↔
      ∀ (k : Nat) (hk : k < xs.length), check (i + k) xs[k] = .ok ()
  | _, [] => by simp [validateArrayIdx.go]
  | i, x :: xs => by
      simp only [validateArrayIdx.go, except_unit_bind_ok_iff, List.length_cons]
      rw [validateArrayIdx_go_ok_iff check (i + 1) xs]
      refine ⟨fun ⟨hc, hr⟩ k hk => ?_, fun h => ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩⟩
      · cases k with
        | zero => simpa using hc
        | succ k' => simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hr k' (by omega)
      · have h1 := h (k + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

theorem validateArrayIdx_ok_iff {α ε : Type} (xs : Array α) (check : Nat → α → Except ε Unit) :
    validateArrayIdx xs check = .ok () ↔ ∀ (j : Nat) (hj : j < xs.size), check j xs[j] = .ok () := by
  simpa [validateArrayIdx, Nat.zero_add, Array.length_toList, Array.getElem_toList] using
    validateArrayIdx_go_ok_iff check 0 xs.toList

private theorem validateArrayIdx_val_ok_iff {α : Type} (xs : Array α)
    (check : Nat → α → Except AuthError Unit) (val : α → Except ValidationError Unit)
    (hch : ∀ j x, check j x = .ok () ↔ val x = .ok ()) :
    validateArrayIdx xs check = .ok () ↔ ∀ x ∈ xs.toList, val x = .ok () := by
  rw [validateArrayIdx_ok_iff]
  refine ⟨fun h x hx => ?_, fun h j hj => (hch j xs[j]).mpr (h xs[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hj)))⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simpa [Array.getElem_toList] using (hch j xs[j]).mp (h j (by simpa using hj))

private theorem match_val_ok_iff (v : Except ValidationError Unit) (e : ValidationError → AuthError) :
    (match v with | .ok PUnit.unit => (pure () : Except AuthError Unit) | .error err => throw (e err)) = .ok () ↔
    v = .ok () := by
  cases v with | ok u => cases u; simp [pure, Except.pure] | error _ => simp [throw, throwThe, MonadExceptOf.throw]

theorem validateBlockVersion_ok_iff (blockIdx : Nat) (is3p : Bool) (blk : Protobuf.Block) :
    validateBlockVersion blockIdx is3p blk = .ok () ↔
    let ver := blk.version.getD 0
    minBlockVersion ≤ ver ∧ ver ≤ maxBlockVersion ∧ minVersionForBlock is3p blk ≤ ver := by
  unfold validateBlockVersion; dsimp only
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  split <;> rename_i h1
  · simp only [Bool.or_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt] at h1
    simp only [UInt32.le_iff_toNat_le, reduceCtorEq, false_iff]; omega
  · split <;> rename_i h2 <;>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt32.lt_iff_toNat_lt] at h1 <;>
      simp only [UInt32.lt_iff_toNat_lt] at h2
    · simp only [UInt32.le_iff_toNat_le, reduceCtorEq, false_iff]; omega
    · simp only [UInt32.le_iff_toNat_le, true_iff]; omega

theorem validateBlockVersion_ok_indep_idx {i j : Nat} {is3p : Bool} {blk : Protobuf.Block}
    (h : validateBlockVersion i is3p blk = .ok ()) : validateBlockVersion j is3p blk = .ok () :=
  (validateBlockVersion_ok_iff j is3p blk).mpr ((validateBlockVersion_ok_iff i is3p blk).mp h)

theorem validateBlockAst_ok_iff (blockIdx : Nat) (blk : Protobuf.Block) :
    validateBlockAst blockIdx blk = .ok () ↔
    (∀ f ∈ blk.facts.toList, f.validate = .ok ()) ∧
    (∀ r ∈ blk.rules.toList, r.validate = .ok ()) ∧
    (∀ c ∈ blk.checks.toList, c.validate = .ok ()) := by
  unfold validateBlockAst
  rw [except_unit_bind_ok_iff, except_unit_bind_ok_iff]
  refine and_congr (validateArrayIdx_val_ok_iff _ _ Fact.validate fun _ f => match_val_ok_iff f.validate _)
    (and_congr (validateArrayIdx_val_ok_iff _ _ Rule.validate fun _ r => match_val_ok_iff r.validate _)
      (validateArrayIdx_val_ok_iff _ _ Check.validate fun _ c => match_val_ok_iff c.validate _))

theorem validateBlockAst_ok_indep_idx {i j : Nat} {blk : Protobuf.Block}
    (h : validateBlockAst i blk = .ok ()) : validateBlockAst j blk = .ok () :=
  (validateBlockAst_ok_iff j blk).mpr ((validateBlockAst_ok_iff i blk).mp h)

theorem validateAuthorizerItems_ok_iff (scopes : Array Scope) (facts : Array Fact)
    (rules : Array Rule) (checks : Array Check) (policies : Array Policy) :
    validateAuthorizerItems scopes facts rules checks policies = .ok () ↔
    Scope.previous ∉ scopes.toList ∧
    (∀ f ∈ facts.toList, f.validate = .ok ()) ∧
    (∀ r ∈ rules.toList, r.validate = .ok ()) ∧
    (∀ c ∈ checks.toList, c.validate = .ok ()) ∧
    (∀ p ∈ policies.toList, p.validate = .ok ()) := by
  unfold validateAuthorizerItems
  have hprev : scopes.any (fun s => s == Scope.previous) = true ↔ Scope.previous ∈ scopes.toList := by
    rw [Array.any_eq_true]
    exact ⟨fun ⟨i, hi, h⟩ => (scope_beq_eq_iff .. |>.mp h) ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hi),
      fun hm => let ⟨i, hi, heq⟩ := List.getElem_of_mem hm
        ⟨i, by simpa using hi, (scope_beq_eq_iff ..).mpr (by rw [← Array.getElem_toList, heq])⟩⟩
  by_cases hp : scopes.any (fun s => s == Scope.previous) = true
  · simp [hp, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind, hprev.mp hp]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    rw [except_unit_bind_ok_iff, validateBlockAst_ok_iff]
    refine (and_congr Iff.rfl (validateArrayIdx_val_ok_iff policies _ Policy.validate
      (fun _ p => match_val_ok_iff p.validate _))).trans ?_
    have hnp : Scope.previous ∉ scopes.toList := fun hm => hp (hprev.mpr hm)
    simp [hnp, and_assoc]

theorem liftCrypto_run {m : Type → Type} [Monad m] {α : Type} (act : m (Except CryptoError α)) :
    (liftCrypto act).run = (do
      match ← act with | .ok a => pure (.ok a) | .error e => pure (.error (.crypto e))) := rfl

@[simp] theorem remapM_pure_run {α : Type} (a : α) (dst : SymbolTable) :
    (pure a : RemapM α).run dst = .ok (a, dst) := rfl
theorem remapM_bind_run {α β : Type} (m : RemapM α) (f : α → RemapM β) (dst : SymbolTable) :
    (m >>= f).run dst = (m.run dst >>= fun p => (f p.1).run p.2) := rfl
theorem remapM_map_run {α β : Type} (g : α → β) (m : RemapM α) (dst : SymbolTable) :
    (g <$> m).run dst = (m.run dst >>= fun p => .ok (g p.1, p.2)) := rfl
theorem remapM_bind_ok_iff {α β : Type} (m : RemapM α) (f : α → RemapM β) (dst dst'' : SymbolTable) (b : β) :
    (m >>= f).run dst = .ok (b, dst'') ↔ ∃ a dst', m.run dst = .ok (a, dst') ∧ (f a).run dst' = .ok (b, dst'') := by
  rw [remapM_bind_run]; cases m.run dst with | error _ => simp [Bind.bind, Except.bind] | ok p => cases p; simp [Bind.bind, Except.bind]
theorem remapM_map_ok_iff {α β : Type} (g : α → β) (m : RemapM α) (dst dst' : SymbolTable) (b : β) :
    (g <$> m).run dst = .ok (b, dst') ↔ ∃ a, m.run dst = .ok (a, dst') ∧ g a = b := by
  rw [remapM_map_run]; cases m.run dst with
  | error _ => simp [Bind.bind, Except.bind]
  | ok p => cases p; simp only [Bind.bind, Except.bind, Except.ok.injEq, Prod.mk.injEq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨_, ⟨rfl, h2⟩, h1⟩, fun ⟨_, ⟨h1, h2⟩, h3⟩ => by subst h1; exact ⟨h3, h2⟩⟩
theorem remapM_list_mapM {α β : Type} (f : α → RemapM β) :
    ∀ (xs : List α) (dst : SymbolTable), (xs.mapM f).run dst = match xs with
      | [] => .ok ([], dst) | x :: rest => (f x >>= fun y => (y :: ·) <$> rest.mapM f).run dst
  | [], _ => rfl | x :: rest, _ => by rw [List.mapM_cons]; simp only [map_eq_pure_bind]
theorem remapM_array_mapM {α β : Type} (f : α → RemapM β) (xs : Array α) (dst : SymbolTable) :
    (xs.mapM f).run dst = (List.toArray <$> xs.toList.mapM f).run dst := by rw [Array.mapM_eq_mapM_toList]

/-! ### 2. `SymbolTableWF`, Lookups, and Spec Maps -/

structure SymbolTableWF (st : SymbolTable) : Prop where
  defaults_eq : st.defaultSymbols = Biscuit.Format.defaultSymbols
  symbols_nodup : st.symbols.toList.Nodup
  symbols_disjoint_defaults : ∀ s ∈ st.symbols.toList, s ∉ Biscuit.Format.defaultSymbols.toList
  publicKeys_nodup : st.publicKeys.toList.Nodup

private theorem nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | x :: xs, hnd, i, j, hi, hj, heq => by
      obtain ⟨hnm, hrest⟩ := List.nodup_cons.mp hnd
      cases i with
      | zero => cases j with
        | zero => rfl
        | succ j' =>
            have hx : x = xs[j']'(by simp at hj; omega) := heq
            exact absurd (hx ▸ List.getElem_mem _) hnm
      | succ i' => cases j with
        | zero =>
            have hx : x = xs[i']'(by simp at hi; omega) := heq.symm
            exact absurd (hx ▸ List.getElem_mem _) hnm
        | succ j' => exact congrArg Nat.succ (nodup_getElem_inj xs hrest (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem findIdx?_eq_some_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    (arr : Array α) (hnd : arr.toList.Nodup) {i : Nat} (hi : i < arr.size) :
    arr.findIdx? (· == arr[i]) = some i := by
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨hi, by simp, fun j hj heq => ?_⟩
  have h1 := nodup_getElem_inj arr.toList hnd (i := j) (j := i) (by simp; omega) (by simp; omega)
    (by simpa [Array.getElem_toList] using beq_iff_eq.mp heq)
  omega

private theorem findIdx?_none_iff_not_mem {α : Type} [BEq α] [LawfulBEq α]
    (arr : Array α) (x : α) : arr.findIdx? (· == x) = none ↔ x ∉ arr.toList := by
  rw [Array.findIdx?_eq_none_iff]
  exact ⟨fun h hx => by have := h x (Array.mem_toList_iff.mp hx); simp at this,
    fun h y hy => by rw [beq_eq_false_iff_ne]; intro he; exact h (he ▸ Array.mem_toList_iff.mpr hy)⟩

private theorem nodup_push {α : Type} {arr : Array α} {x : α}
    (hnd : arr.toList.Nodup) (hnm : x ∉ arr.toList) : (arr.push x).toList.Nodup := by
  rw [Array.toList_push, List.nodup_append]
  exact ⟨hnd, List.nodup_singleton x, fun _ ha _ hb he => by simp at hb; subst hb; subst he; exact hnm ha⟩

private theorem defaultSymbols_list_nodup : Biscuit.Format.defaultSymbols.toList.Nodup := by
  have go : ∀ (l : List String), (∀ i j : Fin l.length, l[i] = l[j] → i = j) → l.Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
        intro hinj; refine List.nodup_cons.mpr ⟨fun hx => ?_, ih (fun i j he => ?_)⟩
        · obtain ⟨k, hk, he⟩ := List.getElem_of_mem hx
          exact Nat.succ_ne_zero k (congrArg Fin.val (hinj ⟨0, by simp⟩ ⟨k + 1, by simpa using hk⟩ he.symm)).symm
        · exact Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj ⟨i.1 + 1, by simp⟩ ⟨j.1 + 1, by simp⟩ he)))
  exact go _ (fun i j he => Fin.ext (congrArg Fin.val (defaultSymbols_nodup ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ he)))

private theorem intern_sizes (st : SymbolTable) (s : String) :
    st.symbols.size ≤ (st.intern s).1.symbols.size ∧ st.publicKeys.size ≤ (st.intern s).1.publicKeys.size := by
  unfold SymbolTable.intern; cases st.indexOf? s <;> simp
private theorem internPublicKey_sizes (st : SymbolTable) (pk : PublicKey) :
    st.symbols.size ≤ (st.internPublicKey pk).1.symbols.size ∧ st.publicKeys.size ≤ (st.internPublicKey pk).1.publicKeys.size := by
  unfold SymbolTable.internPublicKey; cases st.indexOfPublicKey? pk <;> simp

theorem SymbolTableWF.indexOf?_eq_none_iff {st : SymbolTable} (hwf : SymbolTableWF st) (s : String) :
    st.indexOf? s = none ↔ s ∉ defaultSymbols.toList ∧ s ∉ st.symbols.toList := by
  unfold SymbolTable.indexOf?; rw [hwf.defaults_eq]
  cases h1 : defaultSymbols.findIdx? (· == s) with
  | some _ => rw [Array.findIdx?_eq_some_iff_getElem] at h1
              simp [(beq_iff_eq.mp h1.2.1) ▸ Array.mem_toList_iff.mpr (Array.getElem_mem h1.1)]
  | none =>
      have hnd := (findIdx?_none_iff_not_mem defaultSymbols s).mp h1
      cases h2 : st.symbols.findIdx? (· == s) with
      | some _ => rw [Array.findIdx?_eq_some_iff_getElem] at h2
                  simp [hnd, (beq_iff_eq.mp h2.2.1) ▸ Array.mem_toList_iff.mpr (Array.getElem_mem h2.1)]
      | none => simp [hnd, (findIdx?_none_iff_not_mem st.symbols s).mp h2]

theorem SymbolTableWF.indexOf?_of_resolve? {st : SymbolTable} (hwf : SymbolTableWF st)
    {idx : UInt64} {s : String} (hres : st.resolve? idx = some s) : st.indexOf? s = some idx := by
  rw [SymbolTable.resolve?_eq_some_iff] at hres; rw [SymbolTable.indexOf?_eq_some_iff]
  rcases hres with ⟨_, hd⟩ | ⟨hge, hs⟩
  · obtain ⟨hi, hget⟩ := Array.getElem?_eq_some_iff.mp (hwf.defaults_eq ▸ hd)
    exact Or.inl ⟨idx.toNat, by rw [hwf.defaults_eq, ← hget]; exact findIdx?_eq_some_of_nodup _ defaultSymbols_list_nodup hi,
      u64_ext (by simp)⟩
  · obtain ⟨hi, hget⟩ := Array.getElem?_eq_some_iff.mp hs
    refine Or.inr ⟨by rw [hwf.defaults_eq, findIdx?_none_iff_not_mem]
                      exact hwf.symbols_disjoint_defaults s (hget ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hi)),
      idx.toNat - defaultSymbolOffset, by rw [← hget]; exact findIdx?_eq_some_of_nodup _ hwf.symbols_nodup hi,
      u64_ext (by rw [UInt64.toNat_ofNat', show defaultSymbolOffset + (idx.toNat - defaultSymbolOffset) = idx.toNat by omega,
        Nat.mod_eq_of_lt idx.toNat_lt_size])⟩

theorem SymbolTableWF.indexOf?_eq_some_resolve? {st : SymbolTable} (hwf : SymbolTableWF st)
    (hbound : defaultSymbolOffset + st.symbols.size ≤ UInt64.size)
    {s : String} {idx : UInt64} (hidx : st.indexOf? s = some idx) : st.resolve? idx = some s := by
  rw [SymbolTable.indexOf?_eq_some_iff] at hidx; rw [SymbolTable.resolve?_eq_some_iff]
  rcases hidx with ⟨i, hi, rfl⟩ | ⟨_, i, hi, rfl⟩
  · rw [Array.findIdx?_eq_some_iff_getElem] at hi
    have hdef : i < defaultSymbolOffset := Nat.lt_trans (by simpa [hwf.defaults_eq] using hi.1) defaultSymbols_lt_offset
    have hto : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hdef (by decide))
    exact Or.inl ⟨hto.symm ▸ hdef, by rw [hto, Array.getElem?_eq_getElem hi.1, beq_iff_eq.mp hi.2.1]⟩
  · rw [Array.findIdx?_eq_some_iff_getElem] at hi
    have hto : (defaultSymbolOffset + i).toUInt64.toNat = defaultSymbolOffset + i :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi.1 _) hbound)
    exact Or.inr ⟨by omega, by rw [hto, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem hi.1, beq_iff_eq.mp hi.2.1]⟩

theorem SymbolTableWF.resolve?_inj {st : SymbolTable} (hwf : SymbolTableWF st)
    {i j : UInt64} {s : String} (hi : st.resolve? i = some s) (hj : st.resolve? j = some s) : i = j :=
  Option.some.inj ((hwf.indexOf?_of_resolve? hi).symm.trans (hwf.indexOf?_of_resolve? hj))
theorem SymbolTableWF.intern_self_of_resolve? {st : SymbolTable} (hwf : SymbolTableWF st)
    {idx : UInt64} {s : String} (hres : st.resolve? idx = some s) : st.intern s = (st, idx) := by
  simp [SymbolTable.intern, hwf.indexOf?_of_resolve? hres]
theorem SymbolTableWF.empty : SymbolTableWF SymbolTable.empty :=
  ⟨rfl, List.nodup_nil, fun _ h => by simp [SymbolTable.empty] at h, List.nodup_nil⟩
theorem SymbolTableWF.intern {st : SymbolTable} (hwf : SymbolTableWF st) (s : String) :
    SymbolTableWF (st.intern s).1 := by
  unfold SymbolTable.intern; cases h : st.indexOf? s with
  | some _ => exact hwf
  | none =>
      obtain ⟨hnd, hnm⟩ := (hwf.indexOf?_eq_none_iff s).mp h
      refine ⟨hwf.defaults_eq, nodup_push hwf.symbols_nodup hnm, fun x hx => ?_, hwf.publicKeys_nodup⟩
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (hwf.symbols_disjoint_defaults x) (fun e => e ▸ hnd)
theorem SymbolTableWF.internPublicKey {st : SymbolTable} (hwf : SymbolTableWF st) (pk : PublicKey) :
    SymbolTableWF (st.internPublicKey pk).1 := by
  unfold SymbolTable.internPublicKey; cases h : st.indexOfPublicKey? pk with
  | some _ => exact hwf
  | none => exact ⟨hwf.defaults_eq, hwf.symbols_nodup, hwf.symbols_disjoint_defaults,
      nodup_push hwf.publicKeys_nodup ((findIdx?_none_iff_not_mem st.publicKeys pk).mp h)⟩
theorem SymbolTableWF.intern_resolve? {st : SymbolTable} (hwf : SymbolTableWF st)
    (hbound : defaultSymbolOffset + st.symbols.size < UInt64.size) (s : String) :
    (st.intern s).1.resolve? (st.intern s).2 = some s :=
  resolve_intern_self st s (by rw [hwf.defaults_eq]; exact Nat.le_of_lt defaultSymbols_lt_offset) hbound
theorem SymbolTableWF.intern_indexOf? {st : SymbolTable} (hwf : SymbolTableWF st)
    (hbound : defaultSymbolOffset + st.symbols.size < UInt64.size) (s : String) :
    (st.intern s).1.indexOf? s = some (st.intern s).2 :=
  (hwf.intern s).indexOf?_of_resolve? (hwf.intern_resolve? hbound s)
theorem SymbolTableWF.indexOf?_preserves_of_extends {st₁ st₂ : SymbolTable}
    (hwf1 : SymbolTableWF st₁) (hwf2 : SymbolTableWF st₂) (hext : SymbolTableExtends st₁ st₂)
    (hbound1 : defaultSymbolOffset + st₁.symbols.size ≤ UInt64.size)
    {s : String} {idx : UInt64} (h : st₁.indexOf? s = some idx) : st₂.indexOf? s = some idx :=
  hwf2.indexOf?_of_resolve? (hext idx s (hwf1.indexOf?_eq_some_resolve? hbound1 h))
theorem SymbolTableWF.indexOfPublicKey?_of_resolvePublicKey? {st : SymbolTable}
    (hwf : SymbolTableWF st) {idx : Nat} {pk : PublicKey}
    (hres : st.resolvePublicKey? idx = some pk) : st.indexOfPublicKey? pk = some idx := by
  obtain ⟨hi, hget⟩ := Array.getElem?_eq_some_iff.mp hres
  exact hget ▸ findIdx?_eq_some_of_nodup st.publicKeys hwf.publicKeys_nodup hi
theorem SymbolTableWF.indexOfPublicKey?_eq_some_resolvePublicKey? {st : SymbolTable}
    {pk : PublicKey} {idx : Nat} (hidx : st.indexOfPublicKey? pk = some idx) :
    st.resolvePublicKey? idx = some pk := by
  rw [SymbolTable.indexOfPublicKey?, Array.findIdx?_eq_some_iff_getElem] at hidx
  simp [SymbolTable.resolvePublicKey?, Array.getElem?_eq_getElem hidx.1, beq_iff_eq.mp hidx.2.1]
theorem SymbolTableWF.resolvePublicKey?_inj {st : SymbolTable} (hwf : SymbolTableWF st)
    {i j : Nat} {pk : PublicKey}
    (hi : st.resolvePublicKey? i = some pk) (hj : st.resolvePublicKey? j = some pk) : i = j :=
  Option.some.inj ((hwf.indexOfPublicKey?_of_resolvePublicKey? hi).symm.trans (hwf.indexOfPublicKey?_of_resolvePublicKey? hj))
theorem SymbolTableWF.internPublicKey_self_of_resolvePublicKey? {st : SymbolTable}
    (hwf : SymbolTableWF st) {idx : Nat} {pk : PublicKey}
    (hres : st.resolvePublicKey? idx = some pk) : st.internPublicKey pk = (st, idx) := by
  simp [SymbolTable.internPublicKey, hwf.indexOfPublicKey?_of_resolvePublicKey? hres]
theorem SymbolTableWF.internPublicKey_resolvePublicKey? (st : SymbolTable) (pk : PublicKey) :
    (st.internPublicKey pk).1.resolvePublicKey? (st.internPublicKey pk).2 = some pk := by
  unfold SymbolTable.internPublicKey; cases h : st.indexOfPublicKey? pk with
  | some _ => exact SymbolTableWF.indexOfPublicKey?_eq_some_resolvePublicKey? h
  | none => simp [SymbolTable.resolvePublicKey?]
theorem SymbolTableWF.indexOfPublicKey?_preserves_of_extendsFull {st₁ st₂ : SymbolTable}
    (hwf2 : SymbolTableWF st₂) (hext : SymbolTableExtendsFull st₁ st₂)
    {pk : PublicKey} {idx : Nat} (h : st₁.indexOfPublicKey? pk = some idx) :
    st₂.indexOfPublicKey? pk = some idx :=
  hwf2.indexOfPublicKey?_of_resolvePublicKey? (hext.2 idx pk (SymbolTableWF.indexOfPublicKey?_eq_some_resolvePublicKey? h))

private theorem list_foldlM_wf {α : Type} (step : SymbolTable → α → Except SymbolError SymbolTable)
    (hstep : ∀ a x b, SymbolTableWF a → step a x = .ok b → SymbolTableWF b) :
    ∀ (l : List α) (st st' : SymbolTable),
      SymbolTableWF st → l.foldlM (init := st) step = .ok st' → SymbolTableWF st'
  | [], _, _, hwf, h => by simp [Pure.pure, Except.pure] at h; exact h ▸ hwf
  | x :: xs, st, st', hwf, h => by
      simp only [List.foldlM_cons, except_bind_ok_iff] at h
      obtain ⟨mid, h1, h2⟩ := h; exact list_foldlM_wf step hstep xs mid st' (hstep st x mid hwf h1) h2

theorem SymbolTableWF.appendBlockSymbols {st st' : SymbolTable} {syms : Array String}
    (hwf : SymbolTableWF st) (h : st.appendBlockSymbols syms = .ok st') : SymbolTableWF st' := by
  unfold SymbolTable.appendBlockSymbols at h; rw [← Array.foldlM_toList] at h
  refine list_foldlM_wf _ (fun a s b ha hb => ?_) syms.toList st st' hwf h
  cases hi : a.indexOf? s with
  | some _ => simp [hi] at hb
  | none =>
      simp only [hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hb
      subst hb; obtain ⟨hnd, hnm⟩ := (ha.indexOf?_eq_none_iff s).mp hi
      refine ⟨ha.defaults_eq, nodup_push ha.symbols_nodup hnm, fun x hx => ?_, ha.publicKeys_nodup⟩
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (ha.symbols_disjoint_defaults x) (fun e => e ▸ hnd)

theorem SymbolTableWF.appendBlockPublicKeys {st st' : SymbolTable} {pks : Array PublicKey}
    (hwf : SymbolTableWF st) (h : st.appendBlockPublicKeys pks = .ok st') : SymbolTableWF st' := by
  unfold SymbolTable.appendBlockPublicKeys at h; rw [← Array.foldlM_toList] at h
  refine list_foldlM_wf _ (fun a pk b ha hb => ?_) pks.toList st st' hwf h
  cases hi : a.indexOfPublicKey? pk with
  | some _ => simp [hi] at hb
  | none =>
      simp only [hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hb
      subst hb; exact ⟨ha.defaults_eq, ha.symbols_nodup, ha.symbols_disjoint_defaults,
        nodup_push ha.publicKeys_nodup ((findIdx?_none_iff_not_mem a.publicKeys pk).mp hi)⟩

theorem SymbolTableWF.extendBlock {st st' : SymbolTable} {syms : Array String} {pks : Array PublicKey}
    (hwf : SymbolTableWF st) (h : st.extendBlock syms pks = .ok st') : SymbolTableWF st' := by
  unfold SymbolTable.extendBlock at h; rw [except_bind_ok_iff] at h
  obtain ⟨st1, h1, h2⟩ := h; exact (hwf.appendBlockSymbols h1).appendBlockPublicKeys h2
theorem SymbolTableWF.isolated {syms : Array String} {pks : Array PublicKey} {st : SymbolTable}
    (h : SymbolTable.isolated syms pks = .ok st) : SymbolTableWF st := SymbolTableWF.empty.extendBlock h
theorem SymbolTableWF.forBlock {tokenSt nextSt blkSt : SymbolTable} {is3p : Bool}
    {syms : Array String} {pks : Array PublicKey}
    (hwf : SymbolTableWF tokenSt) (h : tokenSt.forBlock is3p syms pks = .ok (nextSt, blkSt)) :
    SymbolTableWF nextSt ∧ SymbolTableWF blkSt := by
  unfold SymbolTable.forBlock at h; cases is3p <;> simp only [Bool.false_eq_true, ↓reduceIte,
    except_bind_ok_iff, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  · obtain ⟨_, he, rfl, rfl⟩ := h; exact ⟨hwf.extendBlock he, hwf.extendBlock he⟩
  · obtain ⟨_, hi, rfl, rfl⟩ := h; exact ⟨hwf, SymbolTableWF.isolated hi⟩

theorem SymbolTableWF.isolated_self {st : SymbolTable} (hwf : SymbolTableWF st) :
    SymbolTable.isolated st.symbols st.publicKeys = .ok st := by
  have hsyms : ∀ (l : List String) (acc : SymbolTable), acc.defaultSymbols = defaultSymbols → l.Nodup →
      (∀ s ∈ l, s ∉ defaultSymbols.toList) → (∀ s ∈ l, s ∉ acc.symbols.toList) →
      l.foldlM (m := Except SymbolError) (init := acc) (fun a s =>
        if (a.indexOf? s).isSome then .error (.symbolOverlap s)
        else .ok { a with symbols := a.symbols.push s }) =
      .ok { acc with symbols := acc.symbols ++ l.toArray } := by
    intro l; induction l with
    | nil => intro _ _ _ _ _; simp [pure, Except.pure]
    | cons s rest ih =>
        intro acc hd hnd hdisj hnm; obtain ⟨hs, hrest⟩ := List.nodup_cons.mp hnd
        have hnone : acc.indexOf? s = none := by
          unfold SymbolTable.indexOf?; rw [hd,
            (findIdx?_none_iff_not_mem _ s).mpr (hdisj s (List.mem_cons_self ..)),
            (findIdx?_none_iff_not_mem _ s).mpr (hnm s (List.mem_cons_self ..))]
        simp only [List.foldlM_cons, hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
        refine (ih { acc with symbols := acc.symbols.push s } hd hrest
          (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
          (fun x hx hx' => by rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
                              exact hx'.elim (hnm x (List.mem_cons_of_mem _ hx)) (fun e => hs (e ▸ hx)))).trans ?_
        congr 1; cases acc; dsimp only; congr 1; apply Array.ext_iff.mpr; simp
  have hpks : ∀ (l : List PublicKey) (acc : SymbolTable), l.Nodup → (∀ pk ∈ l, pk ∉ acc.publicKeys.toList) →
      l.foldlM (m := Except SymbolError) (init := acc) (fun a pk =>
        if (a.indexOfPublicKey? pk).isSome then .error .publicKeyOverlap
        else .ok { a with publicKeys := a.publicKeys.push pk }) =
      .ok { acc with publicKeys := acc.publicKeys ++ l.toArray } := by
    intro l; induction l with
    | nil => intro _ _ _; simp [pure, Except.pure]
    | cons pk rest ih =>
        intro acc hnd hnm; obtain ⟨hp, hrest⟩ := List.nodup_cons.mp hnd
        have hnone : acc.indexOfPublicKey? pk = none := (findIdx?_none_iff_not_mem _ pk).mpr (hnm pk (List.mem_cons_self ..))
        simp only [List.foldlM_cons, hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
        refine (ih { acc with publicKeys := acc.publicKeys.push pk } hrest
          (fun x hx hx' => by rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
                              exact hx'.elim (hnm x (List.mem_cons_of_mem _ hx)) (fun e => hp (e ▸ hx)))).trans ?_
        congr 1; cases acc; dsimp only; congr 1; apply Array.ext_iff.mpr; simp
  unfold SymbolTable.isolated SymbolTable.extendBlock SymbolTable.appendBlockSymbols SymbolTable.appendBlockPublicKeys
  rw [← Array.foldlM_toList, hsyms st.symbols.toList SymbolTable.empty rfl hwf.symbols_nodup
    hwf.symbols_disjoint_defaults (by simp [SymbolTable.empty])]
  simp only [Bind.bind, Except.bind]
  rw [← Array.foldlM_toList, hpks st.publicKeys.toList _ hwf.publicKeys_nodup (by simp [SymbolTable.empty])]
  have hd := hwf.defaults_eq; cases st; simp [SymbolTable.empty] at hd ⊢; exact hd.symm

def symMapFn (src dst : SymbolTable) (idx : UInt64) : UInt64 :=
  match src.resolve? idx with | some s => (dst.indexOf? s).getD idx | none => idx
def varMapFn (src dst : SymbolTable) (id : UInt32) : UInt32 :=
  match src.resolve? id.toUInt64 with
  | some s => ((dst.indexOf? s).getD id.toUInt64).toUInt32 | none => id
def pkMapFn (src dst : SymbolTable) (idx : Int64) : Int64 :=
  if idx.toInt < 0 then idx
  else match src.resolvePublicKey? idx.toInt.toNat with
  | some pk => Int64.ofNat ((dst.indexOfPublicKey? pk).getD idx.toInt.toNat) | none => idx

def SymMappedIn (src dst : SymbolTable) (idx : UInt64) : Prop :=
  ∃ s, src.resolve? idx = some s ∧ (dst.indexOf? s).isSome
def VarMappedIn (src dst : SymbolTable) (id : UInt32) : Prop :=
  (∃ s, src.resolve? id.toUInt64 = some s ∧ (dst.indexOf? s).isSome) ∨
  (src.resolve? id.toUInt64 = none ∧ id.toNat < defaultSymbolOffset)
def PkMappedIn (src dst : SymbolTable) (idx : Int64) : Prop :=
  ¬ idx.toInt < 0 ∧ ∃ pk, src.resolvePublicKey? idx.toInt.toNat = some pk ∧ (dst.indexOfPublicKey? pk).isSome
def InjOnPred {α β : Type} (P : α → Prop) (f : α → β) : Prop :=
  ∀ a b, P a → P b → f a = f b → a = b

theorem symMapFn_injOn {src dst : SymbolTable} (hsrc : SymbolTableWF src) (hdst : SymbolTableWF dst)
    (hbound : defaultSymbolOffset + dst.symbols.size ≤ UInt64.size) :
    InjOnPred (SymMappedIn src dst) (symMapFn src dst) := by
  intro a b ⟨sa, hsa, hda⟩ ⟨sb, hsb, hdb⟩ heq
  obtain ⟨ia, hia⟩ := Option.isSome_iff_exists.mp hda; obtain ⟨ib, hib⟩ := Option.isSome_iff_exists.mp hdb
  simp only [symMapFn, hsa, hsb, hia, hib, Option.getD_some] at heq
  exact hsrc.resolve?_inj hsa (Option.some.inj ((hdst.indexOf?_eq_some_resolve? hbound hia).symm.trans
    (heq ▸ hdst.indexOf?_eq_some_resolve? hbound hib)) ▸ hsb)

private theorem indexOf?_lt_of_bound {dst : SymbolTable} (hdst : SymbolTableWF dst)
    (hbound : defaultSymbolOffset + dst.symbols.size ≤ UInt32.size)
    {s : String} {i : UInt64} (hi : dst.indexOf? s = some i) : i.toNat < UInt32.size := by
  rw [SymbolTable.indexOf?_eq_some_iff] at hi
  rcases hi with ⟨k, hk, rfl⟩ | ⟨_, k, hk, rfl⟩
  · have h1 := Nat.lt_trans (by simpa [hdst.defaults_eq] using (Array.findIdx?_eq_some_iff_getElem.mp hk).1) defaultSymbols_lt_offset
    rw [show k.toUInt64.toNat = k from Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))]; exact Nat.lt_trans h1 (by decide)
  · have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Array.findIdx?_eq_some_iff_getElem.mp hk).1 _) hbound
    rwa [show (defaultSymbolOffset + k).toUInt64.toNat = defaultSymbolOffset + k from Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]

theorem varMapFn_injOn {src dst : SymbolTable} (hsrc : SymbolTableWF src) (hdst : SymbolTableWF dst)
    (hbound : defaultSymbolOffset + dst.symbols.size ≤ UInt32.size) :
    InjOnPred (VarMappedIn src dst) (varMapFn src dst) := by
  have hb64 : defaultSymbolOffset + dst.symbols.size ≤ UInt64.size := Nat.le_trans hbound (by decide)
  have hcross : ∀ {a b : UInt32} {sa : String}, src.resolve? a.toUInt64 = some sa → (dst.indexOf? sa).isSome →
      src.resolve? b.toUInt64 = none → b.toNat < defaultSymbolOffset → varMapFn src dst a = varMapFn src dst b → False := by
    intro a b sa hsa hda hnb hltb heq
    obtain ⟨ia, hia⟩ := Option.isSome_iff_exists.mp hda
    simp only [varMapFn, hsa, hnb, hia, Option.getD_some] at heq
    have heqN : ia.toNat = b.toNat := by
      have := congrArg UInt32.toNat heq; rwa [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (indexOf?_lt_of_bound hdst hbound hia)] at this
    rcases (SymbolTable.resolve?_eq_some_iff ..).mp (hdst.indexOf?_eq_some_resolve? hb64 hia) with ⟨_, hd⟩ | ⟨hge, _⟩
    · have : src.resolve? b.toUInt64 = some sa := (SymbolTable.resolve?_eq_some_iff ..).mpr
        (Or.inl ⟨by simpa using hltb, by simpa [hsrc.defaults_eq, ← hdst.defaults_eq, heqN] using hd⟩)
      rw [hnb] at this; cases this
    · omega
  intro a b ha hb heq
  rcases ha with ⟨sa, hsa, hda⟩ | ⟨hna, hlta⟩ <;> rcases hb with ⟨sb, hsb, hdb⟩ | ⟨hnb, hltb⟩
  · obtain ⟨ia, hia⟩ := Option.isSome_iff_exists.mp hda; obtain ⟨ib, hib⟩ := Option.isSome_iff_exists.mp hdb
    simp only [varMapFn, hsa, hsb, hia, hib, Option.getD_some] at heq
    have hiab : ia = ib := u64_ext (by
      have := congrArg UInt32.toNat heq
      rwa [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
        Nat.mod_eq_of_lt (indexOf?_lt_of_bound hdst hbound hia),
        Nat.mod_eq_of_lt (indexOf?_lt_of_bound hdst hbound hib)] at this)
    have h64 := hsrc.resolve?_inj hsa (Option.some.inj ((hdst.indexOf?_eq_some_resolve? hb64 hia).symm.trans
      (hiab ▸ hdst.indexOf?_eq_some_resolve? hb64 hib)) ▸ hsb)
    exact u32_ext (by have := congrArg UInt64.toNat h64; rwa [UInt32.toNat_toUInt64, UInt32.toNat_toUInt64] at this)
  · exact False.elim (hcross hsa hda hnb hltb heq)
  · exact False.elim (hcross hsb hdb hna hlta heq.symm)
  · simpa [varMapFn, hna, hnb] using heq

theorem pkMapFn_injOn {src dst : SymbolTable} (hsrc : SymbolTableWF src)
    (hbound : dst.publicKeys.size ≤ 2 ^ 63) : InjOnPred (PkMappedIn src dst) (pkMapFn src dst) := by
  intro a b ⟨hna, pka, hpa, hda⟩ ⟨hnb, pkb, hpb, hdb⟩ heq
  obtain ⟨ia, hia⟩ := Option.isSome_iff_exists.mp hda; obtain ⟨ib, hib⟩ := Option.isSome_iff_exists.mp hdb
  simp only [pkMapFn, hna, hnb, ↓reduceIte, hpa, hpb, hia, hib, Option.getD_some] at heq
  have hlt : ∀ {pk i}, dst.indexOfPublicKey? pk = some i → i < 2 ^ 63 := fun h => by
    have := (Array.findIdx?_eq_some_iff_getElem.mp h).1; omega
  have hiab : ia = ib := by have := congrArg Int64.toInt heq; rw [int64_toInt_ofNat (hlt hia), int64_toInt_ofNat (hlt hib)] at this; omega
  have hnat := hsrc.resolvePublicKey?_inj hpa (Option.some.inj ((SymbolTableWF.indexOfPublicKey?_eq_some_resolvePublicKey? hia).symm.trans
    (hiab ▸ SymbolTableWF.indexOfPublicKey?_eq_some_resolvePublicKey? hib)) ▸ hpb)
  exact i64_ext (by omega)

/-! ### 3. `*RemapOk` Predicates & Parameterized `RemapSpec` -/

def ScopeRemapOk (src : SymbolTable) : Scope → Prop
  | .authority | .previous => True
  | .publicKey idx => ¬ idx.toInt < 0 ∧ (src.resolvePublicKey? idx.toInt.toNat).isSome
def MapKeyRemapOk (src : SymbolTable) : MapKey → Prop
  | .integer _ => True | .string sym => (src.resolve? sym).isSome
mutual
  def TermRemapOk (src : SymbolTable) : Term → Prop
    | .variable id => (src.resolve? id.toUInt64).isSome ∨ id.toNat < defaultSymbolOffset
    | .string sym => (src.resolve? sym).isSome
    | .set (.mk xs) | .array (.mk xs) => TermListRemapOk src xs
    | .map (.mk xs) => MapEntriesRemapOk src xs | _ => True
  def TermListRemapOk (src : SymbolTable) : List Term → Prop
    | [] => True | x :: xs => TermRemapOk src x ∧ TermListRemapOk src xs
  def MapEntriesRemapOk (src : SymbolTable) : List (MapKey × Term) → Prop
    | [] => True | (k, v) :: xs => MapKeyRemapOk src k ∧ TermRemapOk src v ∧ MapEntriesRemapOk src xs
end
def PredicateRemapOk (src : SymbolTable) (p : Predicate) : Prop :=
  (src.resolve? p.name).isSome ∧ TermListRemapOk src p.terms.toList
def FactRemapOk (src : SymbolTable) (f : Fact) : Prop := PredicateRemapOk src f.predicate
def OpUnaryRemapOk (src : SymbolTable) : OpUnary → Prop
  | .ffi name => (src.resolve? name).isSome | _ => True
def OpBinaryRemapOk (src : SymbolTable) : OpBinary → Prop
  | .ffi name => (src.resolve? name).isSome | _ => True
mutual
  def OpRemapOk (src : SymbolTable) : Op → Prop
    | .value t => TermRemapOk src t
    | .unary u => OpUnaryRemapOk src u | .binary b => OpBinaryRemapOk src b
    | .closure ps (.mk os) =>
        (∀ p ∈ ps.toList, (src.resolve? p.toUInt64).isSome ∨ p.toNat < defaultSymbolOffset) ∧ OpListRemapOk src os
  def OpListRemapOk (src : SymbolTable) : List Op → Prop
    | [] => True | op :: ops => OpRemapOk src op ∧ OpListRemapOk src ops
end
def ExpressionRemapOk (src : SymbolTable) (e : Expression) : Prop := OpListRemapOk src e.ops.toList
def RuleRemapOk (src : SymbolTable) (r : Rule) : Prop :=
  PredicateRemapOk src r.head ∧ (∀ p ∈ r.body.toList, PredicateRemapOk src p) ∧
  (∀ e ∈ r.expressions.toList, ExpressionRemapOk src e) ∧ (∀ s ∈ r.scopes.toList, ScopeRemapOk src s)
def CheckRemapOk (src : SymbolTable) (c : Check) : Prop := ∀ q ∈ c.queries.toList, RuleRemapOk src q
def PolicyRemapOk (src : SymbolTable) (p : Policy) : Prop := ∀ q ∈ p.queries.toList, RuleRemapOk src q
def BlockRemapOk (src : SymbolTable) (blk : Protobuf.Block) : Prop :=
  (∀ f ∈ blk.facts.toList, FactRemapOk src f) ∧ (∀ r ∈ blk.rules.toList, RuleRemapOk src r) ∧
  (∀ c ∈ blk.checks.toList, CheckRemapOk src c) ∧ (∀ s ∈ blk.scope.toList, ScopeRemapOk src s)
def LoadedBlockRemapOk (src : SymbolTable) (lb : LoadedBlock) : Prop :=
  (∀ f ∈ lb.facts.toList, FactRemapOk src f) ∧ (∀ r ∈ lb.rules.toList, RuleRemapOk src r) ∧
  (∀ c ∈ lb.checks.toList, CheckRemapOk src c) ∧ (∀ s ∈ lb.scopes.toList, ScopeRemapOk src s)

private theorem varOk_mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {v : UInt32}
    (h : (s₁.resolve? v.toUInt64).isSome ∨ v.toNat < defaultSymbolOffset) :
    (s₂.resolve? v.toUInt64).isSome ∨ v.toNat < defaultSymbolOffset := h.imp (SymOk.mono he.1) id
theorem ScopeRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {s : Scope}
    (h : ScopeRemapOk s₁ s) : ScopeRemapOk s₂ s := by
  cases s with | authority | previous => trivial | publicKey _ => exact ⟨h.1, by rw [← resolvePublicKey?_eq_of_extendsFull he h.2]; exact h.2⟩
theorem MapKeyRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {k : MapKey}
    (h : MapKeyRemapOk s₁ k) : MapKeyRemapOk s₂ k := by
  cases k with | integer _ => trivial | string _ => exact SymOk.mono he.1 h
mutual
  theorem TermRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) :
      ∀ {t : Term}, TermRemapOk s₁ t → TermRemapOk s₂ t
    | .variable _, h => varOk_mono he h | .string _, h => SymOk.mono he.1 h
    | .set (.mk xs), h => TermListRemapOk.mono he (xs := xs) h
    | .array (.mk xs), h => TermListRemapOk.mono he (xs := xs) h
    | .map (.mk xs), h => MapEntriesRemapOk.mono he (xs := xs) h
    | .integer _, _ | .date _, _ | .bytes _, _ | .bool _, _ | .null, _ => trivial
  theorem TermListRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) :
      ∀ {xs : List Term}, TermListRemapOk s₁ xs → TermListRemapOk s₂ xs
    | [], _ => trivial | _ :: _, ⟨a, b⟩ => ⟨TermRemapOk.mono he a, TermListRemapOk.mono he b⟩
  theorem MapEntriesRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) :
      ∀ {xs : List (MapKey × Term)}, MapEntriesRemapOk s₁ xs → MapEntriesRemapOk s₂ xs
    | [], _ => trivial | (_, _) :: _, ⟨k, v, r⟩ => ⟨MapKeyRemapOk.mono he k, TermRemapOk.mono he v, MapEntriesRemapOk.mono he r⟩
end
private theorem OpUnaryRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {u : OpUnary}
    (h : OpUnaryRemapOk s₁ u) : OpUnaryRemapOk s₂ u := by cases u <;> first | exact SymOk.mono he.1 h | exact trivial
private theorem OpBinaryRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {b : OpBinary}
    (h : OpBinaryRemapOk s₁ b) : OpBinaryRemapOk s₂ b := by cases b <;> first | exact SymOk.mono he.1 h | exact trivial
mutual
  theorem OpRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) :
      ∀ {op : Op}, OpRemapOk s₁ op → OpRemapOk s₂ op
    | .value _, h => TermRemapOk.mono he h | .unary _, h => OpUnaryRemapOk.mono he h
    | .binary _, h => OpBinaryRemapOk.mono he h
    | .closure _ (.mk os), ⟨hps, hos⟩ => ⟨fun p hp => varOk_mono he (hps p hp), OpListRemapOk.mono he (ops := os) hos⟩
  theorem OpListRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) :
      ∀ {ops : List Op}, OpListRemapOk s₁ ops → OpListRemapOk s₂ ops
    | [], _ => trivial | _ :: _, ⟨a, b⟩ => ⟨OpRemapOk.mono he a, OpListRemapOk.mono he b⟩
end
theorem PredicateRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {p : Predicate}
    (h : PredicateRemapOk s₁ p) : PredicateRemapOk s₂ p := ⟨SymOk.mono he.1 h.1, TermListRemapOk.mono he h.2⟩
theorem FactRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {f : Fact}
    (h : FactRemapOk s₁ f) : FactRemapOk s₂ f := PredicateRemapOk.mono he h
theorem ExpressionRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {e : Expression}
    (h : ExpressionRemapOk s₁ e) : ExpressionRemapOk s₂ e := OpListRemapOk.mono he h
theorem RuleRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {r : Rule}
    (h : RuleRemapOk s₁ r) : RuleRemapOk s₂ r :=
  ⟨PredicateRemapOk.mono he h.1, fun p hp => PredicateRemapOk.mono he (h.2.1 p hp),
   fun e he' => ExpressionRemapOk.mono he (h.2.2.1 e he'), fun s hs => ScopeRemapOk.mono he (h.2.2.2 s hs)⟩
theorem CheckRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {c : Check}
    (h : CheckRemapOk s₁ c) : CheckRemapOk s₂ c := fun q hq => RuleRemapOk.mono he (h q hq)
theorem PolicyRemapOk.mono {s₁ s₂ : SymbolTable} (he : SymbolTableExtendsFull s₁ s₂) {p : Policy}
    (h : PolicyRemapOk s₁ p) : PolicyRemapOk s₂ p := fun q hq => RuleRemapOk.mono he (h q hq)

private abbrev TableStep (d d' : SymbolTable) : Prop :=
  SymbolTableExtendsFull d d' ∧ d.symbols.size ≤ d'.symbols.size ∧ d.publicKeys.size ≤ d'.publicKeys.size
private abbrev TableBounds (st : SymbolTable) : Prop :=
  defaultSymbolOffset + st.symbols.size ≤ UInt32.size ∧ st.publicKeys.size ≤ 2 ^ 63

/-- Unified `RemapM` specification: domain `P`, append-only `TableStep`, `SymbolTableWF`,
    target `*RemapOk`, exact `mapSyms` equality on bounded extensions, and self-identity. -/
private structure RemapSpec {α : Type} (src : SymbolTable) (m : RemapM α) (P : Prop)
    (selfVal : α) (spec : (UInt64 → UInt64) → (UInt32 → UInt32) → (Int64 → Int64) → α)
    (okDst : SymbolTable → α → Prop) : Prop where
  sound : ∀ {dst a dst'}, m.run dst = .ok (a, dst') →
    P ∧ TableStep dst dst' ∧
    (SymbolTableWF dst → SymbolTableWF dst' ∧
      (TableBounds dst' → okDst dst' a ∧
       ∀ dstF, SymbolTableWF dstF → SymbolTableExtendsFull dst' dstF → TableBounds dstF →
         a = spec (symMapFn src dstF) (varMapFn src dstF) (pkMapFn src dstF)))
  total : ∀ dst, P → ∃ a dst', m.run dst = .ok (a, dst')
  self  : SymbolTableWF src → P → m.run src = .ok (selfVal, src)

private theorem remapSpec_pure {α : Type} (src : SymbolTable) (a : α)
    {okDst : SymbolTable → α → Prop} (hok : ∀ st, okDst st a) :
    RemapSpec src (pure a) True a (fun _ _ _ => a) okDst :=
  ⟨fun h => by
      simp only [remapM_pure_run, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨trivial, ⟨SymbolTableExtendsFull.refl _, Nat.le_refl _, Nat.le_refl _⟩,
        fun hwf => ⟨hwf, fun _ => ⟨hok _, fun _ _ _ _ => rfl⟩⟩⟩,
   fun dst _ => ⟨a, dst, rfl⟩, fun _ _ => rfl⟩

private theorem remapSpec_map {α β : Type} {src : SymbolTable} {m : RemapM α} {P : Prop} {a₀ : α}
    {specA : _ → _ → _ → α} {okA : SymbolTable → α → Prop} {okB : SymbolTable → β → Prop}
    (g : α → β) (hm : RemapSpec src m P a₀ specA okA) (hok : ∀ st a, okA st a → okB st (g a)) :
    RemapSpec src (g <$> m) P (g a₀) (fun σ ν κ => g (specA σ ν κ)) okB :=
  ⟨fun {dst b dst'} h => by
      obtain ⟨a, ha, rfl⟩ := (remapM_map_ok_iff g m dst dst' b).mp h
      obtain ⟨hp, hs, hwf⟩ := hm.sound ha
      exact ⟨hp, hs, fun hwd => let ⟨hwd', hb⟩ := hwf hwd
        ⟨hwd', fun ht => let ⟨ho, hsp⟩ := hb ht
          ⟨hok dst' a ho, fun dF hwF heF htF => congrArg g (hsp dF hwF heF htF)⟩⟩⟩,
   fun dst hp => let ⟨a, d', ha⟩ := hm.total dst hp; ⟨g a, d', (remapM_map_ok_iff ..).mpr ⟨a, ha, rfl⟩⟩,
   fun hwf hp => (remapM_map_ok_iff ..).mpr ⟨a₀, hm.self hwf hp, rfl⟩⟩

private theorem remapSpec_bind2 {α β γ : Type} {src : SymbolTable}
    {m : RemapM α} {f : α → RemapM β} (g : α → β → γ) {P Q : Prop} {a₀ : α} {b₀ : β}
    {specA : _ → _ → _ → α} {specB : _ → _ → _ → β}
    {okA : SymbolTable → α → Prop} {okB : SymbolTable → β → Prop} {okC : SymbolTable → γ → Prop}
    (hm : RemapSpec src m P a₀ specA okA) (hf : ∀ a, RemapSpec src (f a) Q b₀ specB okB)
    (hmono : ∀ {s₁ s₂ a}, SymbolTableExtendsFull s₁ s₂ → okA s₁ a → okA s₂ a)
    (hcomb : ∀ st a b, okA st a → okB st b → okC st (g a b)) :
    RemapSpec src (do let a ← m; let b ← f a; pure (g a b)) (P ∧ Q) (g a₀ b₀)
      (fun σ ν κ => g (specA σ ν κ) (specB σ ν κ)) okC :=
  ⟨fun {dst c dst''} h => by
      obtain ⟨a, mid, h1, h2⟩ := (remapM_bind_ok_iff m _ dst dst'' c).mp h
      obtain ⟨b, d2, hf', hp'⟩ := (remapM_bind_ok_iff (f a) _ mid dst'' c).mp h2
      simp only [remapM_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp'; rcases hp' with ⟨rfl, rfl⟩
      obtain ⟨hp, ⟨he1, hs1, hp1⟩, hwf1⟩ := hm.sound h1
      obtain ⟨hq, ⟨he2, hs2, hp2⟩, hwf2⟩ := (hf a).sound hf'
      refine ⟨⟨hp, hq⟩, ⟨he1.trans he2, Nat.le_trans hs1 hs2, Nat.le_trans hp1 hp2⟩, fun hwd => ?_⟩
      obtain ⟨hwm, hbm⟩ := hwf1 hwd; obtain ⟨hwd', hbd⟩ := hwf2 hwm
      refine ⟨hwd', fun ⟨hsm, hpm⟩ => ?_⟩
      obtain ⟨hoa, hspa⟩ := hbm ⟨by omega, by omega⟩; obtain ⟨hob, hspb⟩ := hbd ⟨hsm, hpm⟩
      exact ⟨hcomb d2 a b (hmono he2 hoa) hob, fun dF hwF heF htF => by
        rw [hspa dF hwF (he2.trans heF) htF, hspb dF hwF heF htF]⟩,
   fun dst ⟨hp, hq⟩ => by
      obtain ⟨a, mid, h1⟩ := hm.total dst hp; obtain ⟨b, d', h2⟩ := (hf a).total mid hq
      exact ⟨g a b, d', (remapM_bind_ok_iff m _ dst d' _).mpr ⟨a, mid, h1,
        (remapM_bind_ok_iff (f a) _ mid d' _).mpr ⟨b, d', h2, rfl⟩⟩⟩,
   fun hwf ⟨hp, hq⟩ => (remapM_bind_ok_iff m _ src src _).mpr ⟨a₀, src, hm.self hwf hp,
      (remapM_bind_ok_iff (f a₀) _ src src _).mpr ⟨b₀, src, (hf a₀).self hwf hq, rfl⟩⟩⟩

private theorem remapSpec_congr {α : Type} {src : SymbolTable} {m : RemapM α} {P Q : Prop} {a₀ : α}
    {s₁ s₂ : _ → _ → _ → α} {o₁ o₂ : SymbolTable → α → Prop}
    (hm : RemapSpec src m P a₀ s₁ o₁) (hp : P ↔ Q)
    (hs : ∀ σ ν κ, s₁ σ ν κ = s₂ σ ν κ) (ho : ∀ st a, o₁ st a → o₂ st a) :
    RemapSpec src m Q a₀ s₂ o₂ :=
  ⟨fun {dst a d} h => by
      obtain ⟨hp', ht, hwf⟩ := hm.sound h
      exact ⟨hp.mp hp', ht, fun hwd => let ⟨hwd', hb⟩ := hwf hwd
        ⟨hwd', fun hbt => let ⟨hoa, hsp⟩ := hb hbt
          ⟨ho d a hoa, fun dF hwF heF htF => (hsp dF hwF heF htF).trans (hs _ _ _)⟩⟩⟩,
   fun dst hq => hm.total dst (hp.mpr hq), fun hwf hq => hm.self hwf (hp.mpr hq)⟩

private theorem remapSpec_listMapM {α β : Type} {src : SymbolTable} (f : α → RemapM β)
    (P : α → Prop) (selfFn : α → β) (spec : α → _ → _ → _ → β) (okB : SymbolTable → β → Prop)
    (hf : ∀ a, RemapSpec src (f a) (P a) (selfFn a) (spec a) okB)
    (hmono : ∀ {s₁ s₂ b}, SymbolTableExtendsFull s₁ s₂ → okB s₁ b → okB s₂ b) :
    ∀ xs : List α, RemapSpec src (xs.mapM f) (∀ x ∈ xs, P x) (xs.map selfFn)
      (fun σ ν κ => xs.map (fun x => spec x σ ν κ)) (fun st ys => ∀ y ∈ ys, okB st y)
  | [] => remapSpec_congr (remapSpec_pure src [] (by simp)) (by simp) (fun _ _ _ => rfl) (fun _ _ h => h)
  | x :: rest => by
      rw [List.mapM_cons]
      exact remapSpec_congr
        (remapSpec_bind2 (· :: ·) (hf x) (fun _ => remapSpec_listMapM f P selfFn spec okB hf hmono rest) hmono
          (fun _ y ys hy hys z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hy) (hys z)))
        (by simp) (fun _ _ _ => rfl) (fun _ _ h => h)

private theorem remapSpec_arrayMapM {α β : Type} {src : SymbolTable} (f : α → RemapM β)
    (P : α → Prop) (selfFn : α → β) (spec : α → _ → _ → _ → β) (okB : SymbolTable → β → Prop)
    (hf : ∀ a, RemapSpec src (f a) (P a) (selfFn a) (spec a) okB)
    (hmono : ∀ {s₁ s₂ b}, SymbolTableExtendsFull s₁ s₂ → okB s₁ b → okB s₂ b) (xs : Array α) :
    RemapSpec src (xs.mapM f) (∀ x ∈ xs.toList, P x) (xs.map selfFn)
      (fun σ ν κ => xs.map (fun x => spec x σ ν κ)) (fun st ys => ∀ y ∈ ys.toList, okB st y) := by
  have heq := remapSpec_map (okB := fun st ys => ∀ y ∈ ys.toList, okB st y)
    List.toArray (remapSpec_listMapM f P selfFn spec okB hf hmono xs.toList) (fun _ ys h => by simpa using h)
  have hself : (xs.toList.map selfFn).toArray = xs.map selfFn := by rw [← Array.toList_map, Array.toArray_toList]
  rw [Array.mapM_eq_mapM_toList, ← hself]
  exact remapSpec_congr heq Iff.rfl (fun _ _ _ => by rw [← Array.toList_map, Array.toArray_toList]) (fun _ _ h => h)

private theorem intern_step_post {dst dstF : SymbolTable} {s : String}
    (hwd : SymbolTableWF dst) (hsb : defaultSymbolOffset + (dst.intern s).1.symbols.size ≤ UInt32.size)
    (hwF : SymbolTableWF dstF) (heF : SymbolTableExtendsFull (dst.intern s).1 dstF) :
    (dst.intern s).1.resolve? (dst.intern s).2 = some s ∧
    dstF.indexOf? s = some (dst.intern s).2 := by
  have hsb64 : defaultSymbolOffset + (dst.intern s).1.symbols.size ≤ UInt64.size := Nat.le_trans hsb (by decide)
  cases hi : dst.indexOf? s with
  | some idx =>
      have h1 : dst.intern s = (dst, idx) := by simp [SymbolTable.intern, hi]
      rw [h1] at hsb64 heF ⊢
      exact ⟨hwd.indexOf?_eq_some_resolve? hsb64 hi,
        SymbolTableWF.indexOf?_preserves_of_extends hwd hwF heF.1 hsb64 hi⟩
  | none =>
      have h1 : (dst.intern s).1.symbols.size = dst.symbols.size + 1 := by simp [SymbolTable.intern, hi]
      have hdb : defaultSymbolOffset + dst.symbols.size < UInt64.size := by omega
      exact ⟨hwd.intern_resolve? hdb s,
        SymbolTableWF.indexOf?_preserves_of_extends (hwd.intern s) hwF heF.1 hsb64 (hwd.intern_indexOf? hdb s)⟩

private theorem remapSym_spec (src : SymbolTable) (idx : UInt64) :
    RemapSpec src (remapSym src idx) (src.resolve? idx).isSome idx
      (fun σ _ _ => σ idx) (fun st i => (st.resolve? i).isSome) :=
  ⟨fun {dst a d} h => by
      unfold remapSym SymbolTable.resolve at h
      cases hr : src.resolve? idx with
      | none => simp only [hr, Bind.bind, StateT.bind, StateT.run, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; cases h
      | some s =>
          simp only [hr, Bind.bind, StateT.bind, StateT.run, Except.bind, Pure.pure, StateT.pure, Except.pure,
            get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by simp, ⟨SymbolTableExtendsFull.intern dst s, intern_sizes dst s⟩, fun hwd =>
            ⟨hwd.intern s, fun ⟨hsb, _⟩ =>
              let ⟨hres, _⟩ := intern_step_post hwd hsb (hwd.intern s) (SymbolTableExtendsFull.refl _)
              ⟨by simp [hres], fun dstF hwF heF _ => by
                simp [symMapFn, hr, (intern_step_post hwd hsb hwF heF).2]⟩⟩⟩,
   fun dst h => let ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
      ⟨(dst.intern s).2, (dst.intern s).1, by unfold remapSym SymbolTable.resolve; rw [hs]; rfl⟩,
   fun hwf h => let ⟨s, hs⟩ := Option.isSome_iff_exists.mp h; by
     simp [remapSym, SymbolTable.resolve, hs, hwf.intern_self_of_resolve? hs,
       Bind.bind, StateT.bind, StateT.run, Except.bind, Pure.pure, StateT.pure, Except.pure,
       get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set]⟩

private theorem remapVar_spec (src : SymbolTable) (id : UInt32) :
    RemapSpec src (remapVar src id) ((src.resolve? id.toUInt64).isSome ∨ id.toNat < defaultSymbolOffset) id
      (fun _ ν _ => ν id) (fun st v => (st.resolve? v.toUInt64).isSome ∨ v.toNat < defaultSymbolOffset) :=
  ⟨fun {dst a d} h => by
      unfold remapVar at h
      cases hr : src.resolve? id.toUInt64 with
      | none =>
          simp only [hr] at h; by_cases hlt : id.toNat < defaultSymbolOffset
          · simp only [hlt, ↓reduceIte, remapM_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨Or.inr hlt, ⟨SymbolTableExtendsFull.refl _, Nat.le_refl _, Nat.le_refl _⟩,
              fun hwd => ⟨hwd, fun _ => ⟨Or.inr hlt, fun _ _ _ _ => by simp [varMapFn, hr]⟩⟩⟩
          · simp only [hlt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, StateT.run] at h; cases h
      | some s =>
          simp only [hr, Bind.bind, StateT.bind, StateT.run, Except.bind, Pure.pure, StateT.pure, Except.pure,
            get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨Or.inl (by simp), ⟨SymbolTableExtendsFull.intern dst s, intern_sizes dst s⟩, fun hwd =>
            ⟨hwd.intern s, fun ⟨hsb, _⟩ => by
              have hres := (intern_step_post hwd hsb (hwd.intern s) (SymbolTableExtendsFull.refl _)).1
              have hlt : (dst.intern s).2.toNat < UInt32.size := by
                rcases (SymbolTable.resolve?_eq_some_iff ..).mp hres with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Nat.lt_trans h1 (by decide)
                · have := (Array.getElem?_eq_some_iff.mp h2).1; omega
              have hround : (dst.intern s).2.toUInt32.toUInt64 = (dst.intern s).2 :=
                u64_ext (by rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hlt])
              exact ⟨Or.inl (by simp [hround, hres]), fun dstF hwF heF _ => by
                simp [varMapFn, hr, (intern_step_post hwd hsb hwF heF).2]⟩⟩⟩,
   fun dst h => by
      unfold remapVar; cases hr : src.resolve? id.toUInt64 with
      | some s => exact ⟨(dst.intern s).2.toUInt32, (dst.intern s).1, rfl⟩
      | none => exact h.elim (fun hs => by simp [hr] at hs) (fun hlt => ⟨id, dst, by simp [hlt]⟩),
   fun hwf h => by
      unfold remapVar; cases hr : src.resolve? id.toUInt64 with
      | some s =>
          simp only [hwf.intern_self_of_resolve? hr, Bind.bind, StateT.bind, StateT.run, Except.bind,
            Pure.pure, StateT.pure, Except.pure, get, set, getThe, MonadStateOf.get, MonadStateOf.set,
            StateT.get, StateT.set, Except.ok.injEq, Prod.mk.injEq, and_true]
          exact u32_ext (by rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt id.toNat_lt_size])
      | none =>
          rcases h with hs | hlt
          · simp [hr] at hs
          · simp [hlt, Pure.pure, StateT.pure, Except.pure, StateT.run]⟩

private theorem remapPublicKeyIdx_spec (src : SymbolTable) (pkIdx : Int64) :
    RemapSpec src (remapPublicKeyIdx src pkIdx)
      (¬ pkIdx.toInt < 0 ∧ (src.resolvePublicKey? pkIdx.toInt.toNat).isSome) pkIdx
      (fun _ _ κ => κ pkIdx) (fun st i => ¬ i.toInt < 0 ∧ (st.resolvePublicKey? i.toInt.toNat).isSome) :=
  ⟨fun {dst a d} h => by
      unfold remapPublicKeyIdx SymbolTable.resolvePublicKey at h
      by_cases hneg : pkIdx.toInt < 0
      · simp only [hneg, ↓reduceIte, Bind.bind, StateT.bind, StateT.run, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; cases h
      · cases hr : src.resolvePublicKey? pkIdx.toInt.toNat with
        | none => simp only [hneg, ↓reduceIte, hr, Bind.bind, StateT.bind, StateT.run, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; cases h
        | some pk =>
            simp only [hneg, ↓reduceIte, hr, Bind.bind, StateT.bind, StateT.run, Except.bind, Pure.pure, StateT.pure, Except.pure,
              get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨⟨hneg, by simp⟩, ⟨SymbolTableExtendsFull.internPublicKey dst pk, internPublicKey_sizes dst pk⟩, fun hwd =>
              ⟨hwd.internPublicKey pk, fun ⟨_, hpb⟩ => by
                have hres := SymbolTableWF.internPublicKey_resolvePublicKey? dst pk
                have hti := int64_toInt_ofNat (show (dst.internPublicKey pk).2 < 2 ^ 63 by have := (Array.getElem?_eq_some_iff.mp hres).1; omega)
                exact ⟨⟨by omega, by simp [hti, hres]⟩, fun dstF hwF heF _ => by
                  have hpk := SymbolTableWF.indexOfPublicKey?_preserves_of_extendsFull hwF heF
                    ((hwd.internPublicKey pk).indexOfPublicKey?_of_resolvePublicKey? hres)
                  unfold pkMapFn; simp only [hneg, ↓reduceIte, hr, hpk, Option.getD_some]⟩⟩⟩,
   fun dst ⟨hn, hs⟩ => let ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hs
      ⟨Int64.ofNat (dst.internPublicKey pk).2, (dst.internPublicKey pk).1, by
        unfold remapPublicKeyIdx SymbolTable.resolvePublicKey; simp only [hn, ↓reduceIte, hpk]; rfl⟩,
   fun hwf ⟨hn, hs⟩ => let ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hs; by
      simp only [remapPublicKeyIdx, SymbolTable.resolvePublicKey, hn, ↓reduceIte, hpk,
        hwf.internPublicKey_self_of_resolvePublicKey? hpk, Bind.bind, StateT.bind, StateT.run,
        Except.bind, Pure.pure, StateT.pure, Except.pure, get, set, getThe, MonadStateOf.get,
        MonadStateOf.set, StateT.get, StateT.set, Except.ok.injEq, Prod.mk.injEq, and_true]
      exact i64_ext (by rw [int64_toInt_ofNat (by have := pkIdx.toInt_lt; omega)]; omega)⟩

private theorem remapScope_spec (src : SymbolTable) (s : Scope) :
    RemapSpec src (remapScope src s) (ScopeRemapOk src s) s (fun _ _ κ => Scope.mapSyms κ s) ScopeRemapOk := by
  cases s with
  | authority => exact remapSpec_pure src Scope.authority (fun _ => trivial)
  | previous => exact remapSpec_pure src Scope.previous (fun _ => trivial)
  | publicKey idx => exact remapSpec_map Scope.publicKey (remapPublicKeyIdx_spec src idx) (fun _ _ h => h)
private theorem remapMapKey_spec (src : SymbolTable) (k : MapKey) :
    RemapSpec src (remapMapKey src k) (MapKeyRemapOk src k) k (fun σ _ _ => MapKey.mapSyms σ k) MapKeyRemapOk := by
  cases k with
  | integer v => exact remapSpec_pure src (MapKey.integer v) (fun _ => trivial)
  | string sym => exact remapSpec_map MapKey.string (remapSym_spec src sym) (fun _ _ h => h)
mutual
  private theorem remapTerm_spec (src : SymbolTable) :
      (t : Term) → RemapSpec src (remapTerm src t) (TermRemapOk src t) t (fun σ ν _ => Term.mapSyms σ ν t) TermRemapOk
    | .variable id => by
        rw [remapTerm]; exact remapSpec_congr (remapSpec_map (okB := TermRemapOk) Term.variable (remapVar_spec src id)
          (fun _ _ h => by simpa [TermRemapOk] using h))
          (by simp [TermRemapOk]) (fun _ _ _ => by simp [Term.mapSyms]) (fun _ _ h => h)
    | .integer v => by unfold remapTerm TermRemapOk; simpa [Term.mapSyms] using remapSpec_pure src (Term.integer v) (okDst := TermRemapOk) (fun _ => trivial)
    | .string sym => by
        rw [remapTerm]; exact remapSpec_congr (remapSpec_map (okB := TermRemapOk) Term.string (remapSym_spec src sym)
          (fun _ _ h => by simpa [TermRemapOk] using h))
          (by simp [TermRemapOk]) (fun _ _ _ => by simp [Term.mapSyms]) (fun _ _ h => h)
    | .date ts => by unfold remapTerm TermRemapOk; simpa [Term.mapSyms] using remapSpec_pure src (Term.date ts) (okDst := TermRemapOk) (fun _ => trivial)
    | .bytes bs => by unfold remapTerm TermRemapOk; simpa [Term.mapSyms] using remapSpec_pure src (Term.bytes bs) (okDst := TermRemapOk) (fun _ => trivial)
    | .bool b => by unfold remapTerm TermRemapOk; simpa [Term.mapSyms] using remapSpec_pure src (Term.bool b) (okDst := TermRemapOk) (fun _ => trivial)
    | .null => by unfold remapTerm TermRemapOk; simpa [Term.mapSyms] using remapSpec_pure src Term.null (okDst := TermRemapOk) (fun _ => trivial)
    | .set (.mk xs) => by
        rw [remapTerm]; exact remapSpec_congr (remapSpec_map (Term.set ∘ List.toArray) (remapTermList_spec src xs) (fun _ _ h => h))
          Iff.rfl (fun _ _ _ => by simp [Term.mapSyms]) (fun _ _ h => h)
    | .array (.mk xs) => by
        rw [remapTerm]; exact remapSpec_congr (remapSpec_map (Term.array ∘ List.toArray) (remapTermList_spec src xs) (fun _ _ h => h))
          Iff.rfl (fun _ _ _ => by simp [Term.mapSyms]) (fun _ _ h => h)
    | .map (.mk xs) => by
        rw [remapTerm]; exact remapSpec_congr (remapSpec_map (Term.map ∘ List.toArray) (remapMapEntries_spec src xs) (fun _ _ h => h))
          Iff.rfl (fun _ _ _ => by simp [Term.mapSyms]) (fun _ _ h => h)
  termination_by t => sizeOf t
  private theorem remapTermList_spec (src : SymbolTable) :
      (xs : List Term) → RemapSpec src (remapTermList src xs) (TermListRemapOk src xs) xs
        (fun σ ν _ => Term.mapSymsList σ ν xs) TermListRemapOk
    | [] => by unfold remapTermList TermListRemapOk; simpa [Term.mapSymsList] using remapSpec_pure src ([] : List Term) (okDst := TermListRemapOk) (fun _ => trivial)
    | x :: xs => by
        rw [remapTermList]; exact remapSpec_congr
          (remapSpec_bind2 (· :: ·) (remapTerm_spec src x) (fun _ => remapTermList_spec src xs)
            (fun he h => TermRemapOk.mono he h) (fun _ _ _ hx hxs => ⟨hx, hxs⟩))
          Iff.rfl (fun _ _ _ => by simp [Term.mapSymsList]) (fun _ _ h => h)
  termination_by xs => sizeOf xs
  private theorem remapMapEntries_spec (src : SymbolTable) :
      (xs : List (MapKey × Term)) → RemapSpec src (remapMapEntries src xs) (MapEntriesRemapOk src xs) xs
        (fun σ ν _ => Term.mapSymsMapEntries σ ν xs) MapEntriesRemapOk
    | [] => by unfold remapMapEntries MapEntriesRemapOk; simpa [Term.mapSymsMapEntries] using remapSpec_pure src ([] : List (MapKey × Term)) (okDst := MapEntriesRemapOk) (fun _ => trivial)
    | (k, v) :: xs => by
        have hstep := remapSpec_bind2 (okC := MapEntriesRemapOk)
          (fun k' (r : Term × List (MapKey × Term)) => (k', r.1) :: r.2) (remapMapKey_spec src k)
          (fun _ => remapSpec_bind2 (okC := fun st r => TermRemapOk st r.1 ∧ MapEntriesRemapOk st r.2)
            Prod.mk (remapTerm_spec src v) (fun _ => remapMapEntries_spec src xs)
            (fun he h => TermRemapOk.mono he h) (fun _ _ _ hv hxs => ⟨hv, hxs⟩))
          (fun he h => MapKeyRemapOk.mono he h) (fun _ _ _ hk hkv => ⟨hk, hkv.1, hkv.2⟩)
        have hdo : (remapMapKey src k >>= fun a =>
            (remapTerm src v >>= fun a' => remapMapEntries src xs >>= fun b' => pure (a', b')) >>=
              fun b => pure ((a, b.1) :: b.2)) = remapMapEntries src ((k, v) :: xs) := by
          rw [remapMapEntries]; simp only [bind_assoc, pure_bind]
        rw [hdo] at hstep
        exact remapSpec_congr hstep (by simp [MapEntriesRemapOk])
          (fun _ _ _ => by simp [Term.mapSymsMapEntries]) (fun _ _ h => h)
  termination_by xs => sizeOf xs
end
private theorem remapPredicate_spec (src : SymbolTable) (p : Predicate) :
    RemapSpec src (remapPredicate src p) (PredicateRemapOk src p) p (fun σ ν _ => Predicate.mapSyms σ ν p) PredicateRemapOk := by
  unfold remapPredicate
  exact remapSpec_congr
    (remapSpec_bind2 (fun n' ts' => ({ name := n', terms := ts'.toArray } : Predicate))
      (remapSym_spec src p.name) (fun _ => remapTermList_spec src p.terms.toList)
      (fun he h => SymOk.mono he.1 h) (fun _ _ _ hn hts => ⟨hn, by simpa using hts⟩))
    Iff.rfl (fun _ _ _ => by simp [Predicate.mapSyms, Term.mapSymsList_eq_map, ← Array.toList_map]) (fun _ _ h => h)
private theorem remapFact_spec (src : SymbolTable) (f : Fact) :
    RemapSpec src (remapFact src f) (FactRemapOk src f) f (fun σ ν _ => Fact.mapSyms σ ν f) FactRemapOk := by
  unfold remapFact
  have hmap := remapSpec_map (okB := FactRemapOk) Datalog.Fact.mk (remapPredicate_spec src f.predicate) (fun _ _ h => h)
  rw [map_eq_pure_bind] at hmap
  exact remapSpec_congr hmap Iff.rfl (fun _ _ _ => rfl) (fun _ _ h => h)
private theorem remapOpUnary_spec (src : SymbolTable) (u : OpUnary) :
    RemapSpec src (remapOpUnary src u) (OpUnaryRemapOk src u) u (fun σ _ _ => OpUnary.mapSyms σ u) OpUnaryRemapOk := by
  cases u with
  | ffi name => exact remapSpec_map OpUnary.ffi (remapSym_spec src name) (fun _ _ h => h)
  | negate | parens | length | typeOf => exact remapSpec_pure src _ (fun _ => trivial)
private theorem remapOpBinary_spec (src : SymbolTable) (b : OpBinary) :
    RemapSpec src (remapOpBinary src b) (OpBinaryRemapOk src b) b (fun σ _ _ => OpBinary.mapSyms σ b) OpBinaryRemapOk := by
  cases b with
  | ffi name => exact remapSpec_map OpBinary.ffi (remapSym_spec src name) (fun _ _ h => h)
  | _ => exact remapSpec_pure src _ (fun _ => trivial)
mutual
  private theorem remapOp_spec (src : SymbolTable) :
      (op : Op) → RemapSpec src (remapOp src op) (OpRemapOk src op) op (fun σ ν _ => Op.mapSyms σ ν op) OpRemapOk
    | .value t => by
        rw [remapOp]; exact remapSpec_congr (remapSpec_map Op.value (remapTerm_spec src t) (fun _ _ h => h))
          Iff.rfl (fun _ _ _ => by simp [Op.mapSyms]) (fun _ _ h => h)
    | .unary u => by
        rw [remapOp]; exact remapSpec_congr (remapSpec_map Op.unary (remapOpUnary_spec src u) (fun _ _ h => h))
          Iff.rfl (fun _ _ _ => by simp [Op.mapSyms]) (fun _ _ h => h)
    | .binary b => by
        rw [remapOp]; exact remapSpec_congr (remapSpec_map Op.binary (remapOpBinary_spec src b) (fun _ _ h => h))
          Iff.rfl (fun _ _ _ => by simp [Op.mapSyms]) (fun _ _ h => h)
    | .closure ps (.mk os) => by
        rw [remapOp]
        have hstep := remapSpec_bind2 (okC := OpRemapOk) (fun ps' os' => Op.closure ps' os'.toArray)
          (remapSpec_arrayMapM (remapVar src) _ id (fun id _ ν _ => ν id) _ (remapVar_spec src) (fun he h => varOk_mono he h) ps)
          (fun _ => remapOpList_spec src os) (fun he h p hp => varOk_mono he (h p hp))
          (fun _ _ _ hps hos => by simp only [OpRemapOk]; exact ⟨by simpa using hps, hos⟩)
        have hself : Op.closure (ps.map id) os.toArray = Op.closure ps os.toArray := by simp [Array.map_id]
        rw [hself] at hstep
        exact remapSpec_congr hstep (by simp [OpRemapOk]) (fun _ _ _ => by simp [Op.mapSyms]) (fun _ _ h => h)
  termination_by op => sizeOf op
  private theorem remapOpList_spec (src : SymbolTable) :
      (ops : List Op) → RemapSpec src (remapOpList src ops) (OpListRemapOk src ops) ops
        (fun σ ν _ => Op.mapSymsList σ ν ops) OpListRemapOk
    | [] => by unfold remapOpList OpListRemapOk; simpa [Op.mapSymsList] using remapSpec_pure src ([] : List Op) (okDst := OpListRemapOk) (fun _ => trivial)
    | op :: ops => by
        rw [remapOpList]; exact remapSpec_congr
          (remapSpec_bind2 (· :: ·) (remapOp_spec src op) (fun _ => remapOpList_spec src ops)
            (fun he h => OpRemapOk.mono he h) (fun _ _ _ ho hos => ⟨ho, hos⟩))
          Iff.rfl (fun _ _ _ => by simp [Op.mapSymsList]) (fun _ _ h => h)
  termination_by ops => sizeOf ops
end
private theorem remapExpression_spec (src : SymbolTable) (e : Expression) :
    RemapSpec src (remapExpression src e) (ExpressionRemapOk src e) e (fun σ ν _ => Expression.mapSyms σ ν e) ExpressionRemapOk := by
  unfold remapExpression
  have hmap := remapSpec_map (okB := ExpressionRemapOk) (fun os => ({ ops := os.toArray } : Expression))
    (remapOpList_spec src e.ops.toList) (fun _ os h => by simpa [ExpressionRemapOk] using h)
  rw [map_eq_pure_bind] at hmap
  exact remapSpec_congr hmap Iff.rfl
    (fun _ _ _ => by simp [Expression.mapSyms, Op.mapSymsList_eq_map, ← Array.toList_map]) (fun _ _ h => h)
private theorem remapRule_spec (src : SymbolTable) (r : Rule) :
    RemapSpec src (remapRule src r) (RuleRemapOk src r) r (fun σ ν κ => Rule.mapSyms σ ν κ r) RuleRemapOk := by
  let sES := remapSpec_bind2
    (okC := fun st (p : Array Expression × Array Scope) =>
      (∀ e ∈ p.1.toList, ExpressionRemapOk st e) ∧ (∀ s ∈ p.2.toList, ScopeRemapOk st s))
    Prod.mk
    (remapSpec_arrayMapM (remapExpression src) _ id _ _ (remapExpression_spec src) (fun he h => ExpressionRemapOk.mono he h) r.expressions)
    (fun _ => remapSpec_arrayMapM (remapScope src) _ id _ _ (remapScope_spec src) (fun he h => ScopeRemapOk.mono he h) r.scopes)
    (fun he h e he' => ExpressionRemapOk.mono he (h e he')) (fun _ _ _ h1 h2 => ⟨h1, h2⟩)
  let sB := remapSpec_bind2
    (okC := fun st (p : Array Predicate × Array Expression × Array Scope) =>
      (∀ q ∈ p.1.toList, PredicateRemapOk st q) ∧
      (∀ e ∈ p.2.1.toList, ExpressionRemapOk st e) ∧ (∀ s ∈ p.2.2.toList, ScopeRemapOk st s))
    Prod.mk
    (remapSpec_arrayMapM (remapPredicate src) _ id _ _ (remapPredicate_spec src) (fun he h => PredicateRemapOk.mono he h) r.body)
    (fun _ => sES) (fun he h p hp => PredicateRemapOk.mono he (h p hp)) (fun _ _ _ h1 h2 => ⟨h1, h2.1, h2.2⟩)
  let mkR := fun (hd : Predicate) (t : Array Predicate × Array Expression × Array Scope) =>
    ({ head := hd, body := t.1, expressions := t.2.1, scopes := t.2.2 } : Rule)
  have hstep := remapSpec_bind2 (okC := RuleRemapOk) mkR
    (remapPredicate_spec src r.head) (fun _ => sB) (fun he h => PredicateRemapOk.mono he h)
    (fun _ _ _ hh hb => ⟨hh, hb.1, hb.2.1, hb.2.2⟩)
  have hdo : (remapPredicate src r.head >>= fun a =>
      (Array.mapM (remapPredicate src) r.body >>= fun a1 =>
        (Array.mapM (remapExpression src) r.expressions >>= fun a2 =>
          Array.mapM (remapScope src) r.scopes >>= fun b2 => pure (a2, b2)) >>=
            fun b1 => pure (a1, b1)) >>=
        fun b => pure (mkR a b)) = remapRule src r := by
    unfold remapRule; simp only [bind_assoc, pure_bind, mkR]
  rw [hdo] at hstep
  have hself : mkR r.head (r.body.map id, r.expressions.map id, r.scopes.map id) = r := by
    cases r; simp [mkR]
  rw [hself] at hstep
  exact remapSpec_congr hstep Iff.rfl
    (fun _ _ _ => by simp [Rule.mapSyms, mkR]) (fun _ _ h => h)
private theorem remapCheck_spec (src : SymbolTable) (c : Check) :
    RemapSpec src (remapCheck src c) (CheckRemapOk src c) c (fun σ ν κ => Check.mapSyms σ ν κ c) CheckRemapOk := by
  unfold remapCheck
  have hmap := remapSpec_map (okB := CheckRemapOk) (fun qs => { c with queries := qs })
    (remapSpec_arrayMapM (remapRule src) _ id _ _ (remapRule_spec src) (fun he h => RuleRemapOk.mono he h) c.queries)
    (fun _ _ h => h)
  rw [map_eq_pure_bind] at hmap
  have hself : ({ c with queries := c.queries.map id } : Check) = c := by cases c; simp [Array.map_id]
  rw [hself] at hmap
  exact remapSpec_congr hmap Iff.rfl (fun _ _ _ => rfl) (fun _ _ h => h)
private theorem remapPolicy_spec (src : SymbolTable) (p : Policy) :
    RemapSpec src (remapPolicy src p) (PolicyRemapOk src p) p (fun σ ν κ => Policy.mapSyms σ ν κ p) PolicyRemapOk := by
  unfold remapPolicy
  have hmap := remapSpec_map (okB := PolicyRemapOk) (fun qs => { p with queries := qs })
    (remapSpec_arrayMapM (remapRule src) _ id _ _ (remapRule_spec src) (fun he h => RuleRemapOk.mono he h) p.queries)
    (fun _ _ h => h)
  rw [map_eq_pure_bind] at hmap
  have hself : ({ p with queries := p.queries.map id } : Policy) = p := by cases p; simp [Array.map_id]
  rw [hself] at hmap
  exact remapSpec_congr hmap Iff.rfl (fun _ _ _ => rfl) (fun _ _ h => h)
private def loadedOfBlock (blk : Protobuf.Block) (extKey : Option PublicKey) : LoadedBlock :=
  { context := blk.context
    version := blk.version.getD minBlockVersion
    facts := blk.facts
    rules := blk.rules
    checks := blk.checks
    scopes := blk.scope
    externalKey := extKey }
private theorem remapBlock_spec (src : SymbolTable) (blk : Protobuf.Block) (extKey : Option PublicKey) :
    RemapSpec src (remapBlock src blk extKey) (BlockRemapOk src blk) (loadedOfBlock blk extKey)
      (fun σ ν κ => LoadedBlock.mapSyms σ ν κ (loadedOfBlock blk extKey)) LoadedBlockRemapOk := by
  let sCS := remapSpec_bind2
    (okC := fun st (p : Array Check × Array Scope) =>
      (∀ c ∈ p.1.toList, CheckRemapOk st c) ∧ (∀ s ∈ p.2.toList, ScopeRemapOk st s))
    Prod.mk
    (remapSpec_arrayMapM (remapCheck src) _ id _ _ (remapCheck_spec src) (fun he h => CheckRemapOk.mono he h) blk.checks)
    (fun _ => remapSpec_arrayMapM (remapScope src) _ id _ _ (remapScope_spec src) (fun he h => ScopeRemapOk.mono he h) blk.scope)
    (fun he h c hc => CheckRemapOk.mono he (h c hc)) (fun _ _ _ h1 h2 => ⟨h1, h2⟩)
  let sR := remapSpec_bind2
    (okC := fun st (p : Array Rule × Array Check × Array Scope) =>
      (∀ r ∈ p.1.toList, RuleRemapOk st r) ∧
      (∀ c ∈ p.2.1.toList, CheckRemapOk st c) ∧ (∀ s ∈ p.2.2.toList, ScopeRemapOk st s))
    Prod.mk
    (remapSpec_arrayMapM (remapRule src) _ id _ _ (remapRule_spec src) (fun he h => RuleRemapOk.mono he h) blk.rules)
    (fun _ => sCS) (fun he h r hr => RuleRemapOk.mono he (h r hr)) (fun _ _ _ h1 h2 => ⟨h1, h2.1, h2.2⟩)
  let mkLB := fun (fs : Array Datalog.Fact) (t : Array Rule × Array Check × Array Scope) =>
    ({ context := blk.context
       version := blk.version.getD minBlockVersion
       facts := fs
       rules := t.1
       checks := t.2.1
       scopes := t.2.2
       externalKey := extKey } : LoadedBlock)
  have hstep := remapSpec_bind2 (okC := LoadedBlockRemapOk) mkLB
    (remapSpec_arrayMapM (remapFact src) _ id _ _ (remapFact_spec src) (fun he h => FactRemapOk.mono he h) blk.facts)
    (fun _ => sR) (fun he h f hf => FactRemapOk.mono he (h f hf))
    (fun _ _ _ hfs hr => ⟨hfs, hr.1, hr.2.1, hr.2.2⟩)
  have hdo : (Array.mapM (remapFact src) blk.facts >>= fun a =>
      (Array.mapM (remapRule src) blk.rules >>= fun a1 =>
        (Array.mapM (remapCheck src) blk.checks >>= fun a2 =>
          Array.mapM (remapScope src) blk.scope >>= fun b2 => pure (a2, b2)) >>=
            fun b1 => pure (a1, b1)) >>=
        fun b => pure (mkLB a b)) = remapBlock src blk extKey := by
    unfold remapBlock; simp only [bind_assoc, pure_bind, mkLB]
  rw [hdo] at hstep
  have hself : mkLB (blk.facts.map id) (blk.rules.map id, blk.checks.map id, blk.scope.map id) = loadedOfBlock blk extKey := by
    simp [mkLB, loadedOfBlock]
  rw [hself] at hstep
  exact remapSpec_congr hstep Iff.rfl
    (fun _ _ _ => by simp [loadedOfBlock, LoadedBlock.mapSyms, mkLB]) (fun _ _ h => h)

private theorem run_spec_of {α : Type} {src dst : SymbolTable} {m : RemapM α} {P : Prop} {a₀ : α}
    {spec : _ → _ → _ → α} {okDst : SymbolTable → α → Prop}
    (hs : RemapSpec src m P a₀ spec okDst) (hdst : SymbolTableWF dst) (hok : P) :
    ∃ a dst', m.run dst = .ok (a, dst') ∧ SymbolTableWF dst' ∧ SymbolTableExtendsFull dst dst' ∧
      dst.symbols.size ≤ dst'.symbols.size ∧ dst.publicKeys.size ≤ dst'.publicKeys.size ∧
      (defaultSymbolOffset + dst'.symbols.size ≤ UInt32.size → dst'.publicKeys.size ≤ 2 ^ 63 →
        okDst dst' a ∧ ∀ dstF, SymbolTableWF dstF → SymbolTableExtendsFull dst' dstF →
          defaultSymbolOffset + dstF.symbols.size ≤ UInt32.size → dstF.publicKeys.size ≤ 2 ^ 63 →
          a = spec (symMapFn src dstF) (varMapFn src dstF) (pkMapFn src dstF)) := by
  obtain ⟨a, dst', hr⟩ := hs.total dst hok
  obtain ⟨_, ⟨he, hsz, hpz⟩, hwf⟩ := hs.sound hr
  exact ⟨a, dst', hr, (hwf hdst).1, he, hsz, hpz, fun h1 h2 =>
    let ⟨ho, hsp⟩ := (hwf hdst).2 ⟨h1, h2⟩; ⟨ho, fun dF hwF heF hF1 hF2 => hsp dF hwF heF ⟨hF1, hF2⟩⟩⟩

theorem remap_ok_of_validateBlockSymbols (blockSt : SymbolTable) (blk : Protobuf.Block)
    (hval : validateBlockSymbols blockSt blk = .ok ()) (dstSt : SymbolTable) (extKey : Option PublicKey) :
    ∃ blk' dstSt', (remapBlock blockSt blk extKey).run dstSt = .ok (blk', dstSt') ∧
      SymbolTableExtendsFull dstSt dstSt' := by
  unfold validateBlockSymbols at hval
  cases hr : (remapBlock blockSt blk none).run blockSt with
  | error _ => simp [hr, Bind.bind, Except.bind] at hval
  | ok _ =>
      have hbv := ((remapBlock_spec blockSt blk none).sound hr).1
      obtain ⟨blk', dstSt', hr'⟩ := (remapBlock_spec blockSt blk extKey).total dstSt hbv
      exact ⟨blk', dstSt', hr', ((remapBlock_spec blockSt blk extKey).sound hr').2.1.1⟩

theorem remapBlock_run_spec (src dst : SymbolTable) (blk : Protobuf.Block) (extKey : Option PublicKey)
    (hdst : SymbolTableWF dst) (hok : BlockRemapOk src blk) :
    ∃ lb dst', (remapBlock src blk extKey).run dst = .ok (lb, dst') ∧
      SymbolTableWF dst' ∧ SymbolTableExtendsFull dst dst' ∧
      dst.symbols.size ≤ dst'.symbols.size ∧ dst.publicKeys.size ≤ dst'.publicKeys.size ∧
      (defaultSymbolOffset + dst'.symbols.size ≤ UInt32.size → dst'.publicKeys.size ≤ 2 ^ 63 →
        LoadedBlockRemapOk dst' lb ∧ ∀ dstF, SymbolTableWF dstF → SymbolTableExtendsFull dst' dstF →
          defaultSymbolOffset + dstF.symbols.size ≤ UInt32.size → dstF.publicKeys.size ≤ 2 ^ 63 →
          lb = LoadedBlock.mapSyms (symMapFn src dstF) (varMapFn src dstF) (pkMapFn src dstF)
            { context := blk.context
              version := blk.version.getD minBlockVersion
              facts := blk.facts
              rules := blk.rules
              checks := blk.checks
              scopes := blk.scope
              externalKey := extKey }) :=
  run_spec_of (remapBlock_spec src blk extKey) hdst hok
theorem remapFact_run_spec (src dst : SymbolTable) (f : Fact)
    (hdst : SymbolTableWF dst) (hok : FactRemapOk src f) :
    ∃ f' dst', (remapFact src f).run dst = .ok (f', dst') ∧
      SymbolTableWF dst' ∧ SymbolTableExtendsFull dst dst' ∧
      dst.symbols.size ≤ dst'.symbols.size ∧ dst.publicKeys.size ≤ dst'.publicKeys.size ∧
      (defaultSymbolOffset + dst'.symbols.size ≤ UInt32.size → dst'.publicKeys.size ≤ 2 ^ 63 →
        FactRemapOk dst' f' ∧ ∀ dstF, SymbolTableWF dstF → SymbolTableExtendsFull dst' dstF →
          defaultSymbolOffset + dstF.symbols.size ≤ UInt32.size → dstF.publicKeys.size ≤ 2 ^ 63 →
          f' = Fact.mapSyms (symMapFn src dstF) (varMapFn src dstF) f) :=
  run_spec_of (remapFact_spec src f) hdst hok
theorem remapRule_run_spec (src dst : SymbolTable) (r : Rule)
    (hdst : SymbolTableWF dst) (hok : RuleRemapOk src r) :
    ∃ r' dst', (remapRule src r).run dst = .ok (r', dst') ∧
      SymbolTableWF dst' ∧ SymbolTableExtendsFull dst dst' ∧
      dst.symbols.size ≤ dst'.symbols.size ∧ dst.publicKeys.size ≤ dst'.publicKeys.size ∧
      (defaultSymbolOffset + dst'.symbols.size ≤ UInt32.size → dst'.publicKeys.size ≤ 2 ^ 63 →
        RuleRemapOk dst' r' ∧ ∀ dstF, SymbolTableWF dstF → SymbolTableExtendsFull dst' dstF →
          defaultSymbolOffset + dstF.symbols.size ≤ UInt32.size → dstF.publicKeys.size ≤ 2 ^ 63 →
          r' = Rule.mapSyms (symMapFn src dstF) (varMapFn src dstF) (pkMapFn src dstF) r) :=
  run_spec_of (remapRule_spec src r) hdst hok
theorem remapCheck_run_spec (src dst : SymbolTable) (c : Check)
    (hdst : SymbolTableWF dst) (hok : CheckRemapOk src c) :
    ∃ c' dst', (remapCheck src c).run dst = .ok (c', dst') ∧
      SymbolTableWF dst' ∧ SymbolTableExtendsFull dst dst' ∧
      dst.symbols.size ≤ dst'.symbols.size ∧ dst.publicKeys.size ≤ dst'.publicKeys.size ∧
      (defaultSymbolOffset + dst'.symbols.size ≤ UInt32.size → dst'.publicKeys.size ≤ 2 ^ 63 →
        CheckRemapOk dst' c' ∧ ∀ dstF, SymbolTableWF dstF → SymbolTableExtendsFull dst' dstF →
          defaultSymbolOffset + dstF.symbols.size ≤ UInt32.size → dstF.publicKeys.size ≤ 2 ^ 63 →
          c' = Check.mapSyms (symMapFn src dstF) (varMapFn src dstF) (pkMapFn src dstF) c) :=
  run_spec_of (remapCheck_spec src c) hdst hok
theorem remapPolicy_run_spec (src dst : SymbolTable) (p : Policy)
    (hdst : SymbolTableWF dst) (hok : PolicyRemapOk src p) :
    ∃ p' dst', (remapPolicy src p).run dst = .ok (p', dst') ∧
      SymbolTableWF dst' ∧ SymbolTableExtendsFull dst dst' ∧
      dst.symbols.size ≤ dst'.symbols.size ∧ dst.publicKeys.size ≤ dst'.publicKeys.size ∧
      (defaultSymbolOffset + dst'.symbols.size ≤ UInt32.size → dst'.publicKeys.size ≤ 2 ^ 63 →
        PolicyRemapOk dst' p' ∧ ∀ dstF, SymbolTableWF dstF → SymbolTableExtendsFull dst' dstF →
          defaultSymbolOffset + dstF.symbols.size ≤ UInt32.size → dstF.publicKeys.size ≤ 2 ^ 63 →
          p' = Policy.mapSyms (symMapFn src dstF) (varMapFn src dstF) (pkMapFn src dstF) p) :=
  run_spec_of (remapPolicy_spec src p) hdst hok
theorem remapScope_run_spec (src dst : SymbolTable) (s : Scope)
    (hdst : SymbolTableWF dst) (hok : ScopeRemapOk src s) :
    ∃ s' dst', (remapScope src s).run dst = .ok (s', dst') ∧
      SymbolTableWF dst' ∧ SymbolTableExtendsFull dst dst' ∧
      dst.symbols.size ≤ dst'.symbols.size ∧ dst.publicKeys.size ≤ dst'.publicKeys.size ∧
      (defaultSymbolOffset + dst'.symbols.size ≤ UInt32.size → dst'.publicKeys.size ≤ 2 ^ 63 →
        ScopeRemapOk dst' s' ∧ ∀ dstF, SymbolTableWF dstF → SymbolTableExtendsFull dst' dstF →
          defaultSymbolOffset + dstF.symbols.size ≤ UInt32.size → dstF.publicKeys.size ≤ 2 ^ 63 →
          s' = Scope.mapSyms (pkMapFn src dstF) s) :=
  run_spec_of (remapScope_spec src s) hdst hok

theorem remapFact_ok_iff (src dst : SymbolTable) (f : Fact) : (∃ r, (remapFact src f).run dst = .ok r) ↔ FactRemapOk src f :=
  ⟨fun ⟨_, h⟩ => ((remapFact_spec src f).sound h).1, fun h => let ⟨a, d, hr⟩ := (remapFact_spec src f).total dst h; ⟨(a, d), hr⟩⟩
theorem remapRule_ok_iff (src dst : SymbolTable) (r : Rule) : (∃ res, (remapRule src r).run dst = .ok res) ↔ RuleRemapOk src r :=
  ⟨fun ⟨_, h⟩ => ((remapRule_spec src r).sound h).1, fun h => let ⟨a, d, hr⟩ := (remapRule_spec src r).total dst h; ⟨(a, d), hr⟩⟩
theorem remapCheck_ok_iff (src dst : SymbolTable) (c : Check) : (∃ res, (remapCheck src c).run dst = .ok res) ↔ CheckRemapOk src c :=
  ⟨fun ⟨_, h⟩ => ((remapCheck_spec src c).sound h).1, fun h => let ⟨a, d, hr⟩ := (remapCheck_spec src c).total dst h; ⟨(a, d), hr⟩⟩
theorem remapPolicy_ok_iff (src dst : SymbolTable) (p : Policy) : (∃ res, (remapPolicy src p).run dst = .ok res) ↔ PolicyRemapOk src p :=
  ⟨fun ⟨_, h⟩ => ((remapPolicy_spec src p).sound h).1, fun h => let ⟨a, d, hr⟩ := (remapPolicy_spec src p).total dst h; ⟨(a, d), hr⟩⟩
theorem remapScope_ok_iff (src dst : SymbolTable) (s : Scope) : (∃ res, (remapScope src s).run dst = .ok res) ↔ ScopeRemapOk src s :=
  ⟨fun ⟨_, h⟩ => ((remapScope_spec src s).sound h).1, fun h => let ⟨a, d, hr⟩ := (remapScope_spec src s).total dst h; ⟨(a, d), hr⟩⟩
theorem remapBlock_ok_iff (src dst : SymbolTable) (blk : Protobuf.Block) (extKey : Option PublicKey) :
    (∃ res, (remapBlock src blk extKey).run dst = .ok res) ↔ BlockRemapOk src blk :=
  ⟨fun ⟨_, h⟩ => ((remapBlock_spec src blk extKey).sound h).1, fun h => let ⟨a, d, hr⟩ := (remapBlock_spec src blk extKey).total dst h; ⟨(a, d), hr⟩⟩

theorem remapScope_self {st : SymbolTable} (hwf : SymbolTableWF st) {s : Scope} (h : ScopeRemapOk st s) :
    (remapScope st s).run st = .ok (s, st) := (remapScope_spec st s).self hwf h
theorem remapTerm_self {st : SymbolTable} (hwf : SymbolTableWF st) {t : Term} (h : TermRemapOk st t) :
    (remapTerm st t).run st = .ok (t, st) := (remapTerm_spec st t).self hwf h
theorem remapPredicate_self {st : SymbolTable} (hwf : SymbolTableWF st) {p : Predicate} (h : PredicateRemapOk st p) :
    (remapPredicate st p).run st = .ok (p, st) := (remapPredicate_spec st p).self hwf h
theorem remapFact_self {st : SymbolTable} (hwf : SymbolTableWF st) {f : Fact} (h : FactRemapOk st f) :
    (remapFact st f).run st = .ok (f, st) := (remapFact_spec st f).self hwf h
theorem remapOp_self {st : SymbolTable} (hwf : SymbolTableWF st) {op : Op} (h : OpRemapOk st op) :
    (remapOp st op).run st = .ok (op, st) := (remapOp_spec st op).self hwf h
theorem remapExpression_self {st : SymbolTable} (hwf : SymbolTableWF st) {e : Expression} (h : ExpressionRemapOk st e) :
    (remapExpression st e).run st = .ok (e, st) := (remapExpression_spec st e).self hwf h
theorem remapRule_self {st : SymbolTable} (hwf : SymbolTableWF st) {r : Rule} (h : RuleRemapOk st r) :
    (remapRule st r).run st = .ok (r, st) := (remapRule_spec st r).self hwf h
theorem remapCheck_self {st : SymbolTable} (hwf : SymbolTableWF st) {c : Check} (h : CheckRemapOk st c) :
    (remapCheck st c).run st = .ok (c, st) := (remapCheck_spec st c).self hwf h
theorem remapPolicy_self {st : SymbolTable} (hwf : SymbolTableWF st) {p : Policy} (h : PolicyRemapOk st p) :
    (remapPolicy st p).run st = .ok (p, st) := (remapPolicy_spec st p).self hwf h
theorem remapBlock_self {st : SymbolTable} (hwf : SymbolTableWF st) {blk : Protobuf.Block}
    {extKey : Option PublicKey} (h : BlockRemapOk st blk) :
    (remapBlock st blk extKey).run st = .ok ({
      context := blk.context, version := blk.version.getD minBlockVersion,
      facts := blk.facts, rules := blk.rules, checks := blk.checks, scopes := blk.scope,
      externalKey := extKey }, st) :=
  (remapBlock_spec st blk extKey).self hwf h

/-! ### 4. `minVersionFor*` & `validate*` Invariance Under `mapSyms` -/

mutual
  theorem minVersionForTerm_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) :
      ∀ t : Term, minVersionForTerm (Term.mapSyms σ ν t) = minVersionForTerm t
    | .set (.mk xs) => by simp [Term.mapSyms, minVersionForTerm, minVersionForTermList_mapSyms σ ν xs]
    | .array (.mk _) | .map (.mk _) => by simp [Term.mapSyms, minVersionForTerm]
    | .variable _ | .integer _ | .string _ | .date _ | .bytes _ | .bool _ | .null => by simp [Term.mapSyms, minVersionForTerm]
  termination_by t => sizeOf t
  theorem minVersionForTermList_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) :
      ∀ xs : List Term, minVersionForTermList (Term.mapSymsList σ ν xs) = minVersionForTermList xs
    | [] => by simp [Term.mapSymsList, minVersionForTermList]
    | x :: xs => by simp [Term.mapSymsList, minVersionForTermList, minVersionForTerm_mapSyms σ ν x, minVersionForTermList_mapSyms σ ν xs]
  termination_by xs => sizeOf xs
end

theorem minVersionForOp_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (op : Op) :
    minVersionForOp (Op.mapSyms σ ν op) = minVersionForOp op := by
  cases op with
  | value t => simp [Op.mapSyms, minVersionForOp, minVersionForTerm_mapSyms]
  | unary u => cases u <;> simp [Op.mapSyms, OpUnary.mapSyms, minVersionForOp]
  | binary b => cases b <;> simp [Op.mapSyms, OpBinary.mapSyms, minVersionForOp]
  | closure _ xs => cases xs; simp [Op.mapSyms, minVersionForOp]
private theorem list_foldl_maxVer_map {α : Type} (f : α → α) (g : α → UInt32) (hg : ∀ x, g (f x) = g x) :
    ∀ (l : List α) (v : UInt32),
      (l.map f).foldl (fun a x => maxVer a (g x)) v = l.foldl (fun a x => maxVer a (g x)) v
  | [], _ => rfl
  | x :: r, v => by simp [hg, list_foldl_maxVer_map f g hg r]
private theorem array_foldl_maxVer_map {α : Type} (f : α → α) (g : α → UInt32) (hg : ∀ x, g (f x) = g x)
    (xs : Array α) (v : UInt32) :
    (xs.map f).foldl (fun a x => maxVer a (g x)) v = xs.foldl (fun a x => maxVer a (g x)) v := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]; exact list_foldl_maxVer_map f g hg _ _

theorem minVersionForPredicate_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (p : Predicate) :
    minVersionForPredicate (Predicate.mapSyms σ ν p) = minVersionForPredicate p :=
  array_foldl_maxVer_map _ _ (minVersionForTerm_mapSyms σ ν) p.terms 3
theorem minVersionForRule_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (κ : Int64 → Int64) (r : Rule) :
    minVersionForRule (Rule.mapSyms σ ν κ r) = minVersionForRule r := by
  have goE : ∀ (es : List Expression) (v : UInt32),
      (es.map (Expression.mapSyms σ ν)).foldl (fun ac e => e.ops.foldl (fun a o => maxVer a (minVersionForOp o)) ac) v =
      es.foldl (fun ac e => e.ops.foldl (fun a o => maxVer a (minVersionForOp o)) ac) v := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons e rest ih =>
        intro v; simp only [List.map_cons, List.foldl_cons, Expression.mapSyms]
        rw [array_foldl_maxVer_map _ _ (minVersionForOp_mapSyms σ ν) e.ops v, ih]
  unfold minVersionForRule Rule.mapSyms; dsimp only
  rw [minVersionForPredicate_mapSyms,
      array_foldl_maxVer_map _ _ (minVersionForPredicate_mapSyms σ ν) r.body,
      ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, goE]
  simp [Array.isEmpty]
theorem minVersionForCheck_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (κ : Int64 → Int64) (c : Check) :
    minVersionForCheck (Check.mapSyms σ ν κ c) = minVersionForCheck c :=
  array_foldl_maxVer_map _ _ (minVersionForRule_mapSyms σ ν κ) c.queries _
theorem minVersionForBlock_mapSyms (is3p : Bool) (σ : UInt64 → UInt64) (ν : UInt32 → UInt32)
    (κ : Int64 → Int64) (blk : Protobuf.Block) :
    minVersionForBlock is3p (Block.mapSyms σ ν κ blk) = minVersionForBlock is3p blk := by
  unfold minVersionForBlock Block.mapSyms; dsimp only
  rw [array_foldl_maxVer_map (Fact.mapSyms σ ν) (fun f => minVersionForPredicate f.predicate)
        (fun f => minVersionForPredicate_mapSyms σ ν f.predicate) blk.facts,
      array_foldl_maxVer_map _ _ (minVersionForRule_mapSyms σ ν κ) blk.rules,
      array_foldl_maxVer_map _ _ (minVersionForCheck_mapSyms σ ν κ) blk.checks]
theorem validateBlockVersion_mapSyms (blockIdx : Nat) (is3p : Bool)
    (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (κ : Int64 → Int64) (blk : Protobuf.Block) :
    validateBlockVersion blockIdx is3p (Block.mapSyms σ ν κ blk) = validateBlockVersion blockIdx is3p blk := by
  unfold validateBlockVersion; rw [minVersionForBlock_mapSyms]; rfl

theorem Term.isVariable_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (t : Term) :
    (t.mapSyms σ ν).isVariable = t.isVariable := by
  cases t with | set a | array a | map a => cases a; simp [Term.mapSyms, Term.isVariable] | _ => simp [Term.mapSyms, Term.isVariable]
theorem Term.isSet_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (t : Term) :
    (t.mapSyms σ ν).isSet = t.isSet := by
  cases t with | set a | array a | map a => cases a; simp [Term.mapSyms, Term.isSet] | _ => simp [Term.mapSyms, Term.isSet]
theorem Term.isArray_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (t : Term) :
    (t.mapSyms σ ν).isArray = t.isArray := by
  cases t with | set a | array a | map a => cases a; simp [Term.mapSyms, Term.isArray] | _ => simp [Term.mapSyms, Term.isArray]
theorem Term.tagRank_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) (t : Term) :
    (t.mapSyms σ ν).tagRank = t.tagRank := by
  cases t with | set a | array a | map a => cases a; simp [Term.mapSyms, Term.tagRank] | _ => simp [Term.mapSyms, Term.tagRank]

mutual
  theorem Term.isConstant_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) :
      ∀ t : Term, (t.mapSyms σ ν).isConstant = t.isConstant
    | .set (.mk xs) | .array (.mk xs) => by simp [Term.mapSyms, Term.isConstant, Term.isConstantList_mapSyms σ ν xs]
    | .map (.mk xs) => by simp [Term.mapSyms, Term.isConstant, Term.isConstantMapList_mapSyms σ ν xs]
    | .variable _ | .integer _ | .string _ | .date _ | .bytes _ | .bool _ | .null => by simp [Term.mapSyms, Term.isConstant]
  termination_by t => sizeOf t
  theorem Term.isConstantList_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) :
      ∀ xs : List Term, Term.isConstantList (Term.mapSymsList σ ν xs) = Term.isConstantList xs
    | [] => by simp [Term.mapSymsList, Term.isConstantList]
    | x :: xs => by simp [Term.mapSymsList, Term.isConstantList, Term.isConstant_mapSyms σ ν x, Term.isConstantList_mapSyms σ ν xs]
  termination_by xs => sizeOf xs
  theorem Term.isConstantMapList_mapSyms (σ : UInt64 → UInt64) (ν : UInt32 → UInt32) :
      ∀ xs : List (MapKey × Term), Term.isConstantMapList (Term.mapSymsMapEntries σ ν xs) = Term.isConstantMapList xs
    | [] => by simp [Term.mapSymsMapEntries, Term.isConstantMapList]
    | (_, v) :: xs => by simp [Term.mapSymsMapEntries, Term.isConstantMapList, Term.isConstant_mapSyms σ ν v, Term.isConstantMapList_mapSyms σ ν xs]
  termination_by xs => sizeOf xs
end

mutual
  def TermSymsVarsOk (S : UInt64 → Prop) (V : UInt32 → Prop) : Term → Prop
    | .variable id => V id | .string sym => S sym
    | .set (.mk xs) | .array (.mk xs) => ∀ x ∈ xs, TermSymsVarsOk S V x
    | .map (.mk xs) => ∀ k v, (k, v) ∈ xs → (match k with | .integer _ => True | .string s => S s) ∧ TermSymsVarsOk S V v
    | _ => True
  termination_by t => sizeOf t
  decreasing_by
    all_goals simp_wf
    all_goals have := List.sizeOf_lt_of_mem ‹_›
    all_goals try simp only [Prod.mk.sizeOf_spec] at this
    all_goals omega
end
mutual
  def OpSymsVarsOk (S : UInt64 → Prop) (V : UInt32 → Prop) : Op → Prop
    | .value t => TermSymsVarsOk S V t
    | .unary (.ffi n) | .binary (.ffi n) => S n
    | .closure ps (.mk os) => (∀ p ∈ ps.toList, V p) ∧ ∀ o ∈ os, OpSymsVarsOk S V o
    | _ => True
  termination_by op => sizeOf op
  decreasing_by (simp_wf; have := List.sizeOf_lt_of_mem ‹_›; omega)
end
def RuleSymsVarsOk (S : UInt64 → Prop) (V : UInt32 → Prop) (r : Rule) : Prop :=
  (∀ t ∈ r.head.terms.toList, TermSymsVarsOk S V t) ∧
  (∀ p ∈ r.body.toList, ∀ t ∈ p.terms.toList, TermSymsVarsOk S V t) ∧
  (∀ e ∈ r.expressions.toList, ∀ o ∈ e.ops.toList, OpSymsVarsOk S V o)

private theorem array_contains_map_inj {α : Type} [BEq α] [LawfulBEq α] {P : α → Prop} {f : α → α}
    (hinj : InjOnPred P f) (acc : Array α) (x : α) (ha : ∀ u ∈ acc.toList, P u) (hx : P x) :
    (acc.map f).contains (f x) = acc.contains x := by
  rw [Bool.eq_iff_iff, array_contains_iff_mem, array_contains_iff_mem, Array.toList_map, List.mem_map]
  exact ⟨fun ⟨u, hu, heq⟩ => (hinj u x (ha u hu) hx heq) ▸ hu, fun h => ⟨x, h, rfl⟩⟩

private theorem hasDuplicateMapKeys_go_mapSyms {S : UInt64 → Prop} {σ : UInt64 → UInt64} {ν : UInt32 → UInt32}
    (hinj : InjOnPred S σ) (xs : List (MapKey × Term))
    (hS : ∀ k v, (k, v) ∈ xs → match k with | .integer _ => True | .string s => S s)
    (i : Nat) (seen : Array MapKey)
    (hseen : ∀ k ∈ seen.toList, match k with | .integer _ => True | .string s => S s) :
    hasDuplicateMapKeys.go (xs.map fun kv => (kv.1.mapSyms σ, kv.2.mapSyms σ ν)).toArray i (seen.map (MapKey.mapSyms σ)) =
    hasDuplicateMapKeys.go xs.toArray i seen := by
  have hmkInj : InjOnPred (fun k : MapKey => match k with | .integer _ => True | .string s => S s) (MapKey.mapSyms σ) := by
    intro a b ha hb h; cases a <;> cases b <;> simp [MapKey.mapSyms] at h ⊢
    · exact h
    · exact hinj _ _ ha hb h
  unfold hasDuplicateMapKeys.go
  by_cases h : i < xs.toArray.size
  · have h' : i < (xs.map fun kv => (kv.1.mapSyms σ, kv.2.mapSyms σ ν)).toArray.size := by simpa using h
    simp only [h, h', ↓reduceDIte]
    have hmem : xs.toArray[i] ∈ xs := List.getElem_mem (by simpa using h)
    simp only [show (xs.map fun kv => (kv.1.mapSyms σ, kv.2.mapSyms σ ν)).toArray[i].1 = xs.toArray[i].1.mapSyms σ by simp,
      array_contains_map_inj hmkInj seen xs.toArray[i].1 hseen (hS _ _ hmem)]
    split
    · rfl
    · have ih := hasDuplicateMapKeys_go_mapSyms (ν := ν) hinj xs hS (i + 1) (seen.push xs.toArray[i].1)
        (fun k hk => by rw [Array.toList_push, List.mem_append, List.mem_singleton] at hk
                        exact hk.elim (hseen k) (fun he => he ▸ hS _ _ hmem))
      simpa [Array.map_push] using ih
  · simp [show ¬ i < xs.length by simpa using h]
termination_by xs.toArray.size - i
decreasing_by
  have _ : i < xs.toArray.size := by simpa using ‹_›
  omega

private theorem hasDuplicateMapKeys_mapSyms {S : UInt64 → Prop} {σ : UInt64 → UInt64} {ν : UInt32 → UInt32}
    (hinj : InjOnPred S σ) (xs : List (MapKey × Term))
    (hS : ∀ k v, (k, v) ∈ xs → match k with | .integer _ => True | .string s => S s) :
    hasDuplicateMapKeys (Term.mapSymsMapEntries σ ν xs).toArray = hasDuplicateMapKeys xs.toArray := by
  unfold hasDuplicateMapKeys
  rw [Term.mapSymsMapEntries_eq_map]
  simpa using hasDuplicateMapKeys_go_mapSyms (ν := ν) hinj xs hS 0 #[] (by simp)

mutual
  theorem Term.validate_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ) :
      ∀ t : Term, TermSymsVarsOk S V t → Term.validate (t.mapSyms σ ν) = Term.validate t
    | .set (.mk xs), h => by
        simp only [TermSymsVarsOk] at h
        simpa [Term.mapSyms, Term.validate] using Term.validateSetElems_mapSyms (V := V) (ν := ν) hinjS none xs h
    | .array (.mk xs), h => by
        simp only [TermSymsVarsOk] at h
        simpa [Term.mapSyms, Term.validate] using Term.validateCollectionElems_mapSyms (V := V) (ν := ν) hinjS xs h
    | .map (.mk xs), h => by
        simp only [TermSymsVarsOk] at h
        simp only [Term.mapSyms, Term.validate, hasDuplicateMapKeys_mapSyms (ν := ν) hinjS xs (fun k v hkv => (h k v hkv).1)]
        split
        · rfl
        · exact Term.validateMapEntries_mapSyms (V := V) (ν := ν) hinjS xs h
    | .variable _, _ | .integer _, _ | .string _, _ | .date _, _ | .bytes _, _ | .bool _, _ | .null, _ => by
        simp [Term.mapSyms, Term.validate]
  termination_by t _ => sizeOf t
  theorem Term.validateSetElems_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ)
      (exp : Option Nat) : ∀ xs : List Term, (∀ x ∈ xs, TermSymsVarsOk S V x) →
      Term.validateSetElems exp (Term.mapSymsList σ ν xs) = Term.validateSetElems exp xs
    | [], _ => by simp [Term.mapSymsList, Term.validateSetElems]
    | x :: xs, h => by
        simp only [Term.mapSymsList, Term.validateSetElems, Term.isVariable_mapSyms, Term.isSet_mapSyms,
          Term.isArray_mapSyms, Term.isConstant_mapSyms, Term.tagRank_mapSyms]
        split
        · rfl
        have hx := Term.validate_mapSyms (V := V) (ν := ν) hinjS x (h x (List.mem_cons_self ..))
        cases exp
        · simp only [hx, Term.validateSetElems_mapSyms (V := V) (ν := ν) hinjS _ xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
        · split
          · rfl
          · simp only [hx, Term.validateSetElems_mapSyms (V := V) (ν := ν) hinjS _ xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  termination_by xs _ => sizeOf xs
  theorem Term.validateCollectionElems_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ) :
      ∀ xs : List Term, (∀ x ∈ xs, TermSymsVarsOk S V x) →
      Term.validateCollectionElems (Term.mapSymsList σ ν xs) = Term.validateCollectionElems xs
    | [], _ => by simp [Term.mapSymsList, Term.validateCollectionElems]
    | x :: xs, h => by
        simp only [Term.mapSymsList, Term.validateCollectionElems, Term.isConstant_mapSyms]
        split; · rfl
        simp only [Term.validate_mapSyms (V := V) hinjS x (h x (List.mem_cons_self ..)),
          Term.validateCollectionElems_mapSyms (V := V) hinjS xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  termination_by xs _ => sizeOf xs
  theorem Term.validateMapEntries_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ) :
      ∀ xs : List (MapKey × Term),
      (∀ k v, (k, v) ∈ xs → (match k with | .integer _ => True | .string s => S s) ∧ TermSymsVarsOk S V v) →
      Term.validateMapEntries (Term.mapSymsMapEntries σ ν xs) = Term.validateMapEntries xs
    | [], _ => by simp [Term.mapSymsMapEntries, Term.validateMapEntries]
    | (k, v) :: xs, h => by
        simp only [Term.mapSymsMapEntries, Term.validateMapEntries, Term.isConstant_mapSyms]
        split; · rfl
        simp only [Term.validate_mapSyms (V := V) hinjS v (h k v (List.mem_cons_self ..)).2,
          Term.validateMapEntries_mapSyms (V := V) hinjS xs (fun k' v' hm => h k' v' (List.mem_cons_of_mem _ hm))]
  termination_by xs _ => sizeOf xs
end

private theorem array_forM_toList {α ε : Type} (xs : Array α) (g : α → Except ε PUnit) :
    xs.forM g = xs.toList.forM g := by
  have := List.forM_toArray (m := Except ε) xs.toList g
  cases xs; exact this

private theorem array_forM_map_eq {α ε : Type} (xs : Array α) (f : α → α) (g : α → Except ε Unit)
    (h : ∀ x ∈ xs.toList, g (f x) = g x) : (xs.map f).forM g = xs.forM g := by
  have go : ∀ l : List α, (∀ x ∈ l, g (f x) = g x) → (l.map f).forM g = l.forM g := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x r ih =>
        intro hl
        have hstep : (r.map f).forM g = r.forM g := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        change (g (f x) >>= fun _ => (r.map f).forM g) = (g x >>= fun _ => r.forM g)
        rw [hl x (List.mem_cons_self ..), hstep]
  rw [array_forM_toList, array_forM_toList, Array.toList_map]; exact go xs.toList h

private theorem array_forM_ok_iff {α ε : Type} (xs : Array α) (g : α → Except ε Unit) :
    xs.forM g = .ok () ↔ ∀ x ∈ xs.toList, g x = .ok () := by
  rw [array_forM_toList]; induction xs.toList with
  | nil => simp [pure, Except.pure]
  | cons x r ih =>
      change (g x >>= fun _ => r.forM g) = .ok () ↔ _
      rw [except_unit_bind_ok_iff, ih]; simp only [List.mem_cons]
      exact ⟨fun ⟨hx, hr⟩ y hy => hy.elim (· ▸ hx) (hr y), fun h => ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩⟩

theorem Predicate.validate_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ) (p : Predicate)
    (h : ∀ t ∈ p.terms.toList, TermSymsVarsOk S V t) : (p.mapSyms σ ν).validate = p.validate :=
  array_forM_map_eq p.terms _ _ (fun t ht => Term.validate_mapSyms hinjS t (h t ht))
theorem Fact.validate_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ) (f : Fact)
    (h : ∀ t ∈ f.predicate.terms.toList, TermSymsVarsOk S V t) : (f.mapSyms σ ν).validate = f.validate :=
  array_forM_map_eq f.predicate.terms _ _ (fun t ht => by simp [Term.isConstant_mapSyms, Term.validate_mapSyms hinjS t (h t ht)])
mutual
  theorem Op.validate_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ) :
      ∀ op : Op, OpSymsVarsOk S V op → Op.validate (op.mapSyms σ ν) = Op.validate op
    | .value t, h => by
        simp only [OpSymsVarsOk] at h
        simpa [Op.mapSyms, Op.validate] using Term.validate_mapSyms (V := V) (ν := ν) hinjS t h
    | .closure _ (.mk os), h => by
        simp only [OpSymsVarsOk] at h
        simpa [Op.mapSyms, Op.validate] using Op.validateList_mapSyms (V := V) (ν := ν) hinjS os h.2
    | .unary _, _ | .binary _, _ => by simp [Op.mapSyms, Op.validate]
  termination_by op _ => sizeOf op
  theorem Op.validateList_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ) :
      ∀ ops : List Op, (∀ o ∈ ops, OpSymsVarsOk S V o) → Op.validateList (Op.mapSymsList σ ν ops) = Op.validateList ops
    | [], _ => by simp [Op.mapSymsList, Op.validateList]
    | o :: os, h => by simp [Op.mapSymsList, Op.validateList, Op.validate_mapSyms (V := V) hinjS o (h o (List.mem_cons_self ..)),
        Op.validateList_mapSyms (V := V) hinjS os (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  termination_by ops _ => sizeOf ops
end
theorem Expression.validate_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjS : InjOnPred S σ) (e : Expression)
    (h : ∀ o ∈ e.ops.toList, OpSymsVarsOk S V o) : (e.mapSyms σ ν).validate = e.validate := by
  unfold Expression.validate Expression.mapSyms
  simpa [Array.toList_map, Op.mapSymsList_eq_map] using Op.validateList_mapSyms hinjS e.ops.toList h

private theorem foldl_pushUnique_map_cond {V : UInt32 → Prop} {ν : UInt32 → UInt32} (hinjV : InjOnPred V ν)
    (skip : Array UInt32) (hskip : ∀ u ∈ skip.toList, V u) (l : List UInt32) (acc : Array UInt32)
    (hl : ∀ u ∈ l, V u) (ha : ∀ u ∈ acc.toList, V u) :
    (l.map ν).foldl (fun a v => if (skip.map ν).contains v then a else if a.contains v then a else a.push v) (acc.map ν) =
      (l.foldl (fun a v => if skip.contains v then a else if a.contains v then a else a.push v) acc).map ν ∧
    ∀ u ∈ (l.foldl (fun a v => if skip.contains v then a else if a.contains v then a else a.push v) acc).toList, V u := by
  induction l generalizing acc with
  | nil => exact ⟨rfl, ha⟩
  | cons v rest ih =>
      have hv := hl v (List.mem_cons_self ..)
      simp only [List.map_cons, List.foldl_cons, array_contains_map_inj hinjV skip v hskip hv]
      by_cases hsc : skip.contains v = true
      · simp only [hsc, ↓reduceIte]; exact ih acc (fun u hu => hl u (List.mem_cons_of_mem _ hu)) ha
      · have hp : (if (acc.map ν).contains (ν v) then acc.map ν else (acc.map ν).push (ν v)) =
            (if acc.contains v then acc else acc.push v).map ν := by
          rw [array_contains_map_inj hinjV acc v ha hv]; split <;> simp [Array.map_push]
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hp]
        exact ih _ (fun u hu => hl u (List.mem_cons_of_mem _ hu)) (fun u hu => by
          split at hu; · exact ha u hu
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu; exact hu.elim (ha u) (· ▸ hv))

private theorem foldl_pushUnique_map {V : UInt32 → Prop} {ν : UInt32 → UInt32} (hinjV : InjOnPred V ν)
    (l : List UInt32) (acc : Array UInt32) (hl : ∀ u ∈ l, V u) (ha : ∀ u ∈ acc.toList, V u) :
    (l.map ν).foldl (fun a v => if a.contains v then a else a.push v) (acc.map ν) =
      (l.foldl (fun a v => if a.contains v then a else a.push v) acc).map ν ∧
    ∀ u ∈ (l.foldl (fun a v => if a.contains v then a else a.push v) acc).toList, V u := by
  simpa using foldl_pushUnique_map_cond hinjV #[] (by simp) l acc hl ha

mutual
  private theorem Term.collectVars_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjV : InjOnPred V ν) :
      ∀ (t : Term) (acc : Array UInt32), TermSymsVarsOk S V t → (∀ u ∈ acc.toList, V u) →
        Term.collectVariablesAux (t.mapSyms σ ν) (acc.map ν) = (Term.collectVariablesAux t acc).map ν ∧
        ∀ u ∈ (Term.collectVariablesAux t acc).toList, V u
    | .variable id, acc, hv, ha => by
        simp only [TermSymsVarsOk] at hv
        have heq1 : ∀ (a : Array UInt32) (v : UInt32),
            Term.collectVariablesAux (.variable v) a = if a.contains v then a else a.push v :=
          fun a v => by rw [Term.collectVariablesAux]; rfl
        refine ⟨?_, fun u hu => ?_⟩
        · simp only [Term.mapSyms]; rw [heq1, heq1, array_contains_map_inj hinjV acc id ha hv]
          split <;> simp [Array.map_push]
        · rw [heq1] at hu
          by_cases hc : acc.contains id = true
          · simp only [hc, ↓reduceIte] at hu; exact ha u hu
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hu
            exact hu.elim (ha u) (· ▸ hv)
    | .set (.mk xs), acc, h, ha | .array (.mk xs), acc, h, ha => by
        simp only [TermSymsVarsOk] at h
        simpa [Term.mapSyms, Term.collectVariablesAux] using Term.collectVarsList_mapSyms (S := S) (σ := σ) hinjV xs acc h ha
    | .map (.mk xs), acc, h, ha => by
        simp only [TermSymsVarsOk] at h
        simpa [Term.mapSyms, Term.collectVariablesAux] using Term.collectVarsMap_mapSyms (S := S) (σ := σ) hinjV xs acc h ha
    | .integer _, _, _, ha | .string _, _, _, ha | .date _, _, _, ha | .bytes _, _, _, ha | .bool _, _, _, ha | .null, _, _, ha =>
        ⟨by simp [Term.mapSyms, Term.collectVariablesAux], by simpa [Term.collectVariablesAux] using ha⟩
  termination_by t _ _ _ => sizeOf t
  private theorem Term.collectVarsList_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjV : InjOnPred V ν) :
      ∀ (xs : List Term) (acc : Array UInt32), (∀ x ∈ xs, TermSymsVarsOk S V x) → (∀ u ∈ acc.toList, V u) →
        Term.collectVariablesList (Term.mapSymsList σ ν xs) (acc.map ν) = (Term.collectVariablesList xs acc).map ν ∧
        ∀ u ∈ (Term.collectVariablesList xs acc).toList, V u
    | [], _, _, ha => ⟨by simp [Term.mapSymsList, Term.collectVariablesList], by simpa [Term.collectVariablesList] using ha⟩
    | x :: xs, acc, h, ha => by
        obtain ⟨he, ha'⟩ := Term.collectVars_mapSyms (S := S) (σ := σ) hinjV x acc (h x (List.mem_cons_self ..)) ha
        simp only [Term.mapSymsList, Term.collectVariablesList, he]
        exact Term.collectVarsList_mapSyms (S := S) (σ := σ) hinjV xs _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) ha'
  termination_by xs _ _ _ => sizeOf xs
  private theorem Term.collectVarsMap_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjV : InjOnPred V ν) :
      ∀ (xs : List (MapKey × Term)) (acc : Array UInt32),
      (∀ k v, (k, v) ∈ xs → (match k with | .integer _ => True | .string s => S s) ∧ TermSymsVarsOk S V v) →
      (∀ u ∈ acc.toList, V u) →
        Term.collectVariablesMapList (Term.mapSymsMapEntries σ ν xs) (acc.map ν) = (Term.collectVariablesMapList xs acc).map ν ∧
        ∀ u ∈ (Term.collectVariablesMapList xs acc).toList, V u
    | [], _, _, ha => ⟨by simp [Term.mapSymsMapEntries, Term.collectVariablesMapList], by simpa [Term.collectVariablesMapList] using ha⟩
    | (k, v) :: xs, acc, h, ha => by
        obtain ⟨he, ha'⟩ := Term.collectVars_mapSyms (S := S) (σ := σ) hinjV v acc (h k v (List.mem_cons_self ..)).2 ha
        simp only [Term.mapSymsMapEntries, Term.collectVariablesMapList, he]
        exact Term.collectVarsMap_mapSyms (S := S) (σ := σ) hinjV xs _ (fun k' v' hm => h k' v' (List.mem_cons_of_mem _ hm)) ha'
  termination_by xs _ _ _ => sizeOf xs
end

private theorem Predicate.vars_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjV : InjOnPred V ν) (p : Predicate)
    (h : ∀ t ∈ p.terms.toList, TermSymsVarsOk S V t) :
    (p.mapSyms σ ν).variables = p.variables.map ν ∧ ∀ u ∈ p.variables.toList, V u := by
  have go : ∀ (ts : List Term) (acc : Array UInt32), (∀ t ∈ ts, TermSymsVarsOk S V t) → (∀ u ∈ acc.toList, V u) →
      (ts.map (Term.mapSyms σ ν)).foldl (fun a t => Term.collectVariablesAux t a) (acc.map ν) =
        (ts.foldl (fun a t => Term.collectVariablesAux t a) acc).map ν ∧
      ∀ u ∈ (ts.foldl (fun a t => Term.collectVariablesAux t a) acc).toList, V u := by
    intro ts; induction ts with
    | nil => intro _ _ ha; exact ⟨rfl, ha⟩
    | cons t r ih =>
        intro acc ht ha; obtain ⟨he, ha'⟩ := Term.collectVars_mapSyms (S := S) (σ := σ) hinjV t acc (ht t (List.mem_cons_self ..)) ha
        simp only [List.map_cons, List.foldl_cons, he]; exact ih _ (fun x hx => ht x (List.mem_cons_of_mem _ hx)) ha'
  unfold Predicate.variables Predicate.mapSyms; dsimp only
  have h1 := go p.terms.toList #[] h (by simp)
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  simpa only [Array.map_empty] using h1

mutual
  private theorem Op.freeVarsAux_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjV : InjOnPred V ν) :
      ∀ (op : Op) (bound acc : Array UInt32), OpSymsVarsOk S V op →
        (∀ u ∈ bound.toList, V u) → (∀ u ∈ acc.toList, V u) →
        Op.freeVariablesAux (bound.map ν) (op.mapSyms σ ν) (acc.map ν) = (Op.freeVariablesAux bound op acc).map ν ∧
        ∀ u ∈ (Op.freeVariablesAux bound op acc).toList, V u
    | .value t, bound, acc, ht, hb, ha => by
        simp only [OpSymsVarsOk] at ht
        obtain ⟨htv, htvV⟩ := Term.collectVars_mapSyms (S := S) (σ := σ) hinjV t #[] ht (by simp)
        have hstep : ∀ (b a : Array UInt32) (tm : Term),
            Op.freeVariablesAux b (.value tm) a =
            (Term.variables tm).toList.foldl (fun ac v => if b.contains v then ac else if ac.contains v then ac else ac.push v) a :=
          fun b a tm => by rw [Op.freeVariablesAux, ← Array.foldl_toList]; rfl
        simp only [Op.mapSyms]; rw [hstep, hstep]
        have htv' : (Term.variables (t.mapSyms σ ν)).toList = (Term.variables t).toList.map ν := by
          unfold Term.variables
          have h0 : (t.mapSyms σ ν).collectVariablesAux #[] = (t.collectVariablesAux #[]).map ν := by simpa using htv
          rw [h0, Array.toList_map]
        rw [htv']
        exact foldl_pushUnique_map_cond hinjV bound hb (Term.variables t).toList acc (by simpa [Term.variables] using htvV) ha
    | .closure ps (.mk os), bound, acc, h, hb, ha => by
        simp only [OpSymsVarsOk] at h
        obtain ⟨hbd, hb'⟩ := foldl_pushUnique_map hinjV ps.toList bound h.1 hb
        have hstep : ∀ (b a : Array UInt32) (qs : Array UInt32) (l : List Op),
            Op.freeVariablesAux b (.closure qs l.toArray) a =
            Op.freeVariablesList (qs.toList.foldl (fun ac v => if ac.contains v then ac else ac.push v) b) l a :=
          fun b a qs l => by rw [Op.freeVariablesAux, ← Array.foldl_toList]; rfl
        simp only [Op.mapSyms]; rw [hstep, hstep, Array.toList_map, hbd]
        exact Op.freeVarsList_mapSyms (S := S) (σ := σ) hinjV os _ acc h.2 hb' ha
    | .unary _, _, _, _, _, ha | .binary _, _, _, _, _, ha => ⟨by simp [Op.mapSyms, Op.freeVariablesAux], by simpa [Op.freeVariablesAux] using ha⟩
  termination_by op _ _ _ _ _ => sizeOf op
  private theorem Op.freeVarsList_mapSyms {S : UInt64 → Prop} {V : UInt32 → Prop}
      {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} (hinjV : InjOnPred V ν) :
      ∀ (ops : List Op) (bound acc : Array UInt32), (∀ o ∈ ops, OpSymsVarsOk S V o) →
        (∀ u ∈ bound.toList, V u) → (∀ u ∈ acc.toList, V u) →
        Op.freeVariablesList (bound.map ν) (Op.mapSymsList σ ν ops) (acc.map ν) = (Op.freeVariablesList bound ops acc).map ν ∧
        ∀ u ∈ (Op.freeVariablesList bound ops acc).toList, V u
    | [], _, _, _, _, ha => ⟨by simp [Op.mapSymsList, Op.freeVariablesList], by simpa [Op.freeVariablesList] using ha⟩
    | o :: os, bound, acc, h, hb, ha => by
        obtain ⟨he, ha'⟩ := Op.freeVarsAux_mapSyms (S := S) (σ := σ) hinjV o bound acc (h o (List.mem_cons_self ..)) hb ha
        simp only [Op.mapSymsList, Op.freeVariablesList, he]
        exact Op.freeVarsList_mapSyms (S := S) (σ := σ) hinjV os bound _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) hb ha'
  termination_by ops _ _ _ _ _ => sizeOf ops
end

theorem Rule.validate_mapSyms_ok_iff {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} {κ : Int64 → Int64}
    (hinjS : InjOnPred S σ) (hinjV : InjOnPred V ν) (r : Rule) (hr : RuleSymsVarsOk S V r) :
    (r.mapSyms σ ν κ).validate = .ok () ↔ r.validate = .ok () := by
  obtain ⟨hh, hb, he⟩ := hr
  have h1 := Predicate.validate_mapSyms (V := V) (ν := ν) hinjS r.head hh
  have h2 := array_forM_map_eq r.body _ _ (fun p hp => Predicate.validate_mapSyms (V := V) (ν := ν) hinjS p (hb p hp))
  have h3 := array_forM_map_eq r.expressions _ _ (fun e he' => Expression.validate_mapSyms (V := V) (ν := ν) hinjS e (he e he'))
  have hbv : (r.body.map (Predicate.mapSyms σ ν)).foldl (init := #[]) (fun ac p => p.variables.foldl (fun a v => if a.contains v then a else a.push v) ac) =
      (r.body.foldl (init := #[]) (fun ac p => p.variables.foldl (fun a v => if a.contains v then a else a.push v) ac)).map ν ∧
      ∀ u ∈ (r.body.foldl (init := #[]) (fun ac p => p.variables.foldl (fun a v => if a.contains v then a else a.push v) ac)).toList, V u := by
    have go : ∀ (ps : List Predicate) (acc : Array UInt32), (∀ p ∈ ps, ∀ t ∈ p.terms.toList, TermSymsVarsOk S V t) →
        (∀ u ∈ acc.toList, V u) →
        (ps.map (Predicate.mapSyms σ ν)).foldl (fun ac p => p.variables.foldl (fun a v => if a.contains v then a else a.push v) ac) (acc.map ν) =
          (ps.foldl (fun ac p => p.variables.foldl (fun a v => if a.contains v then a else a.push v) ac) acc).map ν ∧
        ∀ u ∈ (ps.foldl (fun ac p => p.variables.foldl (fun a v => if a.contains v then a else a.push v) ac) acc).toList, V u := by
      intro ps; induction ps with
      | nil => intro _ _ ha; exact ⟨rfl, ha⟩
      | cons p rest ih =>
          intro acc hp ha
          obtain ⟨hpv, hpV⟩ := Predicate.vars_mapSyms (S := S) (σ := σ) (ν := ν) hinjV p (hp p (List.mem_cons_self ..))
          obtain ⟨hstep, ha'⟩ := foldl_pushUnique_map hinjV p.variables.toList acc hpV ha
          simp only [List.map_cons, List.foldl_cons, hpv]
          rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, hstep]
          exact ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) ha'
    have h0 := go r.body.toList #[] hb (by simp)
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
    simpa only [Array.map_empty] using h0
  set bv := r.body.foldl (init := #[]) (fun ac p => p.variables.foldl (fun a v => if a.contains v then a else a.push v) ac)
  have hforList : ∀ {α : Type} (l : List α) (step : α → Except ValidationError PUnit),
      ((forIn (m := Except ValidationError) l PUnit.unit
          (fun x _ => do step x; pure (ForInStep.yield PUnit.unit)) : Except ValidationError PUnit) = .ok PUnit.unit) ↔
      (∀ x ∈ l, step x = .ok PUnit.unit) := by
    intro α l step; induction l with
    | nil => simp [pure, Except.pure]
    | cons x rest ih =>
        rw [List.forIn_cons]
        cases hx : step x with
        | error e => simp [Bind.bind, Except.bind, hx]
        | ok u =>
            cases u
            simp only [Bind.bind, Except.bind, pure, Except.pure, List.mem_cons, forall_eq_or_imp, hx, true_and]
            exact ih
  have hforVar : ∀ (a ws : Array UInt32) (mkErr : UInt32 → ValidationError),
      ((forIn (m := Except ValidationError) ws PUnit.unit (fun v _ =>
          if (!a.contains v) = true then do throw (mkErr v); pure (ForInStep.yield PUnit.unit)
          else pure (ForInStep.yield PUnit.unit)) : Except ValidationError PUnit) = .ok PUnit.unit) ↔
      (∀ v ∈ ws.toList, a.contains v = true) := by
    intro a ws mkErr
    have heq : (fun v (_ : PUnit) =>
        if (!a.contains v) = true then (do throw (mkErr v); pure (ForInStep.yield PUnit.unit) : Except ValidationError (ForInStep PUnit))
        else pure (ForInStep.yield PUnit.unit)) =
      (fun v _ => do (if (!a.contains v) = true then throw (mkErr v) else pure PUnit.unit); pure (ForInStep.yield PUnit.unit)) := by
      funext v _; cases hc : a.contains v <;> simp [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    rw [heq, ← Array.forIn_toList, hforList]
    exact forall₂_congr fun v _ => by cases a.contains v <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  have hvarOk : ∀ (vs : Array UInt32), (∀ u ∈ vs.toList, V u) →
      ((∀ v ∈ (vs.map ν).toList, (bv.map ν).contains v = true) ↔ (∀ v ∈ vs.toList, bv.contains v = true)) := by
    intro vs hvs; rw [array_forall_map_iff]
    exact forall₂_congr fun v hv => by rw [array_contains_map_inj hinjV bv v hbv.2 (hvs v hv)]
  obtain ⟨hvH, hvHV⟩ := Predicate.vars_mapSyms (S := S) (σ := σ) (ν := ν) hinjV r.head hh
  have hheadIff := hvarOk r.head.variables hvHV
  have hexprIff :
      (∀ e ∈ (r.expressions.map (Expression.mapSyms σ ν)).toList, ∀ v ∈ e.freeVariables.toList, (bv.map ν).contains v = true) ↔
      (∀ e ∈ r.expressions.toList, ∀ v ∈ e.freeVariables.toList, bv.contains v = true) := by
    rw [array_forall_map_iff]
    refine forall₂_congr fun e he' => ?_
    obtain ⟨hef, heV⟩ := Op.freeVarsList_mapSyms (S := S) (σ := σ) (ν := ν) hinjV e.ops.toList #[] #[] (he e he') (by simp) (by simp)
    have hef' : (e.mapSyms σ ν).freeVariables = e.freeVariables.map ν := by
      unfold Expression.freeVariables Expression.mapSyms; dsimp only
      rw [Array.toList_map, ← Op.mapSymsList_eq_map]; simpa only [Array.map_empty] using hef
    rw [hef']
    exact hvarOk e.freeVariables (by simpa [Expression.freeVariables] using heV)
  have hforExpr : ∀ (a : Array UInt32) (es : Array Expression),
      ((forIn (m := Except ValidationError) es PUnit.unit (fun e _ => do
          forIn (m := Except ValidationError) e.freeVariables PUnit.unit (fun v _ =>
            if (!a.contains v) = true then do throw (ValidationError.unboundExpressionVariable v); pure (ForInStep.yield PUnit.unit)
            else pure (ForInStep.yield PUnit.unit))
          pure (ForInStep.yield PUnit.unit)) : Except ValidationError PUnit) = .ok PUnit.unit) ↔
      (∀ e ∈ es.toList, ∀ v ∈ e.freeVariables.toList, a.contains v = true) := by
    intro a es
    rw [← Array.forIn_toList, hforList]
    exact forall₂_congr fun e _ => hforVar a e.freeVariables ValidationError.unboundExpressionVariable
  unfold Rule.validate Rule.mapSyms; dsimp only
  rw [h1, h2, h3, except_unit_bind_ok_iff, except_unit_bind_ok_iff, except_unit_bind_ok_iff,
      except_unit_bind_ok_iff, except_unit_bind_ok_iff, except_unit_bind_ok_iff,
      except_unit_bind_ok_iff, except_unit_bind_ok_iff, except_unit_bind_ok_iff, except_unit_bind_ok_iff]
  change (_ ∧ _ ∧ _ ∧
      ((forIn (m := Except ValidationError) _ PUnit.unit _ : Except ValidationError PUnit) = .ok PUnit.unit) ∧
      ((forIn (m := Except ValidationError) _ PUnit.unit _ : Except ValidationError PUnit) = .ok PUnit.unit) ∧
      (pure PUnit.unit : Except ValidationError PUnit) = .ok PUnit.unit) ↔ _
  have hbv' : (Array.foldl (fun acc p => Array.foldl (fun a v => if a.contains v = true then a else a.push v) acc p.variables)
      #[] (Array.map (Predicate.mapSyms σ ν) r.body)) = Array.map ν bv := hbv.1
  have hL : (forIn (m := Except ValidationError) (Predicate.mapSyms σ ν r.head).variables PUnit.unit (fun v _ =>
        if (!(Array.map ν bv).contains v) = true then do throw (ValidationError.unboundHeadVariable v); pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) : Except ValidationError PUnit) = .ok PUnit.unit ↔
      (forIn (m := Except ValidationError) r.head.variables PUnit.unit (fun v _ =>
        if (!bv.contains v) = true then do throw (ValidationError.unboundHeadVariable v); pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) : Except ValidationError PUnit) = .ok PUnit.unit := by
    rw [hvH, hforVar, hforVar]; exact hheadIff
  have hR : (forIn (m := Except ValidationError) (r.expressions.map (Expression.mapSyms σ ν)) PUnit.unit (fun e _ => do
        forIn (m := Except ValidationError) e.freeVariables PUnit.unit (fun v _ =>
          if (!(Array.map ν bv).contains v) = true then do throw (ValidationError.unboundExpressionVariable v); pure (ForInStep.yield PUnit.unit)
          else pure (ForInStep.yield PUnit.unit))
        pure (ForInStep.yield PUnit.unit)) : Except ValidationError PUnit) = .ok PUnit.unit ↔
      (forIn (m := Except ValidationError) r.expressions PUnit.unit (fun e _ => do
        forIn (m := Except ValidationError) e.freeVariables PUnit.unit (fun v _ =>
          if (!bv.contains v) = true then do throw (ValidationError.unboundExpressionVariable v); pure (ForInStep.yield PUnit.unit)
          else pure (ForInStep.yield PUnit.unit))
        pure (ForInStep.yield PUnit.unit)) : Except ValidationError PUnit) = .ok PUnit.unit := by
    rw [hforExpr, hforExpr]; exact hexprIff
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← hbv'] at hL hR
  exact and_congr hL (and_congr hR Iff.rfl)

theorem Check.validate_mapSyms_ok_iff {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} {κ : Int64 → Int64}
    (hinjS : InjOnPred S σ) (hinjV : InjOnPred V ν) (c : Check)
    (hc : ∀ q ∈ c.queries.toList, RuleSymsVarsOk S V q) :
    (c.mapSyms σ ν κ).validate = .ok () ↔ c.validate = .ok () := by
  unfold Check.validate Check.mapSyms; dsimp only
  simp only [show (c.queries.map (Rule.mapSyms σ ν κ)).isEmpty = c.queries.isEmpty by simp [Array.isEmpty]]
  by_cases he : c.queries.isEmpty = true
  · simp [he, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, array_forM_ok_iff, array_forall_map_iff]
    exact forall₂_congr fun q hq => Rule.validate_mapSyms_ok_iff hinjS hinjV q (hc q hq)

theorem Policy.validate_mapSyms_ok_iff {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} {κ : Int64 → Int64}
    (hinjS : InjOnPred S σ) (hinjV : InjOnPred V ν) (p : Policy)
    (hp : ∀ q ∈ p.queries.toList, RuleSymsVarsOk S V q) :
    (p.mapSyms σ ν κ).validate = .ok () ↔ p.validate = .ok () := by
  unfold Policy.validate Policy.mapSyms; dsimp only
  simp only [show (p.queries.map (Rule.mapSyms σ ν κ)).isEmpty = p.queries.isEmpty by simp [Array.isEmpty]]
  by_cases he : p.queries.isEmpty = true
  · simp [he, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, array_forM_ok_iff, array_forall_map_iff]
    exact forall₂_congr fun q hq => Rule.validate_mapSyms_ok_iff hinjS hinjV q (hp q hq)

theorem validateBlockAst_mapSyms_ok_iff {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} {κ : Int64 → Int64}
    (hinjS : InjOnPred S σ) (hinjV : InjOnPred V ν) (i j : Nat) (blk : Protobuf.Block)
    (hf : ∀ f ∈ blk.facts.toList, ∀ t ∈ f.predicate.terms.toList, TermSymsVarsOk S V t)
    (hr : ∀ r ∈ blk.rules.toList, RuleSymsVarsOk S V r)
    (hc : ∀ c ∈ blk.checks.toList, ∀ q ∈ c.queries.toList, RuleSymsVarsOk S V q) :
    validateBlockAst j (Block.mapSyms σ ν κ blk) = .ok () ↔ validateBlockAst i blk = .ok () := by
  rw [validateBlockAst_ok_iff, validateBlockAst_ok_iff]; simp only [Block.mapSyms, array_forall_map_iff]
  exact and_congr
    (forall₂_congr fun f hm => by rw [Fact.validate_mapSyms hinjS f (hf f hm)])
    (and_congr
      (forall₂_congr fun r hm => Rule.validate_mapSyms_ok_iff hinjS hinjV r (hr r hm))
      (forall₂_congr fun c hm => Check.validate_mapSyms_ok_iff hinjS hinjV c (hc c hm)))

theorem validateAuthorizerItems_mapSyms_ok_iff {S : UInt64 → Prop} {V : UInt32 → Prop}
    {σ : UInt64 → UInt64} {ν : UInt32 → UInt32} {κ : Int64 → Int64}
    (hinjS : InjOnPred S σ) (hinjV : InjOnPred V ν)
    (scopes : Array Scope) (facts : Array Fact) (rules : Array Rule)
    (checks : Array Check) (policies : Array Policy)
    (hf : ∀ f ∈ facts.toList, ∀ t ∈ f.predicate.terms.toList, TermSymsVarsOk S V t)
    (hr : ∀ r ∈ rules.toList, RuleSymsVarsOk S V r)
    (hc : ∀ c ∈ checks.toList, ∀ q ∈ c.queries.toList, RuleSymsVarsOk S V q)
    (hp : ∀ p ∈ policies.toList, ∀ q ∈ p.queries.toList, RuleSymsVarsOk S V q) :
    validateAuthorizerItems (scopes.map (Scope.mapSyms κ)) (facts.map (Fact.mapSyms σ ν))
      (rules.map (Rule.mapSyms σ ν κ)) (checks.map (Check.mapSyms σ ν κ))
      (policies.map (Policy.mapSyms σ ν κ)) = .ok () ↔
    validateAuthorizerItems scopes facts rules checks policies = .ok () := by
  have hprev : Scope.previous ∈ (scopes.map (Scope.mapSyms κ)).toList ↔ Scope.previous ∈ scopes.toList := by
    simp only [Array.toList_map, List.mem_map]
    exact ⟨fun ⟨s, hm, he⟩ => by cases s with | previous => exact hm | authority => cases he | publicKey _ => simp [Scope.mapSyms] at he,
      fun hm => ⟨.previous, hm, rfl⟩⟩
  rw [validateAuthorizerItems_ok_iff, validateAuthorizerItems_ok_iff]; simp only [hprev, array_forall_map_iff]
  exact and_congr_right fun _ => and_congr
    (forall₂_congr fun f hm => by rw [Fact.validate_mapSyms hinjS f (hf f hm)])
    (and_congr
      (forall₂_congr fun r hm => Rule.validate_mapSyms_ok_iff hinjS hinjV r (hr r hm))
      (and_congr
        (forall₂_congr fun c hm => Check.validate_mapSyms_ok_iff hinjS hinjV c (hc c hm))
        (forall₂_congr fun p hm => Policy.validate_mapSyms_ok_iff hinjS hinjV p (hp p hm))))

end BiscuitProofs.Authorizer
