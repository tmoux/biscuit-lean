import Biscuit.Authorizer
import BiscuitProofs.Crypto.VerifySpec
import BiscuitProofs.Format.CodecSoundness
import BiscuitProofs.Datalog.Common
import BiscuitProofs.Datalog.SymbolInvariance

/-!
# Token Builder Correctness & End-to-End Completeness (`BiscuitProofs.Authorizer.Completeness`)

Composes `VerifySpec` (`ChainValid` / `PerfectlyComplete`), `DatalogRoundtrip` (`block_roundtrip`),
`MessageRoundtrip` (`rawToken_roundtrip`), and `SymbolTable` invariants to prove:
1. Total symbol remapping (`remap_ok_of_validateBlockSymbols`) and authorizer loading
   (`parseToken_implies_addToken_ok_of_astValid`).
2. `BuiltTokenValid`: the combined cryptographic, canonical-encoding, version, AST, and
   symbol-table invariant preserved by every token builder API.
3. End-to-end wire + authorizer completeness (`builtTokenValid_parseToken_and_addToken`).
4. Preservation and totality across `createToken`, `attenuateToken`,
   `createThirdPartyRequest` → `createThirdPartyBlock` → `appendThirdPartyBlock`, and `sealToken`,
   plus a multi-step lifecycle composition theorem (`buildFullToken_end_to_end_complete`).
-/

namespace BiscuitProofs.Authorizer

open Biscuit
open Biscuit.Crypto
open Biscuit.Crypto.Payload
open Biscuit.Format
open Biscuit.Format.Protobuf
open Biscuit.Datalog
open Biscuit.Datalog.Parser
open BiscuitProofs.Crypto
open BiscuitProofs.Format
open BiscuitProofs.Datalog
open OracleSpec OracleComp

/-! ### 1. Total Symbol Remapping & Authorizer Loading -/

/-- A `RemapM` computation succeeds on `dst` iff a pure `dst`-independent proposition `P` holds,
    and whenever it succeeds it extends `dst` append-only for both strings and public keys. -/
private def RemapValid {α : Type} (m : RemapM α) (P : Prop) : Prop :=
  ∀ dst,
    (∀ a dst', m.run dst = .ok (a, dst') → P ∧ SymbolTableExtendsFull dst dst') ∧
    (P → ∃ a dst', m.run dst = .ok (a, dst'))

private theorem remapValid_pure {α : Type} (a : α) : RemapValid (pure a) True := by
  intro dst
  refine ⟨fun _ dst' h => ?_, fun _ => ⟨a, dst, rfl⟩⟩
  simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]; exact ⟨trivial, SymbolTableExtendsFull.refl _⟩

private theorem remapValid_bind {α β : Type} {m : RemapM α} {f : α → RemapM β}
    {P Q : Prop} (hm : RemapValid m P) (hf : ∀ a, RemapValid (f a) Q) :
    RemapValid (m >>= f) (P ∧ Q) := by
  intro dst
  refine ⟨fun b dst'' h => ?_, fun ⟨hp, hq⟩ => ?_⟩
  · change (m.run dst >>= fun p => (f p.1).run p.2) = .ok (b, dst'') at h
    cases h1 : m.run dst with
    | error _ => rw [h1] at h; cases h
    | ok p =>
        rw [h1] at h
        obtain ⟨hp, he1⟩ := (hm dst).1 p.1 p.2 h1
        obtain ⟨hq, he2⟩ := (hf p.1 p.2).1 b dst'' h
        exact ⟨⟨hp, hq⟩, he1.trans he2⟩
  · obtain ⟨a, mid, h1⟩ := (hm dst).2 hp
    obtain ⟨b, dst', h2⟩ := (hf a mid).2 hq
    refine ⟨b, dst', ?_⟩
    change (m.run dst >>= fun p => (f p.1).run p.2) = .ok (b, dst')
    rw [h1]; exact h2

private theorem remapValid_map {α β : Type} (g : α → β) {m : RemapM α} {P : Prop}
    (hm : RemapValid m P) : RemapValid (g <$> m) P := by
  intro dst
  refine ⟨fun b dst' h => ?_, fun hp => ?_⟩
  · change (m.run dst >>= fun p => pure (g p.1, p.2)) = .ok (b, dst') at h
    cases h1 : m.run dst with
    | error _ => rw [h1] at h; cases h
    | ok p =>
        rw [h1] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact (hm dst).1 p.1 p.2 h1
  · obtain ⟨a, dst', h1⟩ := (hm dst).2 hp
    refine ⟨g a, dst', ?_⟩
    change (m.run dst >>= fun p => pure (g p.1, p.2)) = .ok (g a, dst')
    rw [h1]; rfl

private theorem remapValid_iff {α : Type} {m : RemapM α} {P Q : Prop}
    (hm : RemapValid m P) (hiff : P ↔ Q) : RemapValid m Q := by
  intro dst
  exact ⟨fun a dst' h => ⟨hiff.mp ((hm dst).1 a dst' h).1, ((hm dst).1 a dst' h).2⟩,
    fun hq => (hm dst).2 (hiff.mpr hq)⟩

private theorem remapValid_listMapM {α β : Type} (f : α → RemapM β) (P : α → Prop)
    (hf : ∀ a, RemapValid (f a) (P a)) (xs : List α) :
    RemapValid (xs.mapM f) (∀ x ∈ xs, P x) := by
  induction xs with
  | nil =>
      exact remapValid_iff (remapValid_pure ([] : List β)) (by simp)
  | cons x rest ih =>
      have hstep : RemapValid (f x >>= fun b => (b :: ·) <$> rest.mapM f)
          (P x ∧ ∀ y ∈ rest, P y) :=
        remapValid_bind (hf x) (fun b => remapValid_map (b :: ·) ih)
      have heq : (x :: rest).mapM f = (f x >>= fun b => (b :: ·) <$> rest.mapM f) := by
        rw [List.mapM_cons]
        simp only [map_eq_pure_bind]
      rw [heq]
      exact remapValid_iff hstep ⟨fun ⟨hx, hr⟩ y hy => by
        rcases List.mem_cons.mp hy with rfl | hm
        · exact hx
        · exact hr y hm,
        fun hall => ⟨hall x (List.mem_cons_self ..),
          fun y hy => hall y (List.mem_cons_of_mem x hy)⟩⟩

private theorem remapValid_arrayMapM {α β : Type} (f : α → RemapM β) (P : α → Prop)
    (hf : ∀ a, RemapValid (f a) (P a)) (xs : Array α) :
    RemapValid (xs.mapM f) (∀ x ∈ xs.toList, P x) := by
  rw [Array.mapM_eq_mapM_toList]
  exact remapValid_map List.toArray (remapValid_listMapM f P hf xs.toList)

private theorem remapSym_valid (src : SymbolTable) (idx : UInt64) :
    RemapValid (remapSym src idx) (src.resolve? idx).isSome := by
  intro dst
  unfold remapSym SymbolTable.resolve
  cases hr : src.resolve? idx with
  | none =>
      refine ⟨fun _ _ h => ?_, fun h => by simp at h⟩
      simp only [bind, StateT.bind, StateT.run, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at h
      cases h
  | some s =>
      refine ⟨fun _ dst' h => ?_, fun _ => ?_⟩
      · simp only [bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
          get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
          Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact ⟨rfl, SymbolTableExtendsFull.intern dst s⟩
      · refine ⟨(dst.intern s).2, (dst.intern s).1, ?_⟩
        simp only [bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
          get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set]

private theorem remapVar_valid (src : SymbolTable) (id : UInt32) :
    RemapValid (remapVar src id) ((src.resolve? id.toUInt64).isSome ∨ id.toNat < defaultSymbolOffset) := by
  intro dst
  unfold remapVar
  cases hr : src.resolve? id.toUInt64 with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_or]
      by_cases hlt : id.toNat < defaultSymbolOffset
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun _ dst' h => ?_, fun _ => ⟨id, dst, rfl⟩⟩
        simp only [pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact ⟨trivial, SymbolTableExtendsFull.refl _⟩
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun _ _ h => ?_, fun h => False.elim h⟩
        simp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at h
        cases h
  | some s =>
      simp only [Option.isSome_some, true_or]
      refine ⟨fun _ dst' h => ?_, fun _ => ?_⟩
      · simp only [bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
          get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
          Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact ⟨trivial, SymbolTableExtendsFull.intern dst s⟩
      · refine ⟨(dst.intern s).2.toUInt32, (dst.intern s).1, ?_⟩
        simp only [bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
          get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set]

private theorem remapPublicKeyIdx_valid (src : SymbolTable) (pkIdx : Int64) :
    RemapValid (remapPublicKeyIdx src pkIdx)
      (¬ pkIdx.toInt < 0 ∧ (src.resolvePublicKey? pkIdx.toInt.toNat).isSome) := by
  intro dst
  unfold remapPublicKeyIdx SymbolTable.resolvePublicKey
  by_cases hneg : pkIdx.toInt < 0
  · simp only [hneg, not_true_eq_false, false_and, ↓reduceIte]
    refine ⟨fun _ _ h => ?_, fun h => False.elim h⟩
    simp only [bind, StateT.bind, StateT.run, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h
  · simp only [hneg, not_false_eq_true, true_and, ↓reduceIte]
    cases hr : src.resolvePublicKey? pkIdx.toInt.toNat with
    | none =>
        refine ⟨fun _ _ h => ?_, fun h => by simp at h⟩
        simp only [bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at h
        cases h
    | some pk =>
        refine ⟨fun _ dst' h => ?_, fun _ => ?_⟩
        · simp only [bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
            get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
            Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact ⟨rfl, SymbolTableExtendsFull.internPublicKey dst pk⟩
        · refine ⟨Int64.ofNat (dst.internPublicKey pk).2, (dst.internPublicKey pk).1, ?_⟩
          simp only [bind, StateT.bind, StateT.run, Except.bind, pure, StateT.pure, Except.pure,
            get, set, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set]

private def ScopeValid (src : SymbolTable) : Scope → Prop
  | .authority     => True
  | .previous      => True
  | .publicKey idx => ¬ idx.toInt < 0 ∧ (src.resolvePublicKey? idx.toInt.toNat).isSome

private theorem remapScope_valid (src : SymbolTable) (s : Scope) :
    RemapValid (remapScope src s) (ScopeValid src s) := by
  cases s with
  | authority     => exact remapValid_pure Scope.authority
  | previous      => exact remapValid_pure Scope.previous
  | publicKey idx => exact remapValid_map Scope.publicKey (remapPublicKeyIdx_valid src idx)

private def MapKeyValid (src : SymbolTable) : MapKey → Prop
  | .integer _  => True
  | .string sym => (src.resolve? sym).isSome

private theorem remapMapKey_valid (src : SymbolTable) (k : MapKey) :
    RemapValid (remapMapKey src k) (MapKeyValid src k) := by
  cases k with
  | integer v  => exact remapValid_pure (MapKey.integer v)
  | string sym => exact remapValid_map MapKey.string (remapSym_valid src sym)

mutual
  private def TermValid (src : SymbolTable) : Term → Prop
    | .variable id    => (src.resolve? id.toUInt64).isSome ∨ id.toNat < defaultSymbolOffset
    | .string sym     => (src.resolve? sym).isSome
    | .set (.mk xs)   => TermListValid src xs
    | .array (.mk xs) => TermListValid src xs
    | .map (.mk xs)   => MapEntriesValid src xs
    | _               => True

  private def TermListValid (src : SymbolTable) : List Term → Prop
    | []      => True
    | x :: xs => TermValid src x ∧ TermListValid src xs

  private def MapEntriesValid (src : SymbolTable) : List (MapKey × Term) → Prop
    | []           => True
    | (k, v) :: xs => MapKeyValid src k ∧ TermValid src v ∧ MapEntriesValid src xs
end

mutual
  private theorem remapTerm_valid (src : SymbolTable) :
      (t : Term) → RemapValid (remapTerm src t) (TermValid src t)
    | .variable id    => by unfold remapTerm TermValid; exact remapValid_map Term.variable (remapVar_valid src id)
    | .integer v      => by unfold remapTerm TermValid; exact remapValid_pure (Term.integer v)
    | .string sym     => by unfold remapTerm TermValid; exact remapValid_map Term.string (remapSym_valid src sym)
    | .date ts        => by unfold remapTerm TermValid; exact remapValid_pure (Term.date ts)
    | .bytes bs       => by unfold remapTerm TermValid; exact remapValid_pure (Term.bytes bs)
    | .bool b         => by unfold remapTerm TermValid; exact remapValid_pure (Term.bool b)
    | .null           => by unfold remapTerm TermValid; exact remapValid_pure Term.null
    | .set (.mk xs)   => by unfold remapTerm TermValid; exact remapValid_map (Term.set ∘ List.toArray) (remapTermList_valid src xs)
    | .array (.mk xs) => by unfold remapTerm TermValid; exact remapValid_map (Term.array ∘ List.toArray) (remapTermList_valid src xs)
    | .map (.mk xs)   => by unfold remapTerm TermValid; exact remapValid_map (Term.map ∘ List.toArray) (remapMapEntries_valid src xs)
  termination_by t => sizeOf t

  private theorem remapTermList_valid (src : SymbolTable) :
      (l : List Term) → RemapValid (remapTermList src l) (TermListValid src l)
    | []      => by unfold remapTermList TermListValid; exact remapValid_pure ([] : List Term)
    | x :: xs => by
        unfold remapTermList TermListValid
        exact remapValid_iff
          (remapValid_bind (remapTerm_valid src x) fun x' =>
            remapValid_bind (remapTermList_valid src xs) fun xs' =>
              remapValid_pure (x' :: xs'))
          (by simp)
  termination_by l => sizeOf l

  private theorem remapMapEntries_valid (src : SymbolTable) :
      (l : List (MapKey × Term)) → RemapValid (remapMapEntries src l) (MapEntriesValid src l)
    | []           => by unfold remapMapEntries MapEntriesValid; exact remapValid_pure ([] : List (MapKey × Term))
    | (k, v) :: xs => by
        unfold remapMapEntries MapEntriesValid
        exact remapValid_iff
          (remapValid_bind (remapMapKey_valid src k) fun k' =>
            remapValid_bind (remapTerm_valid src v) fun v' =>
              remapValid_bind (remapMapEntries_valid src xs) fun xs' =>
                remapValid_pure ((k', v') :: xs'))
          (by simp)
  termination_by l => sizeOf l
end

private def PredicateValid (src : SymbolTable) (p : Predicate) : Prop :=
  (src.resolve? p.name).isSome ∧ TermListValid src p.terms.toList

private theorem remapPredicate_valid (src : SymbolTable) (p : Predicate) :
    RemapValid (remapPredicate src p) (PredicateValid src p) := by
  unfold remapPredicate PredicateValid
  exact remapValid_iff
    (remapValid_bind (remapSym_valid src p.name) fun n' =>
      remapValid_bind (remapTermList_valid src p.terms.toList) fun ts' =>
        remapValid_pure ({ name := n', terms := ts'.toArray } : Predicate))
    (by simp)

private def FactValid (src : SymbolTable) (f : Fact) : Prop :=
  PredicateValid src f.predicate

private theorem remapFact_valid (src : SymbolTable) (f : Fact) :
    RemapValid (remapFact src f) (FactValid src f) := by
  unfold remapFact FactValid
  exact remapValid_iff
    (remapValid_bind (remapPredicate_valid src f.predicate) fun p' =>
      remapValid_pure ({ predicate := p' } : Fact))
    (by simp)

private def OpUnaryValid (src : SymbolTable) : OpUnary → Prop
  | .ffi name => (src.resolve? name).isSome
  | _         => True

private theorem remapOpUnary_valid (src : SymbolTable) (u : OpUnary) :
    RemapValid (remapOpUnary src u) (OpUnaryValid src u) := by
  cases u with
  | ffi name => exact remapValid_map OpUnary.ffi (remapSym_valid src name)
  | negate   => exact remapValid_pure OpUnary.negate
  | parens   => exact remapValid_pure OpUnary.parens
  | length   => exact remapValid_pure OpUnary.length
  | typeOf   => exact remapValid_pure OpUnary.typeOf

private def OpBinaryValid (src : SymbolTable) : OpBinary → Prop
  | .ffi name => (src.resolve? name).isSome
  | _         => True

private theorem remapOpBinary_valid (src : SymbolTable) (b : OpBinary) :
    RemapValid (remapOpBinary src b) (OpBinaryValid src b) := by
  cases b with
  | ffi name => exact remapValid_map OpBinary.ffi (remapSym_valid src name)
  | _        => exact remapValid_pure _

mutual
  private def OpValid (src : SymbolTable) : Op → Prop
    | .value t             => TermValid src t
    | .unary u             => OpUnaryValid src u
    | .binary b            => OpBinaryValid src b
    | .closure ps (.mk os) =>
        (∀ p ∈ ps.toList, (src.resolve? p.toUInt64).isSome ∨ p.toNat < defaultSymbolOffset) ∧
        OpListValid src os

  private def OpListValid (src : SymbolTable) : List Op → Prop
    | []        => True
    | op :: ops => OpValid src op ∧ OpListValid src ops
end

mutual
  private theorem remapOp_valid (src : SymbolTable) :
      (op : Op) → RemapValid (remapOp src op) (OpValid src op)
    | .value t             => by unfold remapOp OpValid; exact remapValid_map Op.value (remapTerm_valid src t)
    | .unary u             => by unfold remapOp OpValid; exact remapValid_map Op.unary (remapOpUnary_valid src u)
    | .binary b            => by unfold remapOp OpValid; exact remapValid_map Op.binary (remapOpBinary_valid src b)
    | .closure ps (.mk os) => by
        unfold remapOp OpValid
        exact remapValid_iff
          (remapValid_bind
            (remapValid_arrayMapM (remapVar src)
              (fun id => (src.resolve? id.toUInt64).isSome ∨ id.toNat < defaultSymbolOffset)
              (remapVar_valid src) ps) fun ps' =>
            remapValid_bind (remapOpList_valid src os) fun os' =>
              remapValid_pure (Op.closure ps' os'.toArray))
          (by simp)
  termination_by op => sizeOf op

  private theorem remapOpList_valid (src : SymbolTable) :
      (l : List Op) → RemapValid (remapOpList src l) (OpListValid src l)
    | []        => by unfold remapOpList OpListValid; exact remapValid_pure ([] : List Op)
    | op :: ops => by
        unfold remapOpList OpListValid
        exact remapValid_iff
          (remapValid_bind (remapOp_valid src op) fun op' =>
            remapValid_bind (remapOpList_valid src ops) fun ops' =>
              remapValid_pure (op' :: ops'))
          (by simp)
  termination_by l => sizeOf l
end

private def ExpressionValid (src : SymbolTable) (e : Expression) : Prop :=
  OpListValid src e.ops.toList

private theorem remapExpression_valid (src : SymbolTable) (e : Expression) :
    RemapValid (remapExpression src e) (ExpressionValid src e) := by
  unfold remapExpression ExpressionValid
  exact remapValid_iff
    (remapValid_bind (remapOpList_valid src e.ops.toList) fun ops' =>
      remapValid_pure ({ ops := ops'.toArray } : Expression))
    (by simp)

private def RuleValid (src : SymbolTable) (r : Rule) : Prop :=
  PredicateValid src r.head ∧
  (∀ p ∈ r.body.toList, PredicateValid src p) ∧
  (∀ e ∈ r.expressions.toList, ExpressionValid src e) ∧
  (∀ s ∈ r.scopes.toList, ScopeValid src s)

private theorem remapRule_valid (src : SymbolTable) (r : Rule) :
    RemapValid (remapRule src r) (RuleValid src r) := by
  unfold remapRule RuleValid
  exact remapValid_iff
    (remapValid_bind (remapPredicate_valid src r.head) fun head' =>
      remapValid_bind (remapValid_arrayMapM (remapPredicate src) _ (remapPredicate_valid src) r.body) fun body' =>
        remapValid_bind (remapValid_arrayMapM (remapExpression src) _ (remapExpression_valid src) r.expressions) fun exprs' =>
          remapValid_bind (remapValid_arrayMapM (remapScope src) _ (remapScope_valid src) r.scopes) fun scopes' =>
            remapValid_pure ({ head := head', body := body', expressions := exprs', scopes := scopes' } : Rule))
    (by simp)

private def CheckValid (src : SymbolTable) (c : Check) : Prop :=
  ∀ q ∈ c.queries.toList, RuleValid src q

private theorem remapCheck_valid (src : SymbolTable) (c : Check) :
    RemapValid (remapCheck src c) (CheckValid src c) := by
  unfold remapCheck CheckValid
  exact remapValid_iff
    (remapValid_bind (remapValid_arrayMapM (remapRule src) _ (remapRule_valid src) c.queries) fun qs' =>
      remapValid_pure ({ c with queries := qs' } : Check))
    (by simp)

private def BlockSymsValid (src : SymbolTable) (blk : Protobuf.Block) : Prop :=
  (∀ f ∈ blk.facts.toList, FactValid src f) ∧
  (∀ r ∈ blk.rules.toList, RuleValid src r) ∧
  (∀ c ∈ blk.checks.toList, CheckValid src c) ∧
  (∀ s ∈ blk.scope.toList, ScopeValid src s)

private theorem remapBlock_valid (src : SymbolTable) (blk : Protobuf.Block)
    (extKey : Option PublicKey) :
    RemapValid (remapBlock src blk extKey) (BlockSymsValid src blk) := by
  unfold remapBlock BlockSymsValid
  exact remapValid_iff
    (remapValid_bind (remapValid_arrayMapM (remapFact src) _ (remapFact_valid src) blk.facts) fun facts' =>
      remapValid_bind (remapValid_arrayMapM (remapRule src) _ (remapRule_valid src) blk.rules) fun rules' =>
        remapValid_bind (remapValid_arrayMapM (remapCheck src) _ (remapCheck_valid src) blk.checks) fun checks' =>
          remapValid_bind (remapValid_arrayMapM (remapScope src) _ (remapScope_valid src) blk.scope) fun scopes' =>
            remapValid_pure ({
              context := blk.context
              version := blk.version.getD minBlockVersion
              facts := facts'
              rules := rules'
              checks := checks'
              scopes := scopes'
              externalKey := extKey
            } : LoadedBlock))
    (by simp)

/-- **Total symbol remapping**: if `validateBlockSymbols blockSt blk = .ok ()`, then
    remapping `blk` into *any* destination symbol table `dstSt` (and any `extKey`) succeeds
    and extends `dstSt` append-only for both strings and public keys. -/
theorem remap_ok_of_validateBlockSymbols (blockSt : SymbolTable) (blk : Protobuf.Block)
    (hval : validateBlockSymbols blockSt blk = .ok ())
    (dstSt : SymbolTable) (extKey : Option PublicKey) :
    ∃ blk' dstSt',
      (remapBlock blockSt blk extKey).run dstSt = .ok (blk', dstSt') ∧
      SymbolTableExtendsFull dstSt dstSt' := by
  unfold validateBlockSymbols at hval
  cases hr : (remapBlock blockSt blk none).run blockSt with
  | error e => simp [hr, bind, Except.bind] at hval
  | ok p =>
      have hbv : BlockSymsValid blockSt blk := ((remapBlock_valid blockSt blk none blockSt).1 p.1 p.2 hr).1
      obtain ⟨blk', dstSt', hr'⟩ := (remapBlock_valid blockSt blk extKey dstSt).2 hbv
      exact ⟨blk', dstSt', hr', ((remapBlock_valid blockSt blk extKey dstSt).1 blk' dstSt' hr').2⟩

/-- `validateBlockVersion` pass/fail outcome is independent of the error-reporting `blockIdx`. -/
theorem validateBlockVersion_ok_indep_idx {i j : Nat} {is3p : Bool} {blk : Protobuf.Block}
    (h : validateBlockVersion i is3p blk = .ok ()) :
    validateBlockVersion j is3p blk = .ok () := by
  unfold validateBlockVersion at h ⊢
  dsimp only at h ⊢
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i h1
    simp only [h1]
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i h2; simp [h2]

private lemma list_forIn'_congr_ok {α : Type} (l : List α)
    (f g : (a : α) → a ∈ l → Unit → Except AuthError (ForInStep Unit))
    (hfg : ∀ a ha, (f a ha () = .ok (.yield ()) ↔ g a ha () = .ok (.yield ())) ∧
                   (∀ u, f a ha () = .ok (.done u) → False) ∧
                   (∀ u, g a ha () = .ok (.done u) → False))
    (h : forIn' l () f = .ok ()) :
    forIn' l () g = .ok () := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.forIn'_cons] at h ⊢
      cases hf : f x (List.mem_cons_self ..) () with
      | error e => simp [hf, bind, Except.bind] at h
      | ok step =>
          cases step with
          | done u => exact False.elim ((hfg x (List.mem_cons_self ..)).2.1 u hf)
          | yield u =>
              cases u
              have hg : g x (List.mem_cons_self ..) () = .ok (.yield ()) :=
                (hfg x (List.mem_cons_self ..)).1.mp hf
              simp only [hf, hg, bind, Except.bind] at h ⊢
              exact ih (fun a ha => f a (List.mem_cons_of_mem x ha))
                (fun a ha => g a (List.mem_cons_of_mem x ha))
                (fun a ha => hfg a (List.mem_cons_of_mem x ha)) h

private lemma range_forIn'_indep_err (n : Nat)
    (f g : (k : Nat) → k ∈ ([:n] : Std.Legacy.Range) → Unit → Except AuthError (ForInStep Unit))
    (hfg : ∀ k hk,
      (f k hk () = .ok (.yield ()) ↔ g k hk () = .ok (.yield ())) ∧
      (∀ u, f k hk () = .ok (.done u) → False) ∧
      (∀ u, g k hk () = .ok (.done u) → False))
    (h : forIn' ([:n] : Std.Legacy.Range) () f = .ok ()) :
    forIn' ([:n] : Std.Legacy.Range) () g = .ok () := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at h ⊢
  have hmem : ∀ a (ha : a ∈ List.range' 0 ([:n] : Std.Legacy.Range).size 1), a ∈ ([:n] : Std.Legacy.Range) := by
    intro a ha
    rw [List.mem_range'_1] at ha
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at ha
    refine ⟨?_, ?_, by simp [Nat.mod_one]⟩
    · show 0 ≤ a; omega
    · show a < n; omega
  exact list_forIn'_congr_ok _ _ _
    (fun a ha => hfg a (hmem a ha)) h

private lemma range_forIn'_indep_err_contra (n : Nat) {e : AuthError}
    (f g : (k : Nat) → k ∈ ([:n] : Std.Legacy.Range) → Unit → Except AuthError (ForInStep Unit))
    (hfg : ∀ k hk,
      (f k hk () = .ok (.yield ()) ↔ g k hk () = .ok (.yield ())) ∧
      (∀ u, f k hk () = .ok (.done u) → False) ∧
      (∀ u, g k hk () = .ok (.done u) → False))
    (hf : forIn' ([:n] : Std.Legacy.Range) () f = .ok ())
    (hg : forIn' ([:n] : Std.Legacy.Range) () g = .error e) : False := by
  rw [range_forIn'_indep_err n f g hfg hf] at hg
  cases hg

/-- `validateBlockAst` pass/fail outcome is independent of the error-reporting `blockIdx`. -/
theorem validateBlockAst_ok_indep_idx {i j : Nat} {blk : Protobuf.Block}
    (h : validateBlockAst i blk = .ok ()) :
    validateBlockAst j blk = .ok () := by
  unfold validateBlockAst at h ⊢
  simp only [Bind.bind, Except.bind] at h ⊢
  split at h
  · cases h
  · rename_i u1 h1
    cases u1
    split
    · rename_i e h1'
      exact False.elim (range_forIn'_indep_err_contra blk.facts.size _ _
        (fun k hk => by
          cases (blk.facts[k]'(by have := hk.2.1; simpa using this)).validate <;>
            simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure])
        h1 h1')
    · rename_i u1' _
      cases u1'
      split at h
      · cases h
      · rename_i u2 h2
        cases u2
        split
        · rename_i e h2'
          exact False.elim (range_forIn'_indep_err_contra blk.rules.size _ _
            (fun k hk => by
              cases (blk.rules[k]'(by have := hk.2.1; simpa using this)).validate <;>
                simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure])
            h2 h2')
        · rename_i u2' _
          cases u2'
          split at h
          · cases h
          · rename_i u3 h3
            cases u3
            split
            · rename_i e h3'
              exact False.elim (range_forIn'_indep_err_contra blk.checks.size _ _
                (fun k hk => by
                  cases (blk.checks[k]'(by have := hk.2.1; simpa using this)).validate <;>
                    simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure])
                h3 h3')
            · rfl

private theorem parseSignedBlocksLoop_length_and_get (decodeLimits : DecodeLimits) :
    ∀ (sbs : List SignedBlock) (i : Nat) (tokenSt parseSt : SymbolTable)
      (acc outBlks : Array Protobuf.Block),
      parseSignedBlocksLoop decodeLimits i sbs tokenSt acc = .ok (parseSt, outBlks) →
      outBlks.size = acc.size + sbs.length ∧
      ∀ idx (hidx : idx < acc.size), ∃ hb : idx < outBlks.size, outBlks[idx]'hb = acc[idx]'hidx
  | [], _, _, _, acc, outBlks, h => by
      simp only [parseSignedBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨by simp, fun idx hidx => ⟨hidx, rfl⟩⟩
  | sb :: rest, i, tokenSt, parseSt, acc, outBlks, h => by
      unfold parseSignedBlocksLoop at h
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases hdec : decodeBlock sb.block decodeLimits with
      | error _ => rw [hdec] at h; cases h
      | ok blk =>
          rw [hdec] at h; dsimp only at h
          cases hv : validateBlockVersion i sb.externalSignature.isSome blk with
          | error _ => rw [hv] at h; cases h
          | ok _ =>
              rw [hv] at h; dsimp only at h
              cases hfb : tokenSt.forBlock sb.externalSignature.isSome blk.symbols blk.publicKeys with
              | error _ => rw [hfb] at h; cases h
              | ok pair =>
                  rw [hfb] at h; dsimp only at h
                  cases hvs : validateBlockSymbols pair.2 blk with
                  | error _ => rw [hvs] at h; cases h
                  | ok _ =>
                      rw [hvs] at h; dsimp only at h
                      obtain ⟨hlen, hpref⟩ := parseSignedBlocksLoop_length_and_get decodeLimits
                        rest (i + 1) pair.1 parseSt (acc.push blk) outBlks h
                      refine ⟨by simp only [Array.size_push, List.length_cons] at hlen ⊢; omega, ?_⟩
                      intro idx hidx
                      obtain ⟨hb, heq⟩ := hpref idx (by simp; omega)
                      exact ⟨hb, by simpa [Array.getElem_push_lt hidx] using heq⟩

private theorem addTokenBlockStep_ok_of_valid
    (i : Nat) (blk : Protobuf.Block) (extKey : Option PublicKey)
    (tokenSt nextTokenSt blockSt dstSt : SymbolTable)
    (hfb : tokenSt.forBlock extKey.isSome blk.symbols blk.publicKeys = .ok (nextTokenSt, blockSt))
    (hvs : validateBlockSymbols blockSt blk = .ok ())
    (hast : validateBlockAst i blk = .ok ()) :
    ∃ (dstSt' : SymbolTable) (remapped : LoadedBlock),
      Authorizer.addTokenBlockStep i blk extKey tokenSt dstSt = .ok (nextTokenSt, dstSt', remapped) ∧
      SymbolTableExtendsFull dstSt dstSt' := by
  obtain ⟨remapped, dstSt', hrem, hext⟩ := remap_ok_of_validateBlockSymbols blockSt blk hvs dstSt extKey
  refine ⟨dstSt', remapped, ?_, hext⟩
  unfold Authorizer.addTokenBlockStep
  simp only [hfb, hast, hrem, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem addTokenBlocksLoop_of_parse
    (decodeLimits : DecodeLimits) :
    ∀ (sbs : List SignedBlock) (i : Nat) (tokenSt parseSt dstSt : SymbolTable)
      (parseAcc : Array Protobuf.Block) (blks : Array Protobuf.Block) (acc : Array LoadedBlock),
      parseSignedBlocksLoop decodeLimits i sbs tokenSt parseAcc = .ok (parseSt, blks) →
      (∀ k (hk : k < blks.size), k ≥ parseAcc.size → validateBlockAst k (blks[k]'hk) = .ok ()) →
      ∃ (dstSt' : SymbolTable) (loaded : Array LoadedBlock),
        Authorizer.addTokenBlocksLoop i (blks.toList.drop parseAcc.size) sbs tokenSt dstSt acc =
          .ok (dstSt', loaded) ∧
        loaded.size = acc.size + sbs.length ∧
        SymbolTableExtendsFull dstSt dstSt'
  | [], _, _, parseSt, dstSt, parseAcc, blks, acc, hparse, _ => by
      simp only [parseSignedBlocksLoop, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hparse
      rcases hparse with ⟨_, rfl⟩
      refine ⟨dstSt, acc, ?_, by simp, SymbolTableExtendsFull.refl _⟩
      have hdrop : parseAcc.toList.drop parseAcc.size = [] := by simp
      simp [Authorizer.addTokenBlocksLoop, pure, Except.pure, hdrop]
  | sb :: rest, i, tokenSt, parseSt, dstSt, parseAcc, blks, acc, hparse, hast => by
      unfold parseSignedBlocksLoop at hparse
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hparse
      cases hdec : decodeBlock sb.block decodeLimits with
      | error _ => rw [hdec] at hparse; cases hparse
      | ok blk =>
          rw [hdec] at hparse; simp only [] at hparse
          cases hv : validateBlockVersion i sb.externalSignature.isSome blk with
          | error _ => rw [hv] at hparse; cases hparse
          | ok _ =>
              rw [hv] at hparse; simp only [] at hparse
              cases hfb : tokenSt.forBlock sb.externalSignature.isSome blk.symbols blk.publicKeys with
              | error _ => rw [hfb] at hparse; cases hparse
              | ok pair =>
                  rw [hfb] at hparse; simp only [] at hparse
                  cases hvs : validateBlockSymbols pair.2 blk with
                  | error _ => rw [hvs] at hparse; cases hparse
                  | ok _ =>
                      rw [hvs] at hparse; simp only [] at hparse
                      obtain ⟨hlen, hpref⟩ := parseSignedBlocksLoop_length_and_get decodeLimits
                        rest (i + 1) pair.1 parseSt (parseAcc.push blk) blks hparse
                      obtain ⟨hb, heq⟩ := hpref parseAcc.size (by simp)
                      simp only [Array.getElem_push_eq] at heq
                      have hdrop : blks.toList.drop parseAcc.size =
                          blk :: blks.toList.drop (parseAcc.size + 1) := by
                        rw [List.drop_eq_getElem_cons (by simpa using hb)]
                        simpa [Array.getElem_toList] using
                          congrArg (· :: blks.toList.drop (parseAcc.size + 1)) heq
                      have hast_blk : validateBlockAst i blk = .ok () := by
                        have h := hast parseAcc.size hb (Nat.le_refl _)
                        rw [heq] at h
                        exact validateBlockAst_ok_indep_idx h
                      have his3p : (sb.externalSignature.map (·.publicKey)).isSome =
                          sb.externalSignature.isSome := by
                        cases sb.externalSignature <;> rfl
                      obtain ⟨dst1, remapped, hstep, hext1⟩ := addTokenBlockStep_ok_of_valid i blk
                        (sb.externalSignature.map (·.publicKey)) tokenSt pair.1 pair.2 dstSt
                        (by simpa [his3p] using hfb) hvs hast_blk
                      obtain ⟨dst2, loaded, hloop, hsz, hext2⟩ :=
                        addTokenBlocksLoop_of_parse decodeLimits rest (i + 1) pair.1 parseSt dst1
                          (parseAcc.push blk) blks (acc.push remapped) hparse
                          (fun k hk hge => hast k hk (by simp only [Array.size_push] at hge; omega))
                      refine ⟨dst2, loaded, ?_,
                        by simp only [Array.size_push, List.length_cons] at hsz ⊢; omega,
                        hext1.trans hext2⟩
                      rw [hdrop]
                      unfold Authorizer.addTokenBlocksLoop
                      simp only [hstep, bind, Except.bind]
                      simpa [Array.size_push] using hloop

/-- Any `Token` returned by `Biscuit.parseToken` whose decoded blocks pass `validateBlockAst`
    loads into *every* `Authorizer` via `Authorizer.addToken` (extending `auth0.symbols`
    append-only and producing `tok.blocks.size` loaded blocks). -/
theorem parseToken_implies_addToken_ok_of_astValid {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tokBytes : ByteArray)
    (tok : Token) (allowSealed : Bool := true) (limits : DecodeLimits := {})
    (hparse : Biscuit.parseToken S.toSignatureSuite rootPk tokBytes allowSealed limits = .ok tok)
    (hast : ∀ i (hi : i < tok.blocks.size), validateBlockAst i (tok.blocks[i]'hi) = .ok ())
    (auth0 : Authorizer) :
    ∃ auth', auth0.addToken tok = .ok auth' ∧
      auth'.tokenBlocks.size = tok.blocks.size ∧
      SymbolTableExtendsFull auth0.symbols auth'.symbols := by
  unfold Biscuit.parseToken at hparse
  cases hdec : decodeRawToken tokBytes limits with
  | error _ => simp [hdec, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hparse
  | ok raw =>
      simp only [hdec, bind, Except.bind, pure, Except.pure] at hparse
      cases hver : verifyChain S.toSignatureSuite rootPk raw allowSealed with
      | error _ => simp [hver, throw, throwThe, MonadExceptOf.throw] at hparse
      | ok _ =>
          simp only [hver] at hparse
          cases hloop : parseSignedBlocksLoop limits 0 (raw.authority :: raw.blocks.toList)
              SymbolTable.empty (Array.mkEmpty (1 + raw.blocks.size)) with
          | error _ => rw [hloop] at hparse; cases hparse
          | ok res =>
              rw [hloop] at hparse; cases hparse
              have hemp : (Array.mkEmpty (1 + raw.blocks.size) : Array Protobuf.Block).size = 0 := by
                simp [Array.mkEmpty]
              obtain ⟨hlen_eq, _⟩ := parseSignedBlocksLoop_length_and_get limits
                (raw.authority :: raw.blocks.toList) 0 SymbolTable.empty res.1
                (Array.mkEmpty (1 + raw.blocks.size)) res.2 hloop
              obtain ⟨dstSt', loaded, hadd, hsz, hext⟩ :=
                addTokenBlocksLoop_of_parse limits (raw.authority :: raw.blocks.toList) 0
                  SymbolTable.empty res.1 auth0.symbols
                  (Array.mkEmpty (1 + raw.blocks.size)) res.2
                  (Array.mkEmpty res.2.size) hloop
                  (fun k hk _ => hast k hk)
              refine ⟨{ auth0 with symbols := dstSt', tokenBlocks := loaded, world := {}, worldConverged := false },
                ?_, ?_, hext⟩
              · unfold Authorizer.addToken
                have hadd' : Authorizer.addTokenBlocksLoop 0 res.2.toList
                    (raw.authority :: raw.blocks.toList) SymbolTable.empty auth0.symbols
                    #[] = .ok (dstSt', loaded) := by
                  simpa [hemp, Array.mkEmpty_eq] using hadd
                simp only [Array.mkEmpty_eq, hadd', bind, Except.bind, pure, Except.pure]
              · dsimp only
                rw [hsz]; simp [Array.mkEmpty_eq] at hlen_eq ⊢; omega

/-! ### 2. Wire-Size Bridges (`RawTokenFits64` & Block Bounds) -/

private theorem size_le_encodePublicKey' (pk : PublicKey) :
    pk.bytes.size ≤ (encodePublicKey pk).size := by
  unfold encodePublicKey
  have := size_le_fieldBytes 2 pk.bytes
  rw [ByteArray.size_append]; omega

private theorem signedBlockFits64_of_size_lt (sb : SignedBlock)
    (hsz : (encodeSignedBlock sb).size < UInt64.size) :
    SignedBlockFits64 sb := by
  let f1 := fieldBytes 1 sb.block
  let f2 := fieldMessage 2 (encodePublicKey sb.nextKey)
  let f3 := fieldBytes 3 sb.signature
  let f4 := match sb.externalSignature with
    | none => ByteArray.empty
    | some es => fieldMessage 4 (encodeExternalSignature es)
  let f5 := if sb.version == 0 then ByteArray.empty else fieldUInt32 5 sb.version
  have henc : encodeSignedBlock sb = f1 ++ f2 ++ f3 ++ f4 ++ f5 := by
    unfold encodeSignedBlock
    cases h : sb.externalSignature <;> cases hv : (sb.version == 0) <;> simp [f1, f2, f3, f4, f5, h, hv]
  have hall : f1.size + f2.size + f3.size + f4.size + f5.size < UInt64.size := by
    simpa [henc, ByteArray.size_append] using hsz
  have h1 := size_le_fieldBytes 1 sb.block
  have h2 := size_le_fieldMessage 2 (encodePublicKey sb.nextKey)
  have h3 := size_le_fieldBytes 3 sb.signature
  have hnk_enc : (encodePublicKey sb.nextKey).size < UInt64.size := by
    change (encodePublicKey sb.nextKey).size ≤ f2.size at h2; omega
  have hnk_bytes : sb.nextKey.bytes.size < UInt64.size :=
    Nat.lt_of_le_of_lt (size_le_encodePublicKey' sb.nextKey) hnk_enc
  refine ⟨by change sb.block.size ≤ f1.size at h1; omega,
    hnk_bytes, hnk_enc,
    by change sb.signature.size ≤ f3.size at h3; omega, ?_⟩
  intro es hes
  have hf4 : f4 = fieldMessage 4 (encodeExternalSignature es) := by simp [f4, hes]
  have h4 : (encodeExternalSignature es).size ≤ f4.size := by
    rw [hf4]; exact size_le_fieldMessage 4 (encodeExternalSignature es)
  have hes_enc : (encodeExternalSignature es).size < UInt64.size := by omega
  have hes_split : (fieldBytes 1 es.signature).size +
      (fieldMessage 2 (encodePublicKey es.publicKey)).size < UInt64.size := by
    simpa [encodeExternalSignature, ByteArray.size_append] using hes_enc
  have he1 := size_le_fieldBytes 1 es.signature
  have he2 := size_le_fieldMessage 2 (encodePublicKey es.publicKey)
  have hpk_enc : (encodePublicKey es.publicKey).size < UInt64.size := by omega
  exact ⟨by omega,
    Nat.lt_of_le_of_lt (size_le_encodePublicKey' es.publicKey) hpk_enc,
    hpk_enc, hes_enc⟩

private theorem block_bytes_size_le_encodeSignedBlock (sb : SignedBlock) :
    sb.block.size ≤ (encodeSignedBlock sb).size := by
  unfold encodeSignedBlock
  have h1 := size_le_fieldBytes 1 sb.block
  calc sb.block.size
      ≤ (fieldBytes 1 sb.block).size := h1
    _ ≤ (fieldBytes 1 sb.block ++ fieldMessage 2 (encodePublicKey sb.nextKey)).size := by
        simp only [ByteArray.size_append]; omega
    _ ≤ (fieldBytes 1 sb.block ++ fieldMessage 2 (encodePublicKey sb.nextKey) ++
          fieldBytes 3 sb.signature).size := by
        simp only [ByteArray.size_append]; omega
    _ ≤ _ := by
        cases (sb.version == 0) <;> cases sb.externalSignature <;>
          simp only [↓reduceIte, Bool.false_eq_true, ByteArray.size_append] <;> omega

/-- Every component of `raw` fits in 64-bit Protobuf length fields as soon as
    `(encodeRawToken raw).size < UInt64.size`. -/
theorem rawTokenFits64_of_size_lt (raw : RawToken)
    (hsz : (encodeRawToken raw).size < UInt64.size) :
    RawTokenFits64 raw := by
  let withRoot := match raw.rootKeyId with
    | none => ByteArray.empty
    | some id => fieldUInt32 1 id
  let withAuth := withRoot ++ fieldMessage 2 (encodeSignedBlock raw.authority)
  let withBlocks := raw.blocks.toList.foldl
    (fun acc blk => acc ++ fieldMessage 3 (encodeSignedBlock blk)) withAuth
  have henc : encodeRawToken raw = withBlocks ++ fieldMessage 4 (encodeProof raw.proof) := by
    simp only [encodeRawToken, ← Array.foldl_toList]; rfl
  have h1 : withBlocks.size + (fieldMessage 4 (encodeProof raw.proof)).size < UInt64.size := by
    simpa [henc, ByteArray.size_append] using hsz
  have hauth_le : withAuth.size ≤ withBlocks.size :=
    foldl_append_base_size_le (fun blk => fieldMessage 3 (encodeSignedBlock blk)) withAuth raw.blocks.toList
  have hauth_sz : (encodeSignedBlock raw.authority).size ≤ withAuth.size := by
    have := size_le_fieldMessage 2 (encodeSignedBlock raw.authority)
    change (encodeSignedBlock raw.authority).size ≤
      (withRoot ++ fieldMessage 2 (encodeSignedBlock raw.authority)).size
    rw [ByteArray.size_append]; omega
  have hauth_enc : (encodeSignedBlock raw.authority).size < UInt64.size := by omega
  have hpr_le : (encodeProof raw.proof).size ≤ (fieldMessage 4 (encodeProof raw.proof)).size :=
    size_le_fieldMessage 4 (encodeProof raw.proof)
  have hpr_enc : (encodeProof raw.proof).size < UInt64.size := by omega
  have hpr_inner : match raw.proof with
      | .nextSecret s => s.size < UInt64.size
      | .finalSignature s => s.size < UInt64.size := by
    cases hpr : raw.proof with
    | nextSecret s =>
        rw [hpr] at hpr_enc; unfold encodeProof at hpr_enc
        exact Nat.lt_of_le_of_lt (size_le_fieldBytes 1 s) hpr_enc
    | finalSignature s =>
        rw [hpr] at hpr_enc; unfold encodeProof at hpr_enc
        exact Nat.lt_of_le_of_lt (size_le_fieldBytes 2 s) hpr_enc
  refine ⟨signedBlockFits64_of_size_lt raw.authority hauth_enc, hauth_enc, ?_, hpr_inner, hpr_enc⟩
  intro blk hblk
  have hmem : (fieldMessage 3 (encodeSignedBlock blk)).size ≤ withBlocks.size :=
    foldl_append_mem_size_le (fun b => fieldMessage 3 (encodeSignedBlock b))
      withAuth raw.blocks.toList hblk
  have hblk_le : (encodeSignedBlock blk).size ≤ (fieldMessage 3 (encodeSignedBlock blk)).size :=
    size_le_fieldMessage 3 (encodeSignedBlock blk)
  have hblk_enc : (encodeSignedBlock blk).size < UInt64.size := by omega
  exact ⟨signedBlockFits64_of_size_lt blk hblk_enc, hblk_enc⟩

/-- Every block payload inside `raw` is no larger than `encodeRawToken raw`. -/
theorem block_size_le_encodeRawToken (raw : RawToken) {i : Nat} (hi : i ≤ raw.blocks.size) :
    (blockAt raw i).block.size ≤ (encodeRawToken raw).size := by
  let withRoot := match raw.rootKeyId with
    | none => ByteArray.empty
    | some id => fieldUInt32 1 id
  let withAuth := withRoot ++ fieldMessage 2 (encodeSignedBlock raw.authority)
  let withBlocks := raw.blocks.toList.foldl
    (fun acc blk => acc ++ fieldMessage 3 (encodeSignedBlock blk)) withAuth
  have henc : encodeRawToken raw = withBlocks ++ fieldMessage 4 (encodeProof raw.proof) := by
    simp only [encodeRawToken, ← Array.foldl_toList]; rfl
  have hwb_le : withBlocks.size ≤ (encodeRawToken raw).size := by
    rw [henc, ByteArray.size_append]; omega
  cases i with
  | zero =>
      have hauth_le : withAuth.size ≤ withBlocks.size :=
        foldl_append_base_size_le (fun blk => fieldMessage 3 (encodeSignedBlock blk)) withAuth raw.blocks.toList
      have h1 := block_bytes_size_le_encodeSignedBlock raw.authority
      have h2 := size_le_fieldMessage 2 (encodeSignedBlock raw.authority)
      have h3 : (fieldMessage 2 (encodeSignedBlock raw.authority)).size ≤ withAuth.size := by
        change _ ≤ (withRoot ++ fieldMessage 2 (encodeSignedBlock raw.authority)).size
        rw [ByteArray.size_append]; omega
      change raw.authority.block.size ≤ (encodeRawToken raw).size
      omega
  | succ k =>
      have hk : k < raw.blocks.size := by omega
      rw [blockAt_succ_of_lt raw hk]
      have hmem : raw.blocks[k] ∈ raw.blocks.toList := by simp
      have h1 := block_bytes_size_le_encodeSignedBlock raw.blocks[k]
      have h2 := size_le_fieldMessage 3 (encodeSignedBlock raw.blocks[k])
      have h3 := foldl_append_mem_size_le (fun b => fieldMessage 3 (encodeSignedBlock b))
        withAuth raw.blocks.toList hmem
      have h4 : (fieldMessage 3 (encodeSignedBlock raw.blocks[k])).size ≤ withBlocks.size := by
        omega
      omega

/-! ### 3. `BlocksValid`, `BuiltTokenValid`, and End-to-End Wire + Authorizer Completeness -/

/-- Inductive block-sequence invariant matching `parseSignedBlocksLoop` plus `validateBlockAst`. -/
def BlocksValid (i : Nat) : List SignedBlock → List Protobuf.Block → SymbolTable → SymbolTable → Prop
  | [], [], tokenSt, finalSt => tokenSt = finalSt
  | sb :: sbs, blk :: blks, tokenSt, finalSt =>
      let is3p := sb.externalSignature.isSome
      validateBlockVersion i is3p blk = .ok () ∧
      validateBlockAst i blk = .ok () ∧
      ∃ nextSt blockSt,
        tokenSt.forBlock is3p blk.symbols blk.publicKeys = .ok (nextSt, blockSt) ∧
        validateBlockSymbols blockSt blk = .ok () ∧
        BlocksValid (i + 1) sbs blks nextSt finalSt
  | _, _, _, _ => False

theorem BlocksValid.length_eq {i : Nat} {sbs : List SignedBlock} {blks : List Protobuf.Block}
    {st₀ st₁ : SymbolTable} (h : BlocksValid i sbs blks st₀ st₁) :
    blks.length = sbs.length := by
  induction sbs generalizing i blks st₀ with
  | nil =>
      cases blks with
      | nil => rfl
      | cons _ _ => exact False.elim h
  | cons sb sbs ih =>
      cases blks with
      | nil => exact False.elim h
      | cons blk blks =>
          obtain ⟨_, _, nextSt, _, _, _, hrest⟩ := h
          simp [ih hrest]

theorem BlocksValid.append {i : Nat} {sbs : List SignedBlock} {blks : List Protobuf.Block}
    {st₀ st₁ st₂ blockSt : SymbolTable} {sb : SignedBlock} {blk : Protobuf.Block}
    (h : BlocksValid i sbs blks st₀ st₁)
    (hv : validateBlockVersion (i + sbs.length) sb.externalSignature.isSome blk = .ok ())
    (hast : validateBlockAst (i + sbs.length) blk = .ok ())
    (hfb : st₁.forBlock sb.externalSignature.isSome blk.symbols blk.publicKeys = .ok (st₂, blockSt))
    (hvs : validateBlockSymbols blockSt blk = .ok ()) :
    BlocksValid i (sbs ++ [sb]) (blks ++ [blk]) st₀ st₂ := by
  induction sbs generalizing i blks st₀ with
  | nil =>
      cases blks with
      | nil =>
          simp only [BlocksValid] at h
          subst h
          exact ⟨by simpa using hv, by simpa using hast, st₂, blockSt, hfb, hvs, rfl⟩
      | cons _ _ => exact False.elim h
  | cons s ss ih =>
      cases blks with
      | nil => exact False.elim h
      | cons b bs =>
          obtain ⟨hv0, hast0, nextSt, bSt, hfb0, hvs0, hrest⟩ := h
          refine ⟨hv0, hast0, nextSt, bSt, hfb0, hvs0, ?_⟩
          have hv' : validateBlockVersion ((i + 1) + ss.length) sb.externalSignature.isSome blk = .ok () := by
            have : (i + 1) + ss.length = i + (s :: ss).length := by simp; omega
            rw [this]; exact hv
          have hast' : validateBlockAst ((i + 1) + ss.length) blk = .ok () := by
            have : (i + 1) + ss.length = i + (s :: ss).length := by simp; omega
            rw [this]; exact hast
          exact ih hrest hv' hast'

/-- Combined invariant for a well-formed, canonically encoded, cryptographically valid `Token`. -/
def BuiltTokenValid {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : Token) : Prop :=
  ChainValid S rootPk tok.raw true ∧
  tok.rootAlg = some rootPk.algorithm ∧
  (∀ i (hi : i < tok.blocks.size),
    (blockAt tok.raw i).block = encodeBlock (tok.blocks[i]'hi)) ∧
  BlocksValid 0 (tok.raw.authority :: tok.raw.blocks.toList) tok.blocks.toList
    SymbolTable.empty tok.symbols

theorem BuiltTokenValid.blocks_size {ι : Type} {spec : OracleSpec ι}
    {S : DeterministicSuite spec} {rootPk : PublicKey} {tok : Token}
    (h : BuiltTokenValid S rootPk tok) :
    tok.blocks.size = 1 + tok.raw.blocks.size := by
  have hlen := h.2.2.2.length_eq
  simp only [Array.length_toList, List.length_cons] at hlen
  omega

/-- Decoding limits satisfied by `tok` (depths + serialized size fitting `limits` and `UInt64`). -/
def TokenFitsLimits (tok : Token) (limits : DecodeLimits) : Prop :=
  3 ≤ limits.maxDepth ∧
  tok.toBytes.size ≤ limits.maxMessageSize ∧
  tok.toBytes.size < UInt64.size ∧
  ∀ i (hi : i < tok.blocks.size), BlockDepthFits limits.maxDepth (tok.blocks[i]'hi)

private theorem parseSignedBlocksLoop_of_blocksValid (limits : DecodeLimits) :
    ∀ (i : Nat) (sbs : List SignedBlock) (blks : List Protobuf.Block)
      (tokenSt finalSt : SymbolTable) (acc : Array Protobuf.Block),
      BlocksValid i sbs blks tokenSt finalSt →
      (∀ k (hk : k < blks.length) (hks : k < sbs.length),
        (sbs[k]'hks).block = encodeBlock (blks[k]'hk) ∧
        BlockDepthFits limits.maxDepth (blks[k]'hk) ∧
        (encodeBlock (blks[k]'hk)).size ≤ limits.maxMessageSize ∧
        (encodeBlock (blks[k]'hk)).size < UInt64.size) →
      parseSignedBlocksLoop limits i sbs tokenSt acc = .ok (finalSt, acc ++ blks.toArray)
  | _, [], [], _, finalSt, acc, hbv, _ => by
      simp only [BlocksValid] at hbv; subst hbv
      simp [parseSignedBlocksLoop, pure, Except.pure]
  | i, sb :: sbs, blk :: blks, tokenSt, finalSt, acc, hbv, hfit => by
      obtain ⟨hv, _, nextSt, blockSt, hfb, hvs, hrest⟩ := hbv
      obtain ⟨hbytes, hdepth, hsz, hu64⟩ := hfit 0 (by simp) (by simp)
      have hdec : decodeBlock sb.block limits = .ok blk := by
        rw [show sb.block = encodeBlock blk from hbytes]
        exact block_roundtrip blk limits ⟨hdepth, hu64⟩ hsz
      have hih := parseSignedBlocksLoop_of_blocksValid limits (i + 1) sbs blks nextSt finalSt
        (acc.push blk) hrest (fun k hk hks => hfit (k + 1) (by simpa using hk) (by simpa using hks))
      unfold parseSignedBlocksLoop
      simp only [hdec, hv, hfb, hvs, bind, Except.bind, pure, Except.pure]
      rw [hih]
      congr 1; congr 1
      exact Array.ext' (by simp)
  | _, [], _ :: _, _, _, _, hbv, _ => False.elim hbv
  | _, _ :: _, [], _, _, _, hbv, _ => False.elim hbv

private theorem addTokenBlocksLoop_of_blocksValid :
    ∀ (i : Nat) (sbs : List SignedBlock) (blks : List Protobuf.Block)
      (tokenSt finalSt dstSt : SymbolTable) (acc : Array LoadedBlock),
      BlocksValid i sbs blks tokenSt finalSt →
      ∃ dstSt' loaded,
        Authorizer.addTokenBlocksLoop i blks sbs tokenSt dstSt acc = .ok (dstSt', loaded) ∧
        loaded.size = acc.size + blks.length ∧
        SymbolTableExtendsFull dstSt dstSt'
  | _, [], [], _, _, dstSt, acc, _ =>
      ⟨dstSt, acc, by simp [Authorizer.addTokenBlocksLoop, pure, Except.pure], by simp,
        SymbolTableExtendsFull.refl _⟩
  | i, sb :: sbs, blk :: blks, tokenSt, finalSt, dstSt, acc, hbv => by
      obtain ⟨_, hast, nextSt, blockSt, hfb, hvs, hrest⟩ := hbv
      have his3p : (sb.externalSignature.map (·.publicKey)).isSome = sb.externalSignature.isSome := by
        cases sb.externalSignature <;> rfl
      obtain ⟨dst1, remapped, hstep, hext1⟩ := addTokenBlockStep_ok_of_valid i blk
        (sb.externalSignature.map (·.publicKey)) tokenSt nextSt blockSt dstSt
        (by simpa [his3p] using hfb) hvs hast
      obtain ⟨dst2, loaded, hloop, hsz, hext2⟩ :=
        addTokenBlocksLoop_of_blocksValid (i + 1) sbs blks nextSt finalSt dst1
          (acc.push remapped) hrest
      refine ⟨dst2, loaded, ?_, by simp only [Array.size_push, List.length_cons] at hsz ⊢; omega,
        hext1.trans hext2⟩
      unfold Authorizer.addTokenBlocksLoop
      simp only [hstep, bind, Except.bind]
      exact hloop
  | _, [], _ :: _, _, _, _, _, hbv => False.elim hbv
  | _, _ :: _, [], _, _, _, _, hbv => False.elim hbv

/-- Every `BuiltTokenValid` token within `limits` round-trips through `parseToken` exactly. -/
theorem builtTokenValid_parseToken {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : Token)
    (allowSealed : Bool := true) (limits : DecodeLimits := {})
    (hvalid : BuiltTokenValid S rootPk tok)
    (hfit : TokenFitsLimits tok limits)
    (hseal : allowSealed = true ∨ tok.isSealed = false) :
    Biscuit.parseToken S.toSignatureSuite rootPk tok.toBytes allowSealed limits = .ok tok := by
  obtain ⟨hchain, hrootAlg, henc, hbv⟩ := hvalid
  obtain ⟨hdep, hmsg, hu64, hblkDep⟩ := hfit
  have hraw : decodeRawToken tok.toBytes limits = .ok tok.raw :=
    rawToken_roundtrip tok.raw limits hdep (rawTokenFits64_of_size_lt tok.raw hu64) hmsg
  have hchain' : ChainValid S rootPk tok.raw allowSealed :=
    ⟨⟨hseal, hchain.1.2⟩, hchain.2.1, hchain.2.2.1, hchain.2.2.2⟩
  have hver : verifyChain S.toSignatureSuite rootPk tok.raw allowSealed = .ok () :=
    (verifyChain_ok_iff S rootPk tok.raw allowSealed).mpr hchain'
  have hsz_eq : tok.blocks.size = 1 + tok.raw.blocks.size := by
    have := hbv.length_eq; simp only [Array.length_toList, List.length_cons] at this; omega
  have hloop : parseSignedBlocksLoop limits 0 (tok.raw.authority :: tok.raw.blocks.toList)
      SymbolTable.empty (Array.mkEmpty (1 + tok.raw.blocks.size)) =
      .ok (tok.symbols, tok.blocks) := by
    have h := parseSignedBlocksLoop_of_blocksValid limits 0
      (tok.raw.authority :: tok.raw.blocks.toList) tok.blocks.toList
      SymbolTable.empty tok.symbols (Array.mkEmpty (1 + tok.raw.blocks.size)) hbv
      (fun k hk hks => by
        have hsbEq : (tok.raw.authority :: tok.raw.blocks.toList)[k]'hks = blockAt tok.raw k := by
          cases k with
          | zero => rfl
          | succ k' =>
              have hk' : k' < tok.raw.blocks.size := by simpa using hks
              simp [blockAt, Array.getElem?_eq_getElem hk']
        have hk' : k < tok.blocks.size := by simpa using hk
        have hblkEnc : (blockAt tok.raw k).block = encodeBlock (tok.blocks[k]'hk') := henc k hk'
        have hle_tok : (encodeBlock (tok.blocks[k]'hk')).size ≤ tok.toBytes.size := by
          rw [← hblkEnc]
          exact block_size_le_encodeRawToken tok.raw (by omega)
        refine ⟨by rw [hsbEq]; simpa [Array.getElem_toList] using hblkEnc,
          by simpa [Array.getElem_toList] using hblkDep k hk',
          by simpa [Array.getElem_toList] using Nat.le_trans hle_tok hmsg,
          by simpa [Array.getElem_toList] using Nat.lt_of_le_of_lt hle_tok hu64⟩)
    have hacc : Array.mkEmpty (1 + tok.raw.blocks.size) ++ tok.blocks.toList.toArray = tok.blocks :=
      Array.ext' (by simp [Array.mkEmpty])
    simpa [hacc] using h
  unfold Biscuit.parseToken
  simp only [hraw, hver, hloop, bind, Except.bind, pure, Except.pure]
  cases tok; simp_all

/-- Every `BuiltTokenValid` token loads cleanly into *every* `Authorizer`. -/
theorem builtTokenValid_addToken {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : Token)
    (hvalid : BuiltTokenValid S rootPk tok) (auth0 : Authorizer) :
    ∃ auth', auth0.addToken tok = .ok auth' ∧
      auth'.tokenBlocks.size = tok.blocks.size ∧
      SymbolTableExtendsFull auth0.symbols auth'.symbols := by
  obtain ⟨dstSt', loaded, hloop, hsz, hext⟩ :=
    addTokenBlocksLoop_of_blocksValid 0 (tok.raw.authority :: tok.raw.blocks.toList)
      tok.blocks.toList SymbolTable.empty tok.symbols auth0.symbols
      (Array.mkEmpty tok.blocks.size) hvalid.2.2.2
  refine ⟨{ auth0 with symbols := dstSt', tokenBlocks := loaded, world := {}, worldConverged := false },
    ?_, by simpa [Array.mkEmpty_eq] using hsz, hext⟩
  unfold Authorizer.addToken
  rw [show (Array.mkEmpty tok.blocks.size : Array LoadedBlock) = #[] from rfl] at hloop
  simp only [Array.mkEmpty_eq, hloop, bind, Except.bind, pure, Except.pure]

/-- End-to-end wire + authorizer completeness for any `BuiltTokenValid` token within `limits`. -/
theorem builtTokenValid_parseToken_and_addToken {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) (rootPk : PublicKey) (tok : Token)
    (allowSealed : Bool := true) (limits : DecodeLimits := {})
    (hvalid : BuiltTokenValid S rootPk tok)
    (hfit : TokenFitsLimits tok limits)
    (hseal : allowSealed = true ∨ tok.isSealed = false) :
    ∃ tok',
      Biscuit.parseToken S.toSignatureSuite rootPk tok.toBytes allowSealed limits = .ok tok' ∧
      tok' = tok ∧
      tok'.isSealed = tok.isSealed ∧
      ∀ auth0 : Authorizer, ∃ auth',
        auth0.addToken tok' = .ok auth' ∧
        auth'.tokenBlocks.size = tok.blocks.size ∧
        SymbolTableExtendsFull auth0.symbols auth'.symbols :=
  ⟨tok, builtTokenValid_parseToken S rootPk tok allowSealed limits hvalid hfit hseal,
    rfl, rfl, builtTokenValid_addToken S rootPk tok hvalid⟩

/-! ### 4. Preservation & Totality Across Every Token Builder API -/

-- Local tactic solely to unfold `private def Biscuit.liftCrypto` (from `Biscuit/Authorizer.lean`)
-- without modifying `Biscuit/Authorizer.lean`. Adds zero axioms; kernel checks every proof term.
local elab "unfold_liftCrypto" : tactic => do
  let n := Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum
    (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr .anonymous "_private") "Biscuit") "Authorizer") 0)
    "Biscuit") "liftCrypto"
  Lean.Elab.Tactic.liftMetaTactic fun g => do
    let r ← Lean.Meta.unfold (← g.getType) n
    return [← g.replaceTargetDefEq r.expr]

private theorem map_liftCrypto_run {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (act : m (Except CryptoError α)) (f : α → β) :
    (act >>= fun r =>
      match r with
      | .ok a => pure (Except.ok a)
      | .error e => pure (Except.error (AuthError.crypto e))) >>=
    (fun r =>
      match r with
      | .ok a => pure (Except.ok (f a))
      | .error e => pure (Except.error e)) =
    (act >>= fun r =>
      match r with
      | .ok a => pure (Except.ok (f a))
      | .error e => pure (Except.error (AuthError.crypto e))) := by
  simp only [bind_assoc]
  congr 1; funext r; cases r <;> simp

private theorem sealToken_unfold (S : DeterministicSuite unifSpec) (tok : Token) :
    Biscuit.sealToken S.toSignatureSuite tok =
      (Crypto.«seal» S.toSignatureSuite tok.raw >>= fun r =>
        match r with
        | .ok raw' => pure (Except.ok { tok with raw := raw' })
        | .error e => pure (Except.error (AuthError.crypto e))) := by
  simp only [Biscuit.sealToken, ExceptT.run_bind, ExceptT.run_pure]
  unfold_liftCrypto
  simp only [ExceptT.run, ExceptT.mk, bind_assoc]
  congr 1; funext r; cases r <;> simp

private theorem createToken_unfold (S : DeterministicSuite unifSpec) (rootSk : SecretKey)
    (authorityCode : String) (params : Params) (context : Option String)
    (version : Option UInt32) (nextAlg : Algorithm) (sigVersion : UInt32) (rootKeyId : Option UInt32) :
    Biscuit.createToken S.toSignatureSuite rootSk authorityCode params context
      version nextAlg sigVersion rootKeyId =
      match parseBlock authorityCode SymbolTable.empty params with
      | .error e => pure (.error (.parse e))
      | .ok parsed =>
          let blk0 : Protobuf.Block := {
            symbols := parsed.symbols.symbols, context, version := none,
            facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
            scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys
          }
          match finalizeBuiltBlock 0 false SymbolTable.empty blk0 version with
          | .error e => pure (.error e)
          | .ok (blk, nextTokenSt) =>
              createAuthority S.toSignatureSuite rootSk (encodeBlock blk) nextAlg sigVersion rootKeyId >>=
              fun r => match r with
                | .ok raw => pure (.ok ({ raw, rootAlg := some rootSk.algorithm, symbols := nextTokenSt, blocks := #[blk] } : Token))
                | .error e => pure (.error (.crypto e)) := by
  unfold Biscuit.createToken
  cases hp : parseBlock authorityCode SymbolTable.empty params with
  | error e =>
      simp only [ExceptT.run_bind, ExceptT.run_mk, throw, throwThe, MonadExceptOf.throw, pure_bind]
  | ok parsed =>
      simp only [ExceptT.run_bind, ExceptT.run_pure, pure_bind]
      set blk0 : Protobuf.Block := {
        symbols := parsed.symbols.symbols, context, version := none,
        facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
        scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys
      }
      cases hf : finalizeBuiltBlock 0 false SymbolTable.empty blk0 version with
      | error e =>
          simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.run_mk, pure_bind]
      | ok pair =>
          unfold_liftCrypto
          simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.run_mk, pure_bind, bind_assoc]
          congr 1; funext r; cases r <;> simp

private theorem attenuateToken_unfold (S : DeterministicSuite unifSpec) (tok : Token)
    (blockCode : String) (params : Params) (context : Option String)
    (version : Option UInt32) (nextAlg : Algorithm) (sigVersion : UInt32) :
    Biscuit.attenuateToken S.toSignatureSuite tok blockCode params context version nextAlg sigVersion =
      if tok.blocks.size + 1 ≥ UInt32.size then pure (.error (.decode .sizeLimitExceeded))
      else
        match parseBlock blockCode tok.symbols params with
        | .error e => pure (.error (.parse e))
        | .ok parsed =>
            let blk0 : Protobuf.Block := {
              symbols := parsed.symbols.splitSymbolsFrom tok.symbols.currentSymbolOffset,
              context, version := none, facts := parsed.facts, rules := parsed.rules,
              checks := parsed.checks, scope := parsed.scopes,
              publicKeys := parsed.symbols.splitPublicKeysFrom tok.symbols.currentPublicKeyOffset
            }
            match finalizeBuiltBlock tok.blocks.size false tok.symbols blk0 version with
            | .error e => pure (.error e)
            | .ok (blk, nextTokenSt) =>
                appendBlock S.toSignatureSuite tok.raw (encodeBlock blk) nextAlg sigVersion >>=
                fun r => match r with
                  | .ok raw' => pure (.ok ({ raw := raw', rootAlg := tok.rootAlg, symbols := nextTokenSt, blocks := tok.blocks.push blk } : Token))
                  | .error e => pure (.error (.crypto e)) := by
  unfold Biscuit.attenuateToken
  by_cases hlim : tok.blocks.size + 1 ≥ UInt32.size
  · simp only [hlim, ↓reduceIte, ExceptT.run_bind, ExceptT.run_mk,
      throw, throwThe, MonadExceptOf.throw, pure_bind]
  · simp only [hlim, ↓reduceIte]
    cases hp : parseBlock blockCode tok.symbols params with
    | error e =>
        simp only [ExceptT.run_bind, ExceptT.run_mk, throw, throwThe, MonadExceptOf.throw, pure_bind]
    | ok parsed =>
        simp only [ExceptT.run_bind, ExceptT.run_pure, pure_bind]
        set blk0 : Protobuf.Block := {
          symbols := parsed.symbols.splitSymbolsFrom tok.symbols.currentSymbolOffset,
          context, version := none, facts := parsed.facts, rules := parsed.rules,
          checks := parsed.checks, scope := parsed.scopes,
          publicKeys := parsed.symbols.splitPublicKeysFrom tok.symbols.currentPublicKeyOffset
        }
        cases hf : finalizeBuiltBlock tok.blocks.size false tok.symbols blk0 version with
        | error e =>
            simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.run_mk, pure_bind]
        | ok pair =>
            unfold_liftCrypto
            simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.run_mk, pure_bind, bind_assoc]
            congr 1; funext r; cases r <;> simp

private theorem createThirdPartyBlock_unfold (S : DeterministicSuite unifSpec)
    (req : Crypto.ThirdPartyBlockRequest) (externalSk : SecretKey)
    (blockCode : String) (params : Params) (context : Option String) (version : Option UInt32) :
    Biscuit.createThirdPartyBlock S.toSignatureSuite req externalSk blockCode params context version =
      match parseBlock blockCode SymbolTable.empty params with
      | .error e => pure (.error (.parse e))
      | .ok parsed =>
          let blk0 : Protobuf.Block := {
            symbols := parsed.symbols.symbols, context, version := none,
            facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
            scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys
          }
          match finalizeBuiltBlock 1 true SymbolTable.empty blk0 version with
          | .error e => pure (.error e)
          | .ok (blk, _) =>
              Crypto.createThirdPartyBlock S.toSignatureSuite req externalSk (encodeBlock blk) >>=
              fun r => match r with
                | .ok c => pure (.ok c)
                | .error e => pure (.error (.crypto e)) := by
  unfold Biscuit.createThirdPartyBlock
  cases hp : parseBlock blockCode SymbolTable.empty params with
  | error e =>
      simp only [ExceptT.run_bind, ExceptT.run_mk, throw, throwThe, MonadExceptOf.throw, pure_bind]
  | ok parsed =>
      simp only [ExceptT.run_bind, pure_bind]
      set blk0 : Protobuf.Block := {
        symbols := parsed.symbols.symbols, context, version := none,
        facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
        scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys
      }
      cases hf : finalizeBuiltBlock 1 true SymbolTable.empty blk0 version with
      | error e =>
          simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.run_mk, pure_bind]
      | ok pair =>
          unfold_liftCrypto
          simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.run_mk, pure_bind]
          congr 1; funext r; cases r <;> rfl

private theorem appendThirdPartyBlock_unfold (S : DeterministicSuite unifSpec)
    (tok : Token) (contents : ThirdPartyBlockContents)
    (expectedExternalPk : Option PublicKey) (nextAlg : Algorithm) (decodeLimits : DecodeLimits) :
    Biscuit.appendThirdPartyBlock S.toSignatureSuite tok contents
      expectedExternalPk nextAlg decodeLimits =
      if tok.blocks.size + 1 ≥ UInt32.size then pure (.error (.decode .sizeLimitExceeded))
      else
        match decodeBlock contents.payload decodeLimits with
        | .error e => pure (.error (.decode e))
        | .ok blk =>
            match validateBlockVersion tok.blocks.size true blk with
            | .error e => pure (.error e)
            | .ok () =>
                match SymbolTable.isolated blk.symbols blk.publicKeys with
                | .error e => pure (.error (.symbol e))
                | .ok localSt =>
                    match validateBlockSymbols localSt blk with
                    | .error e => pure (.error (.symbol e))
                    | .ok () =>
                        match validateBlockAst tok.blocks.size blk with
                        | .error e => pure (.error e)
                        | .ok () =>
                            Crypto.appendThirdPartyBlock S.toSignatureSuite tok.raw contents
                              expectedExternalPk nextAlg >>=
                            fun r => match r with
                              | .ok raw' => pure (.ok ({ raw := raw', rootAlg := tok.rootAlg, symbols := tok.symbols, blocks := tok.blocks.push blk } : Token))
                              | .error e => pure (.error (.crypto e)) := by
  unfold Biscuit.appendThirdPartyBlock
  by_cases hlim : tok.blocks.size + 1 ≥ UInt32.size
  · simp only [hlim, ↓reduceIte, ExceptT.run_bind, ExceptT.run_mk,
      throw, throwThe, MonadExceptOf.throw, pure_bind]
  · simp only [hlim, ↓reduceIte]
    cases hd : decodeBlock contents.payload decodeLimits with
    | error e =>
        simp only [ExceptT.run_bind, ExceptT.run_mk, throw, throwThe, MonadExceptOf.throw, pure_bind]
    | ok blk =>
        simp only [ExceptT.run_bind, pure_bind]
        cases hv : validateBlockVersion tok.blocks.size true blk with
        | error e =>
            simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.run_mk, pure_bind]
        | ok _ =>
            simp only [liftM, monadLift, MonadLift.monadLift]
            cases hi : SymbolTable.isolated blk.symbols blk.publicKeys with
            | error e =>
                simp only [ExceptT.run_bind, ExceptT.run_mk, throw, throwThe, MonadExceptOf.throw, pure_bind]
            | ok localSt =>
                simp only []
                cases hvs : validateBlockSymbols localSt blk with
                | error e =>
                    simp only [ExceptT.run_bind, ExceptT.run_mk, throw, throwThe, MonadExceptOf.throw, pure_bind]
                | ok _ =>
                    simp only [ExceptT.run_bind, ExceptT.run_pure]
                    cases ha : validateBlockAst tok.blocks.size blk with
                    | error e =>
                        simp only [ExceptT.run_mk, pure_bind]
                    | ok _ =>
                        unfold_liftCrypto
                        simp only [ExceptT.run_mk, pure_bind, bind_assoc]
                        congr 1; funext r; cases r <;> simp

/-- Unsealed honest token carrying a valid `ChainValid`, `BuiltTokenValid`, and live tail secret key. -/
def HonestUnsealedToken (S : DeterministicSuite unifSpec) (rootPk : PublicKey) (tok : Token) : Prop :=
  BuiltTokenValid S rootPk tok ∧
  tok.raw.lastBlock.signature.isEmpty = false ∧
  ∃ skLast, tok.raw.proof = .nextSecret skLast ∧
    (tok.raw.lastBlock.nextKey.bytes, skLast) ∈ support (S.algOf tok.raw.lastBlock.nextKey.algorithm).keygen

private lemma push_preserves_chainValid' {ι : Type} {spec : OracleSpec ι}
    (S : DeterministicSuite spec) {rootPk : PublicKey} {tok : RawToken}
    (hValid : ChainValid S rootPk tok true)
    (newBlk : SignedBlock) (nextSk : ByteArray)
    (hNewBlock : ∃ msg,
      Payload.blockPayload newBlk.version newBlk.block newBlk.nextKey
        (some tok.lastBlock.signature) (newBlk.externalSignature.map (·.signature)) = .ok msg ∧
      S.verifyFn tok.lastBlock.nextKey.algorithm tok.lastBlock.nextKey.bytes msg newBlk.signature = true)
    (hNewExt : ∀ ext, newBlk.externalSignature = some ext →
      S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
        (Payload.externalPayloadV1 newBlk.block tok.lastBlock.signature) ext.signature = true)
    (hNewSk : S.publicOfSk newBlk.nextKey.algorithm nextSk = some newBlk.nextKey.bytes) :
    ChainValid S rootPk { tok with blocks := tok.blocks.push newBlk, proof := .nextSecret nextSk } true := by
  obtain ⟨⟨_, hAuthExt⟩, hB, hE, _⟩ := hValid
  let tok' : RawToken := { tok with blocks := tok.blocks.push newBlk, proof := .nextSecret nextSk }
  have hblk_old : ∀ i ≤ tok.blocks.size, blockAt tok' i = blockAt tok i := by
    intro i hi; cases i with
    | zero => rfl
    | succ k =>
        have hk : k < tok.blocks.size := by omega
        simp only [tok', blockAt]
        rw [Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
  have hkey_old : ∀ i ≤ tok.blocks.size, blockKey rootPk tok' i = blockKey rootPk tok i := by
    intro i hi; cases i with
    | zero => rfl
    | succ k => rw [blockKey_succ, blockKey_succ, hblk_old k (Nat.le_of_succ_le hi)]
  have hprev_old : ∀ i ≤ tok.blocks.size, prevSigAt tok' i = prevSigAt tok i := by
    intro i hi; cases i with
    | zero => rfl
    | succ k => rw [prevSigAt_succ, prevSigAt_succ, hblk_old k (Nat.le_of_succ_le hi)]
  have hpay_old : ∀ i ≤ tok.blocks.size, blockPayloadAt tok' i = blockPayloadAt tok i := by
    intro i hi; simp [blockPayloadAt, hblk_old i hi, hprev_old i hi]
  have hblk_new : blockAt tok' (tok.blocks.size + 1) = newBlk := by simp [tok', blockAt]
  have hlast_new : tok'.lastBlock = newBlk := by rw [lastBlock_eq_blockAt]; simp [tok', hblk_new]
  refine ⟨⟨Or.inl rfl, hAuthExt⟩, fun i hi => ?_, fun i hi1 hi2 ext hext => ?_, ?_⟩
  · simp only [Array.size_push] at hi
    by_cases hlt : i ≤ tok.blocks.size
    · rw [hpay_old i hlt, hkey_old i hlt, hblk_old i hlt]; exact hB i hlt
    · have heq : i = tok.blocks.size + 1 := by omega
      subst heq
      obtain ⟨msg, hmsg, hv⟩ := hNewBlock
      have hprev_new : prevSigAt tok' (tok.blocks.size + 1) = some tok.lastBlock.signature := by
        rw [prevSigAt_succ, hblk_old _ (Nat.le_refl _), ← lastBlock_eq_blockAt]
      rw [blockKey_succ, hblk_old _ (Nat.le_refl _), ← lastBlock_eq_blockAt, hblk_new]
      exact ⟨msg, by dsimp only [blockPayloadAt]; rw [hblk_new, hprev_new]; exact hmsg, hv⟩
  · simp only [Array.size_push] at hi2
    by_cases hlt : i ≤ tok.blocks.size
    · rw [hblk_old i hlt] at hext ⊢; rw [hprev_old i hlt]; exact hE i hi1 hlt ext hext
    · have heq : i = tok.blocks.size + 1 := by omega
      subst heq; rw [hblk_new] at hext ⊢
      refine ⟨tok.lastBlock.signature, ?_, hNewExt ext hext⟩
      rw [prevSigAt_succ, hblk_old _ (Nat.le_refl _), ← lastBlock_eq_blockAt]
  · change S.publicOfSk tok'.lastBlock.nextKey.algorithm nextSk = some tok'.lastBlock.nextKey.bytes
    rw [hlast_new]; exact hNewSk

private theorem finalizeBuiltBlock_ok_spec {blockIdx : Nat} {is3p : Bool}
    {tokenSt nextTokenSt : SymbolTable} {blk0 blk : Protobuf.Block} {version : Option UInt32}
    (h : finalizeBuiltBlock blockIdx is3p tokenSt blk0 version = .ok (blk, nextTokenSt)) :
    validateBlockVersion blockIdx is3p blk = .ok () ∧
    validateBlockAst blockIdx blk = .ok () ∧
    ∃ blockSt,
      tokenSt.forBlock is3p blk.symbols blk.publicKeys = .ok (nextTokenSt, blockSt) ∧
      validateBlockSymbols blockSt blk = .ok () := by
  unfold finalizeBuiltBlock at h
  dsimp only at h
  set effBlk := { blk0 with version := some (version.getD (minVersionForBlock is3p blk0)) }
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hv : validateBlockVersion blockIdx is3p effBlk with
  | error _ => rw [hv] at h; cases h
  | ok _ =>
      rw [hv] at h; dsimp only at h
      cases hast : validateBlockAst blockIdx effBlk with
      | error _ => rw [hast] at h; cases h
      | ok _ =>
          rw [hast] at h; dsimp only at h
          cases hfb : tokenSt.forBlock is3p effBlk.symbols effBlk.publicKeys with
          | error _ => rw [hfb] at h; cases h
          | ok pair =>
              rw [hfb] at h; dsimp only at h
              cases hvs : validateBlockSymbols pair.2 effBlk with
              | error _ => rw [hvs] at h; cases h
              | ok _ =>
                  rw [hvs] at h; dsimp only at h
                  have heq := Except.ok.inj h
                  cases Prod.mk.inj heq with
                  | intro hb hs =>
                      subst hb; subst hs
                      exact ⟨hv, hast, pair.2, hfb, hvs⟩

private theorem createAuthority_support_spec
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authData : ByteArray) (nextAlg : Algorithm) (sigVersion : UInt32) (rootKeyId : Option UInt32)
    {res : Except CryptoError RawToken}
    (hres : res ∈ support (createAuthority S.toSignatureSuite ⟨rootAlg, rootSkBytes⟩
      authData nextAlg sigVersion rootKeyId)) :
    (∀ raw, res = .ok raw →
      raw.authority.block = authData ∧
      raw.authority.externalSignature = none ∧
      raw.blocks = #[] ∧
      ChainValid S ⟨rootAlg, rootPkBytes⟩ raw true ∧
      raw.lastBlock.signature.isEmpty = false ∧
      ∃ skLast, raw.proof = .nextSecret skLast ∧
        (raw.lastBlock.nextKey.bytes, skLast) ∈ support (S.algOf raw.lastBlock.nextKey.algorithm).keygen) ∧
    ((sigVersion = 0 ∨ sigVersion = 1) → ∃ raw, res = .ok raw) := by
  unfold createAuthority at hres
  simp only [DeterministicSuite.toSignatureSuite, S.keygen_pk rootAlg _ hroot,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, bind_assoc, pure_bind] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨⟨nextPk, nextSk⟩, hnext, hres⟩ := hres
  cases hpay : Payload.blockPayload sigVersion authData ⟨nextAlg, nextPk⟩ none none with
  | error e =>
      simp only [hpay, support_pure, Set.mem_singleton_iff] at hres
      subst hres
      refine ⟨fun _ h => (by cases h), fun hv => ?_⟩
      rcases hv with rfl | rfl <;> simp [Payload.blockPayload] at hpay
  | ok msg =>
      simp only [hpay] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨sig, hsig, hres⟩ := hres
      simp only [support_pure, Set.mem_singleton_iff] at hres
      subst hres
      have hv := verifyFn_eq_true_of_perfectlyComplete S rootAlg (hComp rootAlg) hroot msg hsig
      refine ⟨fun raw hr => ?_, fun _ => ⟨_, rfl⟩⟩
      cases hr
      refine ⟨rfl, rfl, rfl, ?_, hNonEmpty _ _ _ _ _ hsig, nextSk, rfl, hnext⟩
      refine ⟨⟨Or.inl rfl, rfl⟩, fun i hi => ?_,
        fun i hi1 hi2 => by simp at hi2; omega,
        by simp [RawToken.lastBlock, S.keygen_pk nextAlg _ hnext]⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0; exact ⟨msg, hpay, hv⟩

private theorem appendSignedBlock_support_spec
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {raw : RawToken}
    (hchain : ChainValid S rootPk raw true)
    {skLast : ByteArray} (hproof : raw.proof = .nextSecret skLast)
    (hkpLast : (raw.lastBlock.nextKey.bytes, skLast) ∈ support (S.algOf raw.lastBlock.nextKey.algorithm).keygen)
    (blockData : ByteArray) (extSig : Option ExternalSignature) (nextAlg : Algorithm) (sigVer : UInt32)
    (hExt : ∀ ext, extSig = some ext →
      S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
        (Payload.externalPayloadV1 blockData raw.lastBlock.signature) ext.signature = true)
    {res : Except CryptoError RawToken}
    (hres : res ∈ support (appendSignedBlock S.toSignatureSuite raw blockData extSig nextAlg sigVer)) :
    (∀ raw', res = .ok raw' →
      ∃ newSb,
        raw' = { raw with blocks := raw.blocks.push newSb, proof := raw'.proof } ∧
        newSb.block = blockData ∧
        newSb.externalSignature = extSig ∧
        ChainValid S rootPk raw' true ∧
        raw'.lastBlock.signature.isEmpty = false ∧
        ∃ sk', raw'.proof = .nextSecret sk' ∧
          (raw'.lastBlock.nextKey.bytes, sk') ∈ support (S.algOf raw'.lastBlock.nextKey.algorithm).keygen) ∧
    (((extSig = none ∧ (sigVer = 0 ∨ sigVer = 1)) ∨ sigVer = 1) → ∃ raw', res = .ok raw') := by
  unfold appendSignedBlock at hres
  simp only [hproof, DeterministicSuite.toSignatureSuite,
    S.keygen_pk raw.lastBlock.nextKey.algorithm _ hkpLast,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, bind_assoc, pure_bind] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨⟨nextPk, nextSk⟩, hnext, hres⟩ := hres
  cases hpay : Payload.blockPayload sigVer blockData ⟨nextAlg, nextPk⟩
      (some raw.lastBlock.signature) (extSig.map (·.signature)) with
  | error e =>
      simp only [hpay, support_pure, Set.mem_singleton_iff] at hres
      subst hres
      refine ⟨fun _ h => (by cases h), fun hv => ?_⟩
      rcases hv with ⟨rfl, rfl | rfl⟩ | rfl <;> simp [Payload.blockPayload] at hpay
  | ok msg =>
      simp only [hpay] at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨sig, hsig, hres⟩ := hres
      simp only [support_pure, Set.mem_singleton_iff] at hres
      subst hres
      have hv := verifyFn_eq_true_of_perfectlyComplete S raw.lastBlock.nextKey.algorithm
        (hComp raw.lastBlock.nextKey.algorithm) hkpLast msg hsig
      let newSb : SignedBlock := {
        block := blockData, nextKey := ⟨nextAlg, nextPk⟩, signature := sig,
        externalSignature := extSig, version := sigVer
      }
      have hlast' : ({ raw with blocks := raw.blocks.push newSb, proof := .nextSecret nextSk } : RawToken).lastBlock = newSb := by
        rw [lastBlock_eq_blockAt]; simp [blockAt]
      refine ⟨fun raw' hr => ?_, fun _ => ⟨_, rfl⟩⟩
      cases hr
      exact ⟨newSb, rfl, rfl, rfl,
        push_preserves_chainValid' S hchain newSb nextSk ⟨msg, hpay, hv⟩ hExt
          (by simp [newSb, S.keygen_pk nextAlg _ hnext]),
        by simpa [hlast', newSb] using hNonEmpty _ _ _ _ _ hsig,
        nextSk, rfl, by simpa [hlast', newSb] using hnext⟩

private theorem createToken_support_spec
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authorityCode : String) (params : Params) (context : Option String)
    (version : Option UInt32) (nextAlg : Algorithm) (sigVersion : UInt32) (rootKeyId : Option UInt32)
    {res : Except AuthError Token}
    (hres : res ∈ support (Biscuit.createToken S.toSignatureSuite ⟨rootAlg, rootSkBytes⟩
      authorityCode params context version nextAlg sigVersion rootKeyId)) :
    (∀ tok, res = .ok tok → HonestUnsealedToken S ⟨rootAlg, rootPkBytes⟩ tok) ∧
    (∀ parsed blk nextSt,
      parseBlock authorityCode SymbolTable.empty params = .ok parsed →
      finalizeBuiltBlock 0 false SymbolTable.empty
        { symbols := parsed.symbols.symbols, context, version := none,
          facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
          scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys } version = .ok (blk, nextSt) →
      (sigVersion = 0 ∨ sigVersion = 1) →
      ∃ tok, res = .ok tok ∧ HonestUnsealedToken S ⟨rootAlg, rootPkBytes⟩ tok) := by
  rw [createToken_unfold] at hres
  cases hp : parseBlock authorityCode SymbolTable.empty params with
  | error e =>
      simp only [hp, support_pure, Set.mem_singleton_iff] at hres
      exact ⟨fun _ h => (by rw [hres] at h; cases h),
        fun _ _ _ hp' => (by cases hp')⟩
  | ok parsed =>
      simp only [hp] at hres
      set blk0 : Protobuf.Block := {
        symbols := parsed.symbols.symbols, context, version := none,
        facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
        scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys
      }
      cases hf : finalizeBuiltBlock 0 false SymbolTable.empty blk0 version with
      | error e =>
          simp only [hf, support_pure, Set.mem_singleton_iff] at hres
          exact ⟨fun _ h => (by rw [hres] at h; cases h),
            fun _ _ _ hp' hf' => (by cases hp'; rw [hf] at hf'; cases hf')⟩
      | ok pair =>
          simp only [hf] at hres
          rw [mem_support_bind_iff] at hres
          obtain ⟨rc, hrc, hres⟩ := hres
          have hspec := createAuthority_support_spec S hComp hNonEmpty hroot
            (encodeBlock pair.1) nextAlg sigVersion rootKeyId hrc
          have hfin := finalizeBuiltBlock_ok_spec hf
          have hmk : ∀ raw, rc = .ok raw →
              HonestUnsealedToken S ⟨rootAlg, rootPkBytes⟩
                { raw, rootAlg := some rootAlg, symbols := pair.2, blocks := #[pair.1] } := by
            intro raw hr
            obtain ⟨hauthData, hauthExt, hblksEmpty, hchain, hne, skLast, hproof, hkp⟩ := hspec.1 raw hr
            refine ⟨⟨hchain, rfl, ?_, ?_⟩, hne, skLast, hproof, hkp⟩
            · intro i hi
              have hi0 : i = 0 := by simp at hi; exact hi
              subst hi0; simpa [blockAt] using hauthData
            · simp only [hblksEmpty, Array.toList_empty]
              obtain ⟨hv, hast, bSt, hfb, hvs⟩ := hfin
              exact ⟨by simpa [hauthExt] using hv, hast, pair.2, bSt,
                by simpa [hauthExt] using hfb, hvs, rfl⟩
          cases rc with
          | error e =>
              simp only [support_pure, Set.mem_singleton_iff] at hres
              refine ⟨fun _ h => (by rw [hres] at h; cases h), fun _ _ _ _ _ hv => ?_⟩
              obtain ⟨raw, hr⟩ := hspec.2 hv; cases hr
          | ok raw =>
              simp only [support_pure, Set.mem_singleton_iff] at hres
              exact ⟨fun tok ht => (by rw [hres] at ht; cases ht; exact hmk raw rfl),
                fun _ _ _ _ _ _ => ⟨_, hres, hmk raw rfl⟩⟩

/-- **Builder Preservation (`createToken`)**: any token returned by `createToken` satisfies
    `HonestUnsealedToken` (and therefore `BuiltTokenValid` and `ChainValid`). -/
theorem createToken_builtTokenValid
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authorityCode : String) (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none) (nextAlg : Algorithm := rootAlg)
    (sigVersion : UInt32 := 1) (rootKeyId : Option UInt32 := none)
    {tok : Token}
    (htok : .ok tok ∈ support (Biscuit.createToken S.toSignatureSuite ⟨rootAlg, rootSkBytes⟩
      authorityCode params context version nextAlg sigVersion rootKeyId)) :
    HonestUnsealedToken S ⟨rootAlg, rootPkBytes⟩ tok :=
  (createToken_support_spec S hComp hNonEmpty hroot authorityCode params context
    version nextAlg sigVersion rootKeyId htok).1 tok rfl

/-- **Totality (`createToken`)**: whenever parsing, block finalization, and `sigVersion` succeed,
    every outcome in the support of `createToken` is `.ok tok` satisfying `HonestUnsealedToken`. -/
theorem createToken_always_ok
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authorityCode : String) (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none) (nextAlg : Algorithm := rootAlg)
    (sigVersion : UInt32 := 1) (rootKeyId : Option UInt32 := none)
    {parsed : ParsedBlock} {blk : Protobuf.Block} {nextSt : SymbolTable}
    (hparse : parseBlock authorityCode SymbolTable.empty params = .ok parsed)
    (hfin : finalizeBuiltBlock 0 false SymbolTable.empty
      { symbols := parsed.symbols.symbols, context, version := none,
        facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
        scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys } version = .ok (blk, nextSt))
    (hsigVer : sigVersion = 0 ∨ sigVersion = 1)
    {res : Except AuthError Token}
    (hres : res ∈ support (Biscuit.createToken S.toSignatureSuite ⟨rootAlg, rootSkBytes⟩
      authorityCode params context version nextAlg sigVersion rootKeyId)) :
    ∃ tok, res = .ok tok ∧ HonestUnsealedToken S ⟨rootAlg, rootPkBytes⟩ tok :=
  (createToken_support_spec S hComp hNonEmpty hroot authorityCode params context
    version nextAlg sigVersion rootKeyId hres).2 parsed blk nextSt hparse hfin hsigVer

/-- **End-to-End Completeness (`createToken → toBytes → parseToken → addToken`)**. -/
theorem createToken_end_to_end_complete
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authorityCode : String) (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none) (nextAlg : Algorithm := rootAlg)
    (sigVersion : UInt32 := 1) (rootKeyId : Option UInt32 := none)
    (allowSealed : Bool := true) (limits : DecodeLimits := {})
    {tok : Token}
    (htok : .ok tok ∈ support (Biscuit.createToken S.toSignatureSuite ⟨rootAlg, rootSkBytes⟩
      authorityCode params context version nextAlg sigVersion rootKeyId))
    (hfit : TokenFitsLimits tok limits)
    (hseal : allowSealed = true ∨ tok.isSealed = false) :
    Biscuit.parseToken S.toSignatureSuite ⟨rootAlg, rootPkBytes⟩ tok.toBytes allowSealed limits = .ok tok ∧
    ∀ auth0 : Authorizer, ∃ auth',
      auth0.addToken tok = .ok auth' ∧
      auth'.tokenBlocks.size = tok.blocks.size ∧
      SymbolTableExtendsFull auth0.symbols auth'.symbols := by
  have hvalid := (createToken_builtTokenValid S hComp hNonEmpty hroot authorityCode params context
    version nextAlg sigVersion rootKeyId htok).1
  exact ⟨builtTokenValid_parseToken S ⟨rootAlg, rootPkBytes⟩ tok allowSealed limits hvalid hfit hseal,
    builtTokenValid_addToken S ⟨rootAlg, rootPkBytes⟩ tok hvalid⟩

private theorem attenuateToken_support_spec
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok : Token} (htok : HonestUnsealedToken S rootPk tok)
    (blockCode : String) (params : Params) (context : Option String)
    (version : Option UInt32) (nextAlg : Algorithm) (sigVersion : UInt32)
    {res : Except AuthError Token}
    (hres : res ∈ support (Biscuit.attenuateToken S.toSignatureSuite tok
      blockCode params context version nextAlg sigVersion)) :
    (∀ tok', res = .ok tok' → HonestUnsealedToken S rootPk tok') ∧
    (∀ parsed blk nextSt,
      tok.blocks.size + 1 < UInt32.size →
      parseBlock blockCode tok.symbols params = .ok parsed →
      finalizeBuiltBlock tok.blocks.size false tok.symbols
        { symbols := parsed.symbols.splitSymbolsFrom tok.symbols.currentSymbolOffset,
          context, version := none, facts := parsed.facts, rules := parsed.rules,
          checks := parsed.checks, scope := parsed.scopes,
          publicKeys := parsed.symbols.splitPublicKeysFrom tok.symbols.currentPublicKeyOffset }
        version = .ok (blk, nextSt) →
      (sigVersion = 0 ∨ sigVersion = 1) →
      ∃ tok', res = .ok tok' ∧ HonestUnsealedToken S rootPk tok') := by
  obtain ⟨⟨hchain, hrootAlg, henc, hbv⟩, _, skLast, hproof, hkpLast⟩ := htok
  have hsz_eq : tok.blocks.size = 1 + tok.raw.blocks.size := by
    have := hbv.length_eq; simp only [Array.length_toList, List.length_cons] at this; omega
  rw [attenuateToken_unfold] at hres
  by_cases hlim : tok.blocks.size + 1 ≥ UInt32.size
  · simp only [hlim, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hres
    exact ⟨fun _ h => (by rw [hres] at h; cases h), fun _ _ _ hlt => (by omega)⟩
  · simp only [hlim, ↓reduceIte] at hres
    cases hp : parseBlock blockCode tok.symbols params with
    | error e =>
        simp only [hp, support_pure, Set.mem_singleton_iff] at hres
        exact ⟨fun _ h => (by rw [hres] at h; cases h),
          fun _ _ _ _ hp' => (by cases hp')⟩
    | ok parsed =>
        simp only [hp] at hres
        set blk0 : Protobuf.Block := {
          symbols := parsed.symbols.splitSymbolsFrom tok.symbols.currentSymbolOffset,
          context, version := none, facts := parsed.facts, rules := parsed.rules,
          checks := parsed.checks, scope := parsed.scopes,
          publicKeys := parsed.symbols.splitPublicKeysFrom tok.symbols.currentPublicKeyOffset
        }
        cases hf : finalizeBuiltBlock tok.blocks.size false tok.symbols blk0 version with
        | error e =>
            simp only [hf, support_pure, Set.mem_singleton_iff] at hres
            exact ⟨fun _ h => (by rw [hres] at h; cases h),
              fun _ _ _ _ hp' hf' => (by cases hp'; rw [hf] at hf'; cases hf')⟩
        | ok pair =>
            simp only [hf] at hres
            rw [mem_support_bind_iff] at hres
            obtain ⟨rc, hrc, hres⟩ := hres
            have hspec := appendSignedBlock_support_spec S hComp hNonEmpty hchain hproof hkpLast
              (encodeBlock pair.1) none nextAlg sigVersion (fun _ hc => by cases hc) hrc
            have hfin := finalizeBuiltBlock_ok_spec hf
            have hmk : ∀ raw', rc = .ok raw' →
                HonestUnsealedToken S rootPk
                  { raw := raw', rootAlg := tok.rootAlg, symbols := pair.2, blocks := tok.blocks.push pair.1 } := by
              intro raw' hr
              obtain ⟨newSb, hrawEq, hsbData, hsbExt, hchain', hne', sk', hproof', hkp'⟩ := hspec.1 raw' hr
              refine ⟨⟨hchain', hrootAlg, ?_, ?_⟩, hne', sk', hproof', hkp'⟩
              · intro i hi
                rw [hrawEq]
                simp only [Array.size_push] at hi
                by_cases hlt : i < tok.blocks.size
                · have hblk_old : blockAt { tok.raw with blocks := tok.raw.blocks.push newSb, proof := raw'.proof } i =
                      blockAt tok.raw i := by
                    cases i with
                    | zero => rfl
                    | succ k =>
                        have hk : k < tok.raw.blocks.size := by omega
                        simp [blockAt, Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
                  rw [hblk_old, Array.getElem_push_lt hlt]
                  exact henc i hlt
                · have heq : i = tok.blocks.size := by omega
                  simp only [heq, Array.getElem_push_eq]
                  rw [hsz_eq, Nat.add_comm 1 tok.raw.blocks.size, blockAt_succ_of_lt _ (by simp),
                    Array.getElem_push_eq, hsbData]
              · rw [hrawEq]
                obtain ⟨hv, hast, bSt, hfb, hvs⟩ := hfin
                have hlen_sbs : (tok.raw.authority :: tok.raw.blocks.toList).length = tok.blocks.size := by
                  simp [hsz_eq]; omega
                simpa [Array.toList_push, List.cons_append] using
                  hbv.append (sb := newSb) (blk := pair.1)
                    (by rw [Nat.zero_add, hlen_sbs, hsbExt]; exact hv)
                    (by rw [Nat.zero_add, hlen_sbs]; exact hast)
                    (by rw [hsbExt]; exact hfb) hvs
            cases rc with
            | error e =>
                simp only [support_pure, Set.mem_singleton_iff] at hres
                refine ⟨fun _ h => (by rw [hres] at h; cases h), fun _ _ _ _ _ _ hv => ?_⟩
                obtain ⟨raw', hr⟩ := hspec.2 (Or.inl ⟨rfl, hv⟩); cases hr
            | ok raw' =>
                simp only [support_pure, Set.mem_singleton_iff] at hres
                exact ⟨fun tok' ht => (by rw [hres] at ht; cases ht; exact hmk raw' rfl),
                  fun _ _ _ _ _ _ _ => ⟨_, hres, hmk raw' rfl⟩⟩

/-- **Builder Preservation (`attenuateToken`)**. -/
theorem attenuateToken_builtTokenValid
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok tok' : Token} (htok : HonestUnsealedToken S rootPk tok)
    (blockCode : String) (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none)
    (nextAlg : Algorithm := tok.raw.lastBlock.nextKey.algorithm) (sigVersion : UInt32 := 1)
    (htok' : .ok tok' ∈ support (Biscuit.attenuateToken S.toSignatureSuite tok
      blockCode params context version nextAlg sigVersion)) :
    HonestUnsealedToken S rootPk tok' :=
  (attenuateToken_support_spec S hComp hNonEmpty htok blockCode params context
    version nextAlg sigVersion htok').1 tok' rfl

/-- **Totality (`attenuateToken`)**. -/
theorem attenuateToken_always_ok
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok : Token} (htok : HonestUnsealedToken S rootPk tok)
    (blockCode : String) (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none)
    (nextAlg : Algorithm := tok.raw.lastBlock.nextKey.algorithm) (sigVersion : UInt32 := 1)
    {parsed : ParsedBlock} {blk : Protobuf.Block} {nextSt : SymbolTable}
    (hcount : tok.blocks.size + 1 < UInt32.size)
    (hparse : parseBlock blockCode tok.symbols params = .ok parsed)
    (hfin : finalizeBuiltBlock tok.blocks.size false tok.symbols
      { symbols := parsed.symbols.splitSymbolsFrom tok.symbols.currentSymbolOffset,
        context, version := none, facts := parsed.facts, rules := parsed.rules,
        checks := parsed.checks, scope := parsed.scopes,
        publicKeys := parsed.symbols.splitPublicKeysFrom tok.symbols.currentPublicKeyOffset }
      version = .ok (blk, nextSt))
    (hsigVer : sigVersion = 0 ∨ sigVersion = 1)
    {res : Except AuthError Token}
    (hres : res ∈ support (Biscuit.attenuateToken S.toSignatureSuite tok
      blockCode params context version nextAlg sigVersion)) :
    ∃ tok', res = .ok tok' ∧ HonestUnsealedToken S rootPk tok' :=
  (attenuateToken_support_spec S hComp hNonEmpty htok blockCode params context
    version nextAlg sigVersion hres).2 parsed blk nextSt hcount hparse hfin hsigVer

/-- **End-to-End Completeness (`attenuateToken → toBytes → parseToken → addToken`)**. -/
theorem attenuateToken_end_to_end_complete
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok tok' : Token} (htok : HonestUnsealedToken S rootPk tok)
    (blockCode : String) (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none)
    (nextAlg : Algorithm := tok.raw.lastBlock.nextKey.algorithm) (sigVersion : UInt32 := 1)
    (allowSealed : Bool := true) (limits : DecodeLimits := {})
    (htok' : .ok tok' ∈ support (Biscuit.attenuateToken S.toSignatureSuite tok
      blockCode params context version nextAlg sigVersion))
    (hfit : TokenFitsLimits tok' limits)
    (hseal : allowSealed = true ∨ tok'.isSealed = false) :
    Biscuit.parseToken S.toSignatureSuite rootPk tok'.toBytes allowSealed limits = .ok tok' ∧
    ∀ auth0 : Authorizer, ∃ auth',
      auth0.addToken tok' = .ok auth' ∧
      auth'.tokenBlocks.size = tok'.blocks.size ∧
      SymbolTableExtendsFull auth0.symbols auth'.symbols := by
  have hvalid := (attenuateToken_builtTokenValid S hComp hNonEmpty htok blockCode params context
    version nextAlg sigVersion htok').1
  exact ⟨builtTokenValid_parseToken S rootPk tok' allowSealed limits hvalid hfit hseal,
    builtTokenValid_addToken S rootPk tok' hvalid⟩

private theorem createThirdPartyBlock_support_spec
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (req : Crypto.ThirdPartyBlockRequest)
    {extAlg : Algorithm} {extPkBytes extSkBytes : ByteArray}
    (hext : (extPkBytes, extSkBytes) ∈ support (S.algOf extAlg).keygen)
    (blockCode : String) (params : Params) (context : Option String) (version : Option UInt32)
    {res : Except AuthError ThirdPartyBlockContents}
    (hres : res ∈ support (Biscuit.createThirdPartyBlock S.toSignatureSuite req
      ⟨extAlg, extSkBytes⟩ blockCode params context version)) :
    (∀ contents, res = .ok contents →
      ∃ blk localSt,
        contents.payload = encodeBlock blk ∧
        contents.externalSignature.publicKey = ⟨extAlg, extPkBytes⟩ ∧
        validateBlockVersion 1 true blk = .ok () ∧
        validateBlockAst 1 blk = .ok () ∧
        SymbolTable.isolated blk.symbols blk.publicKeys = .ok localSt ∧
        validateBlockSymbols localSt blk = .ok () ∧
        S.verifyFn extAlg extPkBytes
          (Payload.externalPayloadV1 contents.payload req.previousSignature)
          contents.externalSignature.signature = true) ∧
    (∀ parsed blk nextSt,
      req.previousSignature.isEmpty = false →
      parseBlock blockCode SymbolTable.empty params = .ok parsed →
      finalizeBuiltBlock 1 true SymbolTable.empty
        { symbols := parsed.symbols.symbols, context, version := none,
          facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
          scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys } version = .ok (blk, nextSt) →
      ∃ contents, res = .ok contents ∧ contents.payload = encodeBlock blk ∧
        contents.externalSignature.publicKey = ⟨extAlg, extPkBytes⟩) := by
  rw [createThirdPartyBlock_unfold] at hres
  cases hp : parseBlock blockCode SymbolTable.empty params with
  | error _ =>
      simp only [hp, support_pure, Set.mem_singleton_iff] at hres
      exact ⟨fun _ h => (by rw [hres] at h; cases h),
        fun _ _ _ _ hp' => (by cases hp')⟩
  | ok parsed =>
      simp only [hp] at hres
      set blk0 : Protobuf.Block := {
        symbols := parsed.symbols.symbols, context, version := none,
        facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
        scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys
      }
      cases hf : finalizeBuiltBlock 1 true SymbolTable.empty blk0 version with
      | error _ =>
          simp only [hf, support_pure, Set.mem_singleton_iff] at hres
          exact ⟨fun _ h => (by rw [hres] at h; cases h),
            fun _ _ _ _ hp' hf' => (by cases hp'; rw [hf] at hf'; cases hf')⟩
      | ok pair =>
          simp only [hf] at hres
          rw [mem_support_bind_iff] at hres
          obtain ⟨rc, hrc, hres⟩ := hres
          unfold Crypto.createThirdPartyBlock at hrc
          simp only [DeterministicSuite.toSignatureSuite, S.keygen_pk extAlg _ hext] at hrc
          by_cases hemp : req.previousSignature.isEmpty = true
          · simp only [hemp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
              ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, pure_bind,
              support_pure, Set.mem_singleton_iff] at hrc
            rw [hrc] at hres
            simp only [support_pure, Set.mem_singleton_iff] at hres
            exact ⟨fun _ h => (by rw [hres] at h; cases h),
              fun _ _ _ hne => (by simp [hemp] at hne)⟩
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte, ExceptT.run_bind, ExceptT.run_pure,
              ExceptT.run_mk, bind_assoc, pure_bind] at hrc
            rw [mem_support_bind_iff] at hrc
            obtain ⟨sig, hsig, hrc⟩ := hrc
            simp only [support_pure, Set.mem_singleton_iff] at hrc
            rw [hrc] at hres
            simp only [support_pure, Set.mem_singleton_iff] at hres
            obtain ⟨hv, hast, localSt, hfb, hvs⟩ := finalizeBuiltBlock_ok_spec hf
            have hiso : SymbolTable.isolated pair.1.symbols pair.1.publicKeys = .ok localSt := by
              unfold SymbolTable.forBlock at hfb
              simp only [↓reduceIte, bind, Except.bind, pure, Except.pure] at hfb
              cases hi : SymbolTable.isolated pair.1.symbols pair.1.publicKeys with
              | error _ => rw [hi] at hfb; cases hfb
              | ok st =>
                  rw [hi] at hfb; simp only [Except.ok.injEq, Prod.mk.injEq] at hfb
                  rw [← hfb.2]
            have hextVer := verifyFn_eq_true_of_perfectlyComplete S extAlg (hComp extAlg) hext
              (Payload.externalPayloadV1 (encodeBlock pair.1) req.previousSignature) hsig
            refine ⟨fun contents hc => ?_, fun _ blk' nextSt' _ hp' hf' => ?_⟩
            · rw [hres] at hc; cases hc
              exact ⟨pair.1, localSt, rfl, rfl, hv, hast, hiso, hvs, hextVer⟩
            · cases hp'
              have hpair : pair = (blk', nextSt') := Except.ok.inj (hf.symm.trans hf')
              have h1 : pair.1 = blk' := congrArg Prod.fst hpair
              exact ⟨_, hres, by simp [h1], rfl⟩

/-- **Builder Preservation (`createThirdPartyRequest → createThirdPartyBlock → appendThirdPartyBlock`)**:
    when the third-party block payload fits `decodeLimits` (so `decodeBlock` recovers the exact
    `Protobuf.Block` produced by `createThirdPartyBlock` via `block_roundtrip`), appending it
    preserves `HonestUnsealedToken` (and leaves `tok.symbols` untouched). -/
theorem createThirdPartyRequest_createThirdPartyBlock_appendThirdPartyBlock_builtTokenValid
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok tok' : Token} (htok : HonestUnsealedToken S rootPk tok)
    {req : Crypto.ThirdPartyBlockRequest} (hreq : Biscuit.createThirdPartyRequest tok = .ok req)
    {extAlg : Algorithm} {extPkBytes extSkBytes : ByteArray}
    (hext : (extPkBytes, extSkBytes) ∈ support (S.algOf extAlg).keygen)
    (tpCode : String) (tpParams : Params := {}) (tpContext : Option String := none)
    (tpVersion : Option UInt32 := none)
    {contents : ThirdPartyBlockContents}
    (hcontents : .ok contents ∈ support (Biscuit.createThirdPartyBlock S.toSignatureSuite req
      ⟨extAlg, extSkBytes⟩ tpCode tpParams tpContext tpVersion))
    (expectedExternalPk : Option PublicKey := none)
    (nextAlg : Algorithm := tok.raw.lastBlock.nextKey.algorithm)
    (decodeLimits : DecodeLimits := {})
    (hfitTp : ∀ blk, contents.payload = encodeBlock blk →
      BlockFits decodeLimits.maxDepth blk ∧ contents.payload.size ≤ decodeLimits.maxMessageSize)
    (htok' : .ok tok' ∈ support (Biscuit.appendThirdPartyBlock S.toSignatureSuite tok contents
      expectedExternalPk nextAlg decodeLimits)) :
    HonestUnsealedToken S rootPk tok' ∧ tok'.symbols = tok.symbols := by
  obtain ⟨⟨hchain, hrootAlg, henc, hbv⟩, _, skLast, hproof, hkpLast⟩ := htok
  have hsz_eq : tok.blocks.size = 1 + tok.raw.blocks.size := by
    have := hbv.length_eq; simp only [Array.length_toList, List.length_cons] at this; omega
  have hnotSealed : tok.raw.isSealed = false := by simp [RawToken.isSealed, hproof]
  have hreqEq : req = { previousSignature := tok.raw.lastBlock.signature } := by
    unfold Biscuit.createThirdPartyRequest Crypto.createThirdPartyRequest at hreq
    simp [hnotSealed] at hreq; exact hreq.symm
  obtain ⟨blk, localSt, hpayEq, hpkEq, hv1, hast1, hiso, hvs, hextVer⟩ :=
    (createThirdPartyBlock_support_spec S hComp req hext tpCode tpParams tpContext tpVersion hcontents).1
      contents rfl
  obtain ⟨hblkFit, hblkLim⟩ := hfitTp blk hpayEq
  have hdec : decodeBlock contents.payload decodeLimits = .ok blk := by
    rw [hpayEq]
    exact block_roundtrip blk decodeLimits hblkFit (by simpa [hpayEq] using hblkLim)
  rw [appendThirdPartyBlock_unfold] at htok'
  by_cases hlim : tok.blocks.size + 1 ≥ UInt32.size
  · simp [hlim] at htok'
  · simp only [hlim, ↓reduceIte, hdec] at htok'
    have hvj : validateBlockVersion tok.blocks.size true blk = .ok () :=
      validateBlockVersion_ok_indep_idx hv1
    have hastj : validateBlockAst tok.blocks.size blk = .ok () :=
      validateBlockAst_ok_indep_idx hast1
    simp only [hvj, hiso, hvs, hastj] at htok'
    rw [mem_support_bind_iff] at htok'
    obtain ⟨rc, hrc, htok'⟩ := htok'
    cases rc with
    | error _ => simp at htok'
    | ok raw' =>
        simp only [support_pure, Set.mem_singleton_iff, Except.ok.injEq] at htok'
        cases htok'
        unfold Crypto.appendThirdPartyBlock at hrc
        simp only [hnotSealed, Bool.false_eq_true, ↓reduceIte,
          DeterministicSuite.toSignatureSuite] at hrc
        have hve : S.verifyFn contents.externalSignature.publicKey.algorithm
            contents.externalSignature.publicKey.bytes
            (Payload.externalPayloadV1 contents.payload tok.raw.lastBlock.signature)
            contents.externalSignature.signature = true := by
          rw [hpkEq]; simpa [hreqEq] using hextVer
        have hrc' : .ok raw' ∈ support (appendSignedBlock S.toSignatureSuite tok.raw
            contents.payload (some contents.externalSignature) nextAlg 1) := by
          cases expectedExternalPk with
          | none =>
              simp only [hve, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                ExceptT.run_bind, ExceptT.run_mk, pure_bind] at hrc
              simpa [DeterministicSuite.toSignatureSuite] using hrc
          | some ep =>
              by_cases hne : (contents.externalSignature.publicKey != ep) = true
              · simp [hne, throw, throwThe, MonadExceptOf.throw,
                  ExceptT.run_bind, ExceptT.run_mk, pure_bind] at hrc
              · simp only [hne, Bool.false_eq_true, ↓reduceIte, hve, Bool.not_true,
                  ExceptT.run_bind, ExceptT.run_mk, pure_bind] at hrc
                simpa [DeterministicSuite.toSignatureSuite] using hrc
        have hve' : ∀ ext, some contents.externalSignature = some ext →
            S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
              (Payload.externalPayloadV1 contents.payload tok.raw.lastBlock.signature)
              ext.signature = true := by
          intro ext heq; cases heq; exact hve
        obtain ⟨newSb, hrawEq, hsbData, hsbExt, hchain', hne', sk', hproof', hkp'⟩ :=
          (appendSignedBlock_support_spec S hComp hNonEmpty hchain hproof hkpLast
            contents.payload (some contents.externalSignature) nextAlg 1 hve' hrc').1 raw' rfl
        refine ⟨⟨⟨hchain', hrootAlg, ?_, ?_⟩, hne', sk', hproof', hkp'⟩, rfl⟩
        · intro i hi
          rw [hrawEq]
          simp only [Array.size_push] at hi
          by_cases hlt : i < tok.blocks.size
          · have hblk_old : blockAt { tok.raw with blocks := tok.raw.blocks.push newSb, proof := raw'.proof } i =
                blockAt tok.raw i := by
              cases i with
              | zero => rfl
              | succ k =>
                  have hk : k < tok.raw.blocks.size := by omega
                  simp [blockAt, Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
            rw [hblk_old, Array.getElem_push_lt hlt]
            exact henc i hlt
          · have heq : i = tok.blocks.size := by omega
            simp only [heq, Array.getElem_push_eq]
            rw [hsz_eq, Nat.add_comm 1 tok.raw.blocks.size, blockAt_succ_of_lt _ (by simp),
              Array.getElem_push_eq, hsbData, hpayEq]
        · rw [hrawEq]
          have hlen_sbs : (tok.raw.authority :: tok.raw.blocks.toList).length = tok.blocks.size := by
            simp [hsz_eq]; omega
          have hfb : tok.symbols.forBlock true blk.symbols blk.publicKeys = .ok (tok.symbols, localSt) := by
            simp [SymbolTable.forBlock, hiso, bind, Except.bind, pure, Except.pure]
          simpa [Array.toList_push, List.cons_append] using
            hbv.append (sb := newSb) (blk := blk)
              (by rw [Nat.zero_add, hlen_sbs, hsbExt]; exact hvj)
              (by rw [Nat.zero_add, hlen_sbs]; exact hastj)
              (by rw [hsbExt]; exact hfb) hvs

/-- **Totality (`createThirdPartyRequest → createThirdPartyBlock → appendThirdPartyBlock`)**:
    when `tok.blocks.size + 1 < UInt32.size`, `contents` came from `createThirdPartyBlock` on `req`,
    its payload fits `decodeLimits`, and `expectedExternalPk` matches (or is `none`),
    every outcome in the support of `appendThirdPartyBlock` is `.ok tok'`. -/
theorem createThirdPartyRequest_createThirdPartyBlock_appendThirdPartyBlock_always_ok
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok : Token} (htok : HonestUnsealedToken S rootPk tok)
    {req : Crypto.ThirdPartyBlockRequest} (hreq : Biscuit.createThirdPartyRequest tok = .ok req)
    {extAlg : Algorithm} {extPkBytes extSkBytes : ByteArray}
    (hext : (extPkBytes, extSkBytes) ∈ support (S.algOf extAlg).keygen)
    (tpCode : String) (tpParams : Params := {}) (tpContext : Option String := none)
    (tpVersion : Option UInt32 := none)
    {contents : ThirdPartyBlockContents}
    (hcontents : .ok contents ∈ support (Biscuit.createThirdPartyBlock S.toSignatureSuite req
      ⟨extAlg, extSkBytes⟩ tpCode tpParams tpContext tpVersion))
    (expectedExternalPk : Option PublicKey := none)
    (hexpPk : expectedExternalPk = none ∨ expectedExternalPk = some ⟨extAlg, extPkBytes⟩)
    (nextAlg : Algorithm := tok.raw.lastBlock.nextKey.algorithm)
    (decodeLimits : DecodeLimits := {})
    (hcount : tok.blocks.size + 1 < UInt32.size)
    (hfitTp : ∀ blk, contents.payload = encodeBlock blk →
      BlockFits decodeLimits.maxDepth blk ∧ contents.payload.size ≤ decodeLimits.maxMessageSize)
    {res : Except AuthError Token}
    (hres : res ∈ support (Biscuit.appendThirdPartyBlock S.toSignatureSuite tok contents
      expectedExternalPk nextAlg decodeLimits)) :
    ∃ tok', res = .ok tok' ∧ HonestUnsealedToken S rootPk tok' ∧ tok'.symbols = tok.symbols := by
  have hnotSealed : tok.raw.isSealed = false := by
    obtain ⟨skLast, hproof, _⟩ := htok.2.2; simp [RawToken.isSealed, hproof]
  have hreqEq : req = { previousSignature := tok.raw.lastBlock.signature } := by
    unfold Biscuit.createThirdPartyRequest Crypto.createThirdPartyRequest at hreq
    simp [hnotSealed] at hreq; exact hreq.symm
  obtain ⟨blk, localSt, hpayEq, hpkEq, hv1, hast1, hiso, hvs, hextVer⟩ :=
    (createThirdPartyBlock_support_spec S hComp req hext tpCode tpParams tpContext tpVersion hcontents).1
      contents rfl
  obtain ⟨hblkFit, hblkLim⟩ := hfitTp blk hpayEq
  have hdec : decodeBlock contents.payload decodeLimits = .ok blk := by
    rw [hpayEq]
    exact block_roundtrip blk decodeLimits hblkFit (by simpa [hpayEq] using hblkLim)
  have hres_copy := hres
  rw [appendThirdPartyBlock_unfold] at hres
  have hnotLim : ¬ (tok.blocks.size + 1 ≥ UInt32.size) := by omega
  simp only [hnotLim, ↓reduceIte, hdec,
    validateBlockVersion_ok_indep_idx hv1, hiso, hvs, validateBlockAst_ok_indep_idx hast1] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨rc, hrc, hres⟩ := hres
  unfold Crypto.appendThirdPartyBlock at hrc
  simp only [hnotSealed, Bool.false_eq_true, ↓reduceIte,
    DeterministicSuite.toSignatureSuite] at hrc
  have hve : S.verifyFn contents.externalSignature.publicKey.algorithm
      contents.externalSignature.publicKey.bytes
      (Payload.externalPayloadV1 contents.payload tok.raw.lastBlock.signature)
      contents.externalSignature.signature = true := by
    rw [hpkEq]; simpa [hreqEq] using hextVer
  have hveRaw : S.verifyFn extAlg extPkBytes
      (Payload.externalPayloadV1 contents.payload tok.raw.lastBlock.signature)
      contents.externalSignature.signature = true := by
    simpa [hreqEq] using hextVer
  have hrc' : rc ∈ support (appendSignedBlock S.toSignatureSuite tok.raw
      contents.payload (some contents.externalSignature) nextAlg 1) := by
    rcases hexpPk with rfl | rfl
    · simp only [hve, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ExceptT.run_bind, ExceptT.run_mk, pure_bind] at hrc
      simpa [DeterministicSuite.toSignatureSuite] using hrc
    · simp only [hpkEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hveRaw, Bool.not_true,
        ExceptT.run_bind, ExceptT.run_mk, pure_bind] at hrc
      simpa [DeterministicSuite.toSignatureSuite] using hrc
  obtain ⟨skLast, hproof, hkpLast⟩ := htok.2.2
  have hve' : ∀ ext, some contents.externalSignature = some ext →
      S.verifyFn ext.publicKey.algorithm ext.publicKey.bytes
        (Payload.externalPayloadV1 contents.payload tok.raw.lastBlock.signature)
        ext.signature = true := by
    intro ext heq; cases heq; exact hve
  obtain ⟨raw', hrcEq⟩ := (appendSignedBlock_support_spec S hComp hNonEmpty htok.1.1 hproof hkpLast
    contents.payload (some contents.externalSignature) nextAlg 1 hve' hrc').2 (Or.inr rfl)
  rw [hrcEq] at hres
  simp only [support_pure, Set.mem_singleton_iff] at hres
  subst hres
  obtain ⟨hv, hsym⟩ := createThirdPartyRequest_createThirdPartyBlock_appendThirdPartyBlock_builtTokenValid
    S hComp hNonEmpty htok hreq hext tpCode tpParams tpContext tpVersion hcontents
    expectedExternalPk nextAlg decodeLimits hfitTp hres_copy
  exact ⟨_, rfl, hv, hsym⟩

/-- **End-to-End Completeness (`appendThirdPartyBlock → toBytes → parseToken → addToken`)**. -/
theorem appendThirdPartyBlock_end_to_end_complete
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok tok' : Token} (htok : HonestUnsealedToken S rootPk tok)
    {req : Crypto.ThirdPartyBlockRequest} (hreq : Biscuit.createThirdPartyRequest tok = .ok req)
    {extAlg : Algorithm} {extPkBytes extSkBytes : ByteArray}
    (hext : (extPkBytes, extSkBytes) ∈ support (S.algOf extAlg).keygen)
    (tpCode : String) (tpParams : Params := {}) (tpContext : Option String := none)
    (tpVersion : Option UInt32 := none)
    {contents : ThirdPartyBlockContents}
    (hcontents : .ok contents ∈ support (Biscuit.createThirdPartyBlock S.toSignatureSuite req
      ⟨extAlg, extSkBytes⟩ tpCode tpParams tpContext tpVersion))
    (expectedExternalPk : Option PublicKey := none)
    (nextAlg : Algorithm := tok.raw.lastBlock.nextKey.algorithm)
    (decodeLimits parseLimits : DecodeLimits := {})
    (allowSealed : Bool := true)
    (hfitTp : ∀ blk, contents.payload = encodeBlock blk →
      BlockFits decodeLimits.maxDepth blk ∧ contents.payload.size ≤ decodeLimits.maxMessageSize)
    (htok' : .ok tok' ∈ support (Biscuit.appendThirdPartyBlock S.toSignatureSuite tok contents
      expectedExternalPk nextAlg decodeLimits))
    (hfit : TokenFitsLimits tok' parseLimits)
    (hseal : allowSealed = true ∨ tok'.isSealed = false) :
    Biscuit.parseToken S.toSignatureSuite rootPk tok'.toBytes allowSealed parseLimits = .ok tok' ∧
    ∀ auth0 : Authorizer, ∃ auth',
      auth0.addToken tok' = .ok auth' ∧
      auth'.tokenBlocks.size = tok'.blocks.size ∧
      SymbolTableExtendsFull auth0.symbols auth'.symbols := by
  have hvalid := (createThirdPartyRequest_createThirdPartyBlock_appendThirdPartyBlock_builtTokenValid
    S hComp hNonEmpty htok hreq hext tpCode tpParams tpContext tpVersion hcontents
    expectedExternalPk nextAlg decodeLimits hfitTp htok').1.1
  exact ⟨builtTokenValid_parseToken S rootPk tok' allowSealed parseLimits hvalid hfit hseal,
    builtTokenValid_addToken S rootPk tok' hvalid⟩

/-- **Totality (`sealToken`)**: sealing any `HonestUnsealedToken` always succeeds, preserves
    `BuiltTokenValid`, and sets `isSealed = true`. -/
theorem sealToken_always_ok
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    {rootPk : PublicKey} {tok : Token} (htok : HonestUnsealedToken S rootPk tok)
    {res : Except AuthError Token}
    (hres : res ∈ support (Biscuit.sealToken S.toSignatureSuite tok)) :
    ∃ tok', res = .ok tok' ∧ BuiltTokenValid S rootPk tok' ∧ tok'.isSealed = true := by
  obtain ⟨⟨⟨⟨_, hAuthExt⟩, hB, hE, _⟩, hrootAlg, henc, hbv⟩, _, skLast, hproof, hkpLast⟩ := htok
  rw [sealToken_unfold] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨rc, hrc, hres⟩ := hres
  unfold Crypto.«seal» at hrc
  simp only [hproof, DeterministicSuite.toSignatureSuite,
    S.keygen_pk tok.raw.lastBlock.nextKey.algorithm _ hkpLast,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, bind_assoc, pure_bind] at hrc
  rw [mem_support_bind_iff] at hrc
  obtain ⟨finalSig, hsig, hrc⟩ := hrc
  simp only [support_pure, Set.mem_singleton_iff] at hrc
  rw [hrc] at hres
  simp only [support_pure, Set.mem_singleton_iff] at hres
  have hv := verifyFn_eq_true_of_perfectlyComplete S tok.raw.lastBlock.nextKey.algorithm
    (hComp tok.raw.lastBlock.nextKey.algorithm) hkpLast _ hsig
  exact ⟨_, hres, ⟨⟨⟨Or.inl rfl, hAuthExt⟩, hB, hE, hv⟩, hrootAlg, henc, hbv⟩, rfl⟩

/-- **Builder Preservation (`sealToken`)**. -/
theorem sealToken_builtTokenValid
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    {rootPk : PublicKey} {tok tok' : Token} (htok : HonestUnsealedToken S rootPk tok)
    (htok' : .ok tok' ∈ support (Biscuit.sealToken S.toSignatureSuite tok)) :
    BuiltTokenValid S rootPk tok' ∧ tok'.isSealed = true := by
  obtain ⟨t, heq, hv, hs⟩ := sealToken_always_ok S hComp htok htok'
  cases heq; exact ⟨hv, hs⟩

/-- **End-to-End Completeness (`sealToken → toBytes → parseToken → addToken`)**. -/
theorem sealToken_end_to_end_complete
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    {rootPk : PublicKey} {tok tok' : Token} (htok : HonestUnsealedToken S rootPk tok)
    (htok' : .ok tok' ∈ support (Biscuit.sealToken S.toSignatureSuite tok))
    (limits : DecodeLimits := {})
    (hfit : TokenFitsLimits tok' limits) :
    tok'.isSealed = true ∧
    Biscuit.parseToken S.toSignatureSuite rootPk tok'.toBytes true limits = .ok tok' ∧
    ∀ auth0 : Authorizer, ∃ auth',
      auth0.addToken tok' = .ok auth' ∧
      auth'.tokenBlocks.size = tok'.blocks.size ∧
      SymbolTableExtendsFull auth0.symbols auth'.symbols := by
  obtain ⟨hvalid, hsealed⟩ := sealToken_builtTokenValid S hComp htok htok'
  exact ⟨hsealed,
    builtTokenValid_parseToken S rootPk tok' true limits hvalid hfit (Or.inl rfl),
    builtTokenValid_addToken S rootPk tok' hvalid⟩

/-! ### 5. Multi-Step Token Lifecycle Completeness -/

/-- A high-level token-builder operation (first-party attenuation or third-party block append). -/
inductive TokenOp where
  | attenuate (blockCode : String) (params : Params := {}) (context : Option String := none)
      (version : Option UInt32 := none) (nextAlg : Algorithm) (sigVersion : UInt32 := 1)
  | thirdParty (blockCode : String) (params : Params := {}) (context : Option String := none)
      (version : Option UInt32 := none) (extAlg : Algorithm) (nextAlg : Algorithm)
      (decodeLimits : DecodeLimits := {})

/-- Per-operation decoding-fit side condition for third-party round-trips. -/
def TokenOp.fitsLimits : TokenOp → Prop
  | .attenuate .. => True
  | .thirdParty code params ctx ver _ _ lims =>
      ∀ parsed blk nextSt,
        parseBlock code SymbolTable.empty params = .ok parsed →
        finalizeBuiltBlock 1 true SymbolTable.empty
          { symbols := parsed.symbols.symbols, context := ctx, version := none,
            facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
            scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys }
          ver = .ok (blk, nextSt) →
        BlockFits lims.maxDepth blk ∧ (encodeBlock blk).size ≤ lims.maxMessageSize

def applyTokenOp (S : DeterministicSuite unifSpec) (tok : Token) :
    TokenOp → ProbComp (Except AuthError Token)
  | .attenuate code params ctx ver nextAlg sigVer =>
      Biscuit.attenuateToken S.toSignatureSuite tok code params ctx ver nextAlg sigVer
  | .thirdParty code params ctx ver extAlg nextAlg lims => do
      let (extPk, extSk) ← (S.algOf extAlg).keygen
      ExceptT.run do
        let req ← ExceptT.mk (pure (Biscuit.createThirdPartyRequest tok))
        let contents ← ExceptT.mk (Biscuit.createThirdPartyBlock S.toSignatureSuite req
          ⟨extAlg, extSk⟩ code params ctx ver)
        ExceptT.mk (Biscuit.appendThirdPartyBlock S.toSignatureSuite tok contents
          (some ⟨extAlg, extPk⟩) nextAlg lims)

def applyTokenOps (S : DeterministicSuite unifSpec) (tok : Token) :
    List TokenOp → ProbComp (Except AuthError Token)
  | [] => pure (.ok tok)
  | op :: ops => do
      match ← applyTokenOp S tok op with
      | .ok tok' => applyTokenOps S tok' ops
      | .error e => pure (.error e)

/-- Run the complete high-level lifecycle:
    `createToken → (attenuateToken | thirdParty)* → sealToken?`. -/
def buildFullToken (S : DeterministicSuite unifSpec) (rootSk : SecretKey)
    (authCode : String) (authParams : Params := {}) (authContext : Option String := none)
    (authVersion : Option UInt32 := none) (authNextAlg : Algorithm := rootSk.algorithm)
    (authSigVersion : UInt32 := 1) (rootKeyId : Option UInt32 := none)
    (ops : List TokenOp) (doSeal : Bool) : ProbComp (Except AuthError Token) := do
  match ← Biscuit.createToken S.toSignatureSuite rootSk authCode authParams authContext
      authVersion authNextAlg authSigVersion rootKeyId with
  | .error e => pure (.error e)
  | .ok tok0 =>
      match ← applyTokenOps S tok0 ops with
      | .error e => pure (.error e)
      | .ok tok1 =>
          if doSeal then Biscuit.sealToken S.toSignatureSuite tok1 else pure (.ok tok1)

private theorem applyTokenOp_builtTokenValid
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {tok tok' : Token} (htok : HonestUnsealedToken S rootPk tok)
    {op : TokenOp} (hfitOp : op.fitsLimits)
    (htok' : .ok tok' ∈ support (applyTokenOp S tok op)) :
    HonestUnsealedToken S rootPk tok' := by
  cases op with
  | attenuate code params ctx ver nextAlg sigVer =>
      exact attenuateToken_builtTokenValid S hComp hNonEmpty htok code params ctx ver nextAlg sigVer htok'
  | thirdParty code params ctx ver extAlg nextAlg lims =>
      simp only [applyTokenOp] at htok'
      rw [mem_support_bind_iff] at htok'
      obtain ⟨⟨extPk, extSk⟩, hext, htok'⟩ := htok'
      simp only [ExceptT.run_bind, ExceptT.run_mk, pure_bind] at htok'
      cases hreq : Biscuit.createThirdPartyRequest tok with
      | error _ => simp [hreq] at htok'
      | ok req =>
          simp only [hreq] at htok'
          rw [mem_support_bind_iff] at htok'
          obtain ⟨rc, hrc, htok'⟩ := htok'
          cases rc with
          | error _ => simp at htok'
          | ok contents =>
              simp only [] at htok'
              have hfitTp : ∀ blk, contents.payload = encodeBlock blk →
                  BlockFits lims.maxDepth blk ∧ contents.payload.size ≤ lims.maxMessageSize := by
                intro blk hpay
                have hrc' := hrc
                rw [createThirdPartyBlock_unfold] at hrc'
                cases hp : parseBlock code SymbolTable.empty params with
                | error _ => simp [hp] at hrc'
                | ok parsed =>
                    simp only [hp] at hrc'
                    cases hf : finalizeBuiltBlock 1 true SymbolTable.empty
                        { symbols := parsed.symbols.symbols, context := ctx, version := none,
                          facts := parsed.facts, rules := parsed.rules, checks := parsed.checks,
                          scope := parsed.scopes, publicKeys := parsed.symbols.publicKeys }
                        ver with
                    | error _ => simp [hf] at hrc'
                    | ok pair =>
                        simp only [hf] at hrc'
                        rw [mem_support_bind_iff] at hrc'
                        obtain ⟨rc', hrc', hrc''⟩ := hrc'
                        cases rc' with
                        | error _ => simp at hrc''
                        | ok c' =>
                            simp only [support_pure, Set.mem_singleton_iff, Except.ok.injEq] at hrc''
                            subst hrc''
                            unfold Crypto.createThirdPartyBlock at hrc'
                            simp only [DeterministicSuite.toSignatureSuite, S.keygen_pk extAlg _ hext] at hrc'
                            by_cases hemp : req.previousSignature.isEmpty = true
                            · simp only [hemp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                                ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_mk, pure_bind,
                                support_pure, Set.mem_singleton_iff] at hrc'
                              cases hrc'
                            · simp only [hemp, Bool.false_eq_true, ↓reduceIte, ExceptT.run_bind,
                                ExceptT.run_pure, ExceptT.run_mk, bind_assoc, pure_bind] at hrc'
                              rw [mem_support_bind_iff] at hrc'
                              obtain ⟨sig, _, hrc'⟩ := hrc'
                              simp only [support_pure, Set.mem_singleton_iff] at hrc'
                              cases hrc'
                              obtain ⟨hbf, hbsz⟩ := hfitOp parsed pair.1 pair.2 hp hf
                              have heq : encodeBlock blk = encodeBlock pair.1 := hpay.symm
                              have hblkEq : blk = pair.1 :=
                                encodeBlock_injective blk pair.1 (by rw [heq]; exact hbf.2) hbf.2 heq
                              subst hblkEq
                              exact ⟨hbf, hbsz⟩
              exact (createThirdPartyRequest_createThirdPartyBlock_appendThirdPartyBlock_builtTokenValid
                S hComp hNonEmpty htok hreq hext code params ctx ver hrc
                (some ⟨extAlg, extPk⟩) nextAlg lims hfitTp htok').1

private theorem applyTokenOps_builtTokenValid
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootPk : PublicKey} {ops : List TokenOp} (hfitOps : ∀ op ∈ ops, op.fitsLimits) :
    ∀ {tok tok' : Token}, HonestUnsealedToken S rootPk tok →
      .ok tok' ∈ support (applyTokenOps S tok ops) →
      HonestUnsealedToken S rootPk tok' := by
  induction ops with
  | nil =>
      intro tok tok' htok hres
      simp only [applyTokenOps, support_pure, Set.mem_singleton_iff, Except.ok.injEq] at hres
      subst hres; exact htok
  | cons op ops ih =>
      intro tok tok' htok hres
      simp only [applyTokenOps, mem_support_bind_iff] at hres
      obtain ⟨r₁, hr₁, hr₂⟩ := hres
      cases r₁ with
      | error _ => simp at hr₂
      | ok tok₁ =>
          have htok₁ := applyTokenOp_builtTokenValid S hComp hNonEmpty htok
            (hfitOps op (List.mem_cons_self ..)) hr₁
          exact ih (fun o ho => hfitOps o (List.mem_cons_of_mem op ho)) htok₁ hr₂

private theorem buildFullToken_support_spec
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authCode : String) (authParams : Params) (authContext : Option String)
    (authVersion : Option UInt32) (authNextAlg : Algorithm)
    (authSigVersion : UInt32) (rootKeyId : Option UInt32)
    (ops : List TokenOp) (hfitOps : ∀ op ∈ ops, op.fitsLimits) (doSeal : Bool)
    {tok : Token}
    (htok : .ok tok ∈ support (buildFullToken S ⟨rootAlg, rootSkBytes⟩
      authCode authParams authContext authVersion authNextAlg authSigVersion rootKeyId ops doSeal)) :
    BuiltTokenValid S ⟨rootAlg, rootPkBytes⟩ tok ∧
    (doSeal = true → tok.isSealed = true) ∧
    (doSeal = false → tok.isSealed = false) := by
  unfold buildFullToken at htok
  rw [mem_support_bind_iff] at htok
  obtain ⟨r0, hr0, htok⟩ := htok
  cases r0 with
  | error _ => simp at htok
  | ok tok0 =>
      have htok0 := createToken_builtTokenValid S hComp hNonEmpty hroot
        authCode authParams authContext authVersion authNextAlg authSigVersion rootKeyId hr0
      rw [mem_support_bind_iff] at htok
      obtain ⟨r1, hr1, htok⟩ := htok
      cases r1 with
      | error _ => simp at htok
      | ok tok1 =>
          have htok1 := applyTokenOps_builtTokenValid S hComp hNonEmpty hfitOps htok0 hr1
          cases doSeal with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
                Except.ok.injEq] at htok
              subst htok
              obtain ⟨skLast, hproof, _⟩ := htok1.2.2
              exact ⟨htok1.1, fun h => (by cases h),
                fun _ => by simp [Token.isSealed, RawToken.isSealed, hproof]⟩
          | true =>
              simp only [↓reduceIte] at htok
              obtain ⟨hv, hs⟩ := sealToken_builtTokenValid S hComp htok1 htok
              exact ⟨hv, fun _ => hs, fun h => (by cases h)⟩

/-- **Multi-Step Lifecycle Invariant Preservation**:
    any token produced by `createToken → attenuateToken* / thirdParty* → sealToken?`
    satisfies `BuiltTokenValid` (and `isSealed = true` when `doSeal = true`). -/
theorem buildFullToken_builtTokenValid
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authCode : String) (authParams : Params := {}) (authContext : Option String := none)
    (authVersion : Option UInt32 := none) (authNextAlg : Algorithm := rootAlg)
    (authSigVersion : UInt32 := 1) (rootKeyId : Option UInt32 := none)
    (ops : List TokenOp) (hfitOps : ∀ op ∈ ops, op.fitsLimits) (doSeal : Bool)
    {tok : Token}
    (htok : .ok tok ∈ support (buildFullToken S ⟨rootAlg, rootSkBytes⟩
      authCode authParams authContext authVersion authNextAlg authSigVersion rootKeyId ops doSeal)) :
    BuiltTokenValid S ⟨rootAlg, rootPkBytes⟩ tok ∧ (doSeal = true → tok.isSealed = true) := by
  obtain ⟨hv, hs, _⟩ := buildFullToken_support_spec S hComp hNonEmpty hroot
    authCode authParams authContext authVersion authNextAlg authSigVersion rootKeyId
    ops hfitOps doSeal htok
  exact ⟨hv, hs⟩

/-- **Full Multi-Step Lifecycle End-to-End Completeness**:
    `createToken → attenuateToken* / thirdParty* → sealToken? → toBytes → parseToken → addToken`. -/
theorem buildFullToken_end_to_end_complete
    (S : DeterministicSuite unifSpec)
    (hComp : ∀ alg, (S.algOf alg).PerfectlyComplete ProbCompRuntime.probComp)
    (hNonEmpty : ∀ alg pk sk msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → σ.isEmpty = false)
    {rootAlg : Algorithm} {rootPkBytes rootSkBytes : ByteArray}
    (hroot : (rootPkBytes, rootSkBytes) ∈ support (S.algOf rootAlg).keygen)
    (authCode : String) (authParams : Params := {}) (authContext : Option String := none)
    (authVersion : Option UInt32 := none) (authNextAlg : Algorithm := rootAlg)
    (authSigVersion : UInt32 := 1) (rootKeyId : Option UInt32 := none)
    (ops : List TokenOp) (hfitOps : ∀ op ∈ ops, op.fitsLimits) (doSeal : Bool)
    (allowSealed : Bool := true) (limits : DecodeLimits := {})
    {tok : Token}
    (htok : .ok tok ∈ support (buildFullToken S ⟨rootAlg, rootSkBytes⟩
      authCode authParams authContext authVersion authNextAlg authSigVersion rootKeyId ops doSeal))
    (hfit : TokenFitsLimits tok limits)
    (hseal : allowSealed = true ∨ doSeal = false) :
    (doSeal = true → tok.isSealed = true) ∧
    Biscuit.parseToken S.toSignatureSuite ⟨rootAlg, rootPkBytes⟩ tok.toBytes allowSealed limits = .ok tok ∧
    ∀ auth0 : Authorizer, ∃ auth',
      auth0.addToken tok = .ok auth' ∧
      auth'.tokenBlocks.size = tok.blocks.size ∧
      SymbolTableExtendsFull auth0.symbols auth'.symbols := by
  obtain ⟨hvalid, hsealed, hunsealed⟩ := buildFullToken_support_spec S hComp hNonEmpty hroot
    authCode authParams authContext authVersion authNextAlg authSigVersion rootKeyId
    ops hfitOps doSeal htok
  have hsealCond : allowSealed = true ∨ tok.isSealed = false :=
    hseal.imp id hunsealed
  exact ⟨hsealed,
    builtTokenValid_parseToken S ⟨rootAlg, rootPkBytes⟩ tok allowSealed limits hvalid hfit hsealCond,
    builtTokenValid_addToken S ⟨rootAlg, rootPkBytes⟩ tok hvalid⟩

end BiscuitProofs.Authorizer
