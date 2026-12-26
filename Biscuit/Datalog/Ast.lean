/-
  Biscuit/Datalog/Ast.lean

  Complete Eclipse Biscuit v3.3+ Datalog abstract syntax tree matching `spec/schema.proto`:
  * All 10 `Term` variants (`Variable`, `Integer`, `Str`, `Date`, `Bytes`, `Bool`, `Set`,
    `Null`, `Array`, `Map`)
  * All 5 `OpUnary`, 30 `OpBinary`, and `OpClosure` expression operations
  * `Scope` (`Authority`, `Previous`, `PublicKey`), `Origin`, `CheckKind` (`One`/`All`/`Reject`),
    `PolicyKind` (`Allow`/`Deny`), and `RunLimits`
  * Canonical ordering, canonicalization, and well-formedness validators per `SPECIFICATIONS.md`
-/
import Biscuit.Crypto.Interface

namespace Biscuit.Datalog

/-- Map keys permitted in Biscuit v3.3 `Map` terms (`MapKey` in `schema.proto`). -/
inductive MapKey where
  | integer (v : Int64)
  | string  (sym : UInt64)
  deriving Repr, DecidableEq, BEq

/-- Datalog terms (`Term` in `schema.proto`). -/
inductive Term where
  | variable (id : UInt32)
  | integer  (v : Int64)
  | string   (sym : UInt64)
  | date     (epochSeconds : UInt64)
  | bytes    (data : ByteArray)
  | bool     (b : Bool)
  | set      (elems : Array Term)
  | null
  | array    (elems : Array Term)
  | map      (entries : Array (MapKey × Term))

mutual
  def beqTerm (a b : Term) : Bool :=
    match a, b with
    | .variable x,      .variable y      => x == y
    | .integer x,       .integer y       => x == y
    | .string x,        .string y        => x == y
    | .date x,          .date y          => x == y
    | .bytes x,         .bytes y         => x == y
    | .bool x,          .bool y          => x == y
    | .set (.mk xs),    .set (.mk ys)    => beqTermList xs ys
    | .null,            .null            => true
    | .array (.mk xs),  .array (.mk ys)  => beqTermList xs ys
    | .map (.mk xs),    .map (.mk ys)    => beqMapEntryList xs ys
    | _,                _                => false
  termination_by sizeOf a

  def beqTermList : List Term → List Term → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqTerm x y && beqTermList xs ys
    | _, _ => false
  termination_by l => sizeOf l

  def beqMapEntryList : List (MapKey × Term) → List (MapKey × Term) → Bool
    | [], [] => true
    | (kx, vx) :: xs, (ky, vy) :: ys => (kx == ky) && beqTerm vx vy && beqMapEntryList xs ys
    | _, _ => false
  termination_by l => sizeOf l
end

instance : BEq Term := ⟨beqTerm⟩

/-- Predicate (`Predicate` in `schema.proto`). -/
structure Predicate where
  name  : UInt64
  terms : Array Term
  deriving BEq

/-- Ground fact (`Fact` in `schema.proto`). -/
structure Fact where
  predicate : Predicate
  deriving BEq

/-- Unary expression operators (`OpUnary.Kind` in `schema.proto`). -/
inductive OpUnary where
  | negate
  | parens
  | length
  | typeOf
  | ffi (name : UInt64)
  deriving Repr, DecidableEq, BEq

/-- Binary expression operators (`OpBinary.Kind` in `schema.proto` — all 30 v3.3 ops). -/
inductive OpBinary where
  | lessThan
  | greaterThan
  | lessOrEqual
  | greaterOrEqual
  | equal
  | contains
  | prefixOp
  | suffixOp
  | regex
  | add
  | sub
  | mul
  | div
  | and
  | or
  | intersection
  | union
  | bitwiseAnd
  | bitwiseOr
  | bitwiseXor
  | notEqual
  | heterogeneousEqual
  | heterogeneousNotEqual
  | lazyAnd
  | lazyOr
  | all
  | any
  | get
  | ffi (name : UInt64)
  | tryOr
  deriving Repr, DecidableEq, BEq

/-- Stack-based expression instructions (`Op` / `OpClosure` in `schema.proto`). -/
inductive Op where
  | value   (t : Term)
  | unary   (u : OpUnary)
  | binary  (b : OpBinary)
  | closure (params : Array UInt32) (ops : Array Op)
  deriving BEq

/-- Reverse-Polish expression (`Expression` in `schema.proto`). -/
structure Expression where
  ops : Array Op
  deriving BEq

/-- Trust scope modifier (`Scope` in `schema.proto`). -/
inductive Scope where
  | authority
  | previous
  | publicKey (pkIdx : Int64)
  deriving Repr, DecidableEq, BEq

/-- Datalog rule (`Rule` in `schema.proto`). -/
structure Rule where
  head        : Predicate
  body        : Array Predicate
  expressions : Array Expression := #[]
  scopes      : Array Scope := #[]
  deriving BEq

/-- Check semantics (`Check.Kind` in `schema.proto`). -/
inductive CheckKind where
  | one    -- `check if`: existential (≥ 1 match)
  | all    -- `check all`: universal (all body matches satisfy expressions)
  | reject -- `reject if`: negative existential (0 matches)
  deriving Repr, DecidableEq, BEq

/-- Check constraint (`Check` in `schema.proto`). -/
structure Check where
  queries : Array Rule
  kind    : CheckKind := .one
  deriving BEq

/-- Authorizer policy polarity (`Policy.Kind` in `schema.proto`). -/
inductive PolicyKind where
  | allow
  | deny
  deriving Repr, DecidableEq, BEq

/-- Authorizer policy (`Policy` in `schema.proto`). -/
structure Policy where
  queries : Array Rule
  kind    : PolicyKind
  deriving BEq

/-- Provenance tag identifying the origin of a fact (`Origin` in `schema.proto`). -/
inductive Origin where
  | authorizer
  | block (id : Nat)
  deriving Repr, DecidableEq, BEq

/-- Evaluation resource limits (`RunLimits` in `schema.proto`). -/
structure RunLimits where
  maxFacts      : UInt64 := 1000
  maxIterations : UInt64 := 100
  maxTimeMs     : UInt64 := 1000
  maxSteps      : Option UInt64 := none
  deriving Repr, BEq

/-- Default step limit specified in Eclipse Biscuit `SPECIFICATIONS.md`. -/
def RunLimits.defaultMaxSteps : UInt64 := 1000

/-- Spec defaults including the 1000-step execution cap. -/
def RunLimits.specDefault : RunLimits := { maxSteps := some RunLimits.defaultMaxSteps }

/-! ### Canonical Ordering & Equality Helpers -/

/-- Total lexicographic byte comparison on `ByteArray`. -/
def compareByteArray (a b : ByteArray) : Ordering :=
  go 0 (min a.size b.size)
where
  go (i fuel : Nat) : Ordering :=
    match fuel with
    | 0 => compare a.size b.size
    | fuel' + 1 =>
        let x := a.get! i
        let y := b.get! i
        match compare x y with
        | .eq => go (i + 1) fuel'
        | ord => ord

/-- Total canonical ordering on `MapKey`. -/
def compareMapKey : MapKey → MapKey → Ordering
  | .integer a, .integer b => compare a.toInt b.toInt
  | .integer _, .string _  => .lt
  | .string _,  .integer _ => .gt
  | .string a,  .string b  => compare a b

instance : Ord MapKey where
  compare := compareMapKey

/-- Constructor rank for canonical `Term` ordering. -/
def Term.tagRank : Term → Nat
  | .variable _ => 0
  | .integer _  => 1
  | .string _   => 2
  | .date _     => 3
  | .bytes _    => 4
  | .bool _     => 5
  | .set _      => 6
  | .null       => 7
  | .array _    => 8
  | .map _      => 9

mutual
  /-- Total structural ordering on `Term`. -/
  def compareTerm (a b : Term) : Ordering :=
    match a, b with
    | .variable x,   .variable y   => compare x y
    | .integer x,    .integer y    => compare x.toInt y.toInt
    | .string x,     .string y     => compare x y
    | .date x,       .date y       => compare x y
    | .bytes x,      .bytes y      => compareByteArray x y
    | .bool x,       .bool y       => compare x y
    | .set (.mk xs), .set (.mk ys) => compareTermList xs ys
    | .null,         .null         => .eq
    | .array (.mk xs), .array (.mk ys) => compareTermList xs ys
    | .map (.mk xs), .map (.mk ys) => compareMapEntryList xs ys
    | x,             y             => compare x.tagRank y.tagRank
  termination_by sizeOf a

  def compareTermList : List Term → List Term → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys =>
        match compareTerm x y with
        | .eq => compareTermList xs ys
        | ord => ord
  termination_by l => sizeOf l

  def compareMapEntryList : List (MapKey × Term) → List (MapKey × Term) → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | (kx, vx) :: xs, (ky, vy) :: ys =>
        match compareMapKey kx ky with
        | .eq =>
            match compareTerm vx vy with
            | .eq => compareMapEntryList xs ys
            | ord => ord
        | ord => ord
  termination_by l => sizeOf l
end

instance : Ord Term where
  compare := compareTerm

/-- Insert into a sorted list using `cmp`, replacing on `.eq` when `replace` is true. -/
def insertSortedBy {α : Type} (cmp : α → α → Ordering) (replace : Bool) (x : α) :
    List α → List α
  | [] => [x]
  | y :: ys =>
      match cmp x y with
      | .lt => x :: y :: ys
      | .eq => if replace then x :: ys else y :: ys
      | .gt => y :: insertSortedBy cmp replace x ys

/-- Sort and deduplicate an `Array` using `cmp`. -/
def sortDedupBy {α : Type} (cmp : α → α → Ordering) (xs : Array α) (replace : Bool := false) :
    Array α :=
  (xs.foldl (init := []) fun acc x => insertSortedBy cmp replace x acc).toArray

mutual
  /-- Normalize nested sets (sorted, deduplicated) and maps (sorted by key, unique keys). -/
  def canonicalizeTerm : Term → Term
    | .set (.mk elems) =>
        let norm := canonicalizeTermList elems
        .set (sortDedupBy compareTerm norm.toArray)
    | .array (.mk elems) =>
        .array (canonicalizeTermList elems).toArray
    | .map (.mk entries) =>
        let norm := canonicalizeMapEntryList entries
        let keyCmp := fun (a b : MapKey × Term) => compareMapKey a.1 b.1
        .map (sortDedupBy keyCmp norm.toArray (replace := true))
    | t => t
  termination_by t => sizeOf t

  def canonicalizeTermList : List Term → List Term
    | [] => []
    | x :: xs => canonicalizeTerm x :: canonicalizeTermList xs
  termination_by l => sizeOf l

  def canonicalizeMapEntryList : List (MapKey × Term) → List (MapKey × Term)
    | [] => []
    | (k, v) :: xs => (k, canonicalizeTerm v) :: canonicalizeMapEntryList xs
  termination_by l => sizeOf l
end

/-- Semantic equality on `Term` (order-insensitive on sets and maps). -/
def canonicalTermEq (a b : Term) : Bool :=
  compareTerm (canonicalizeTerm a) (canonicalizeTerm b) == .eq

/-- Total canonical ordering on `Predicate`. -/
def comparePredicate (a b : Predicate) : Ordering :=
  match compare a.name b.name with
  | .eq => compareTermList a.terms.toList b.terms.toList
  | ord => ord

instance : Ord Predicate where
  compare := comparePredicate

/-- Canonicalize all terms inside a `Predicate`. -/
def canonicalizePredicate (p : Predicate) : Predicate :=
  { p with terms := p.terms.map canonicalizeTerm }

/-- Total canonical ordering on `Fact`. -/
def compareFact (a b : Fact) : Ordering :=
  comparePredicate a.predicate b.predicate

instance : Ord Fact where
  compare := compareFact

/-- Canonicalize all terms inside a `Fact`. -/
def canonicalizeFact (f : Fact) : Fact :=
  { predicate := canonicalizePredicate f.predicate }

/-- Total canonical ordering on `Origin` (`.authorizer` < `.block 0` < `.block 1` < ...). -/
def compareOrigin : Origin → Origin → Ordering
  | .authorizer, .authorizer => .eq
  | .authorizer, .block _    => .lt
  | .block _,    .authorizer => .gt
  | .block i,    .block j    => compare i j

instance : Ord Origin where
  compare := compareOrigin

/-- Canonicalize an origin array into a sorted, deduplicated origin set. -/
def canonicalizeOrigins (os : Array Origin) : Array Origin :=
  sortDedupBy compareOrigin os

/-- Insert `o` into a canonical origin set. -/
def insertOrigin (o : Origin) (os : Array Origin) : Array Origin :=
  (insertSortedBy compareOrigin false o os.toList).toArray

/-- Set union of two origin sets, returned in canonical sorted order. -/
def unionOrigins (a b : Array Origin) : Array Origin :=
  b.foldl (init := canonicalizeOrigins a) fun acc o => insertOrigin o acc

/-- Check whether every origin in `sub` is present in `sup`. -/
def originsSubset (sub sup : Array Origin) : Bool :=
  sub.all fun o => sup.contains o

/-! ### AST Well-Formedness Validators -/

/-- Well-formedness validation errors matching Eclipse Biscuit `SPECIFICATIONS.md`. -/
inductive ValidationError where
  | variableInFact
  | variableInSet
  | nestedSet
  | arrayInSet
  | heterogeneousSet
  | variableInCollection
  | duplicateMapKey
  | unboundHeadVariable (id : UInt32)
  | unboundExpressionVariable (id : UInt32)
  | shadowedVariable (id : UInt32)
  | emptyCheck
  | emptyPolicy
  deriving Repr, DecidableEq, BEq

def Term.isVariable : Term → Bool
  | .variable _ => true
  | _ => false

def Term.isSet : Term → Bool
  | .set _ => true
  | _ => false

def Term.isArray : Term → Bool
  | .array _ => true
  | _ => false

mutual
  /-- True iff `t` contains no `Term.variable` anywhere (including inside collections). -/
  def Term.isConstant : Term → Bool
    | .variable _       => false
    | .set (.mk elems)  => Term.isConstantList elems
    | .array (.mk elems) => Term.isConstantList elems
    | .map (.mk entries) => Term.isConstantMapList entries
    | _                 => true
  termination_by t => sizeOf t

  def Term.isConstantList : List Term → Bool
    | [] => true
    | x :: xs => Term.isConstant x && Term.isConstantList xs
  termination_by l => sizeOf l

  def Term.isConstantMapList : List (MapKey × Term) → Bool
    | [] => true
    | (_, v) :: xs => Term.isConstant v && Term.isConstantMapList xs
  termination_by l => sizeOf l
end

def hasDuplicateMapKeys (entries : Array (MapKey × Term)) : Bool :=
  go 0 #[]
where
  go (i : Nat) (seen : Array MapKey) : Bool :=
    if h : i < entries.size then
      let k := entries[i].1
      if seen.contains k then true
      else go (i + 1) (seen.push k)
    else
      false
  termination_by entries.size - i

mutual
  /-- Validate a term: sets forbid variables, nested sets, arrays, and mixed types;
      arrays & maps forbid variables and duplicate map keys. -/
  def Term.validate : Term → Except ValidationError Unit
    | .set (.mk elems) => Term.validateSetElems none elems
    | .array (.mk elems) => Term.validateCollectionElems elems
    | .map (.mk entries) =>
        if hasDuplicateMapKeys (.mk entries) then
          .error .duplicateMapKey
        else
          Term.validateMapEntries entries
    | _ => .ok ()
  termination_by t => sizeOf t

  def Term.validateSetElems (expectedTag? : Option Nat) : List Term → Except ValidationError Unit
    | [] => .ok ()
    | x :: xs =>
        if x.isVariable then .error .variableInSet
        else if x.isSet then .error .nestedSet
        else if x.isArray then .error .arrayInSet
        else if !x.isConstant then .error .variableInSet
        else
          let tag := x.tagRank
          match expectedTag? with
          | some expTag =>
              if tag != expTag then .error .heterogeneousSet
              else do
                Term.validate x
                Term.validateSetElems (some expTag) xs
          | none => do
              Term.validate x
              Term.validateSetElems (some tag) xs
  termination_by l => sizeOf l

  def Term.validateCollectionElems : List Term → Except ValidationError Unit
    | [] => .ok ()
    | x :: xs =>
        if !x.isConstant then .error .variableInCollection
        else do
          Term.validate x
          Term.validateCollectionElems xs
  termination_by l => sizeOf l

  def Term.validateMapEntries : List (MapKey × Term) → Except ValidationError Unit
    | [] => .ok ()
    | (_, v) :: xs =>
        if !v.isConstant then .error .variableInCollection
        else do
          Term.validate v
          Term.validateMapEntries xs
  termination_by l => sizeOf l
end

def Term.isWellFormed (t : Term) : Bool :=
  (Term.validate t).isOk

private def pushUniqueVar (acc : Array UInt32) (v : UInt32) : Array UInt32 :=
  if acc.contains v then acc else acc.push v

mutual
  /-- Collect all variable IDs occurring inside `t`. -/
  def Term.collectVariablesAux (t : Term) (acc : Array UInt32) : Array UInt32 :=
    match t with
    | .variable id       => pushUniqueVar acc id
    | .set (.mk elems)   => Term.collectVariablesList elems acc
    | .array (.mk elems) => Term.collectVariablesList elems acc
    | .map (.mk entries) => Term.collectVariablesMapList entries acc
    | _                  => acc
  termination_by sizeOf t

  def Term.collectVariablesList : List Term → Array UInt32 → Array UInt32
    | [], acc => acc
    | x :: xs, acc => Term.collectVariablesList xs (Term.collectVariablesAux x acc)
  termination_by l => sizeOf l

  def Term.collectVariablesMapList : List (MapKey × Term) → Array UInt32 → Array UInt32
    | [], acc => acc
    | (_, v) :: xs, acc => Term.collectVariablesMapList xs (Term.collectVariablesAux v acc)
  termination_by l => sizeOf l
end

def Term.variables (t : Term) : Array UInt32 :=
  Term.collectVariablesAux t #[]

def Predicate.variables (p : Predicate) : Array UInt32 :=
  p.terms.foldl (init := #[]) fun acc t => Term.collectVariablesAux t acc

def Predicate.validate (p : Predicate) : Except ValidationError Unit :=
  p.terms.forM Term.validate

mutual
  /-- Validate all literal terms inside an opcode tree. -/
  def Op.validate : Op → Except ValidationError Unit
    | .value t => Term.validate t
    | .closure _ (.mk ops) => Op.validateList ops
    | _ => .ok ()
  termination_by op => sizeOf op

  def Op.validateList : List Op → Except ValidationError Unit
    | [] => .ok ()
    | op :: rest => do
        Op.validate op
        Op.validateList rest
  termination_by l => sizeOf l
end

mutual
  /-- Collect free variables of an opcode relative to already-bound closure parameters. -/
  def Op.freeVariablesAux (bound : Array UInt32) (op : Op) (acc : Array UInt32) : Array UInt32 :=
    match op with
    | .value t =>
        (Term.variables t).foldl (init := acc) fun a v =>
          if bound.contains v then a else pushUniqueVar a v
    | .closure params (.mk ops) =>
        let bound' := params.foldl pushUniqueVar bound
        Op.freeVariablesList bound' ops acc
    | _ => acc
  termination_by sizeOf op

  def Op.freeVariablesList (bound : Array UInt32) : List Op → Array UInt32 → Array UInt32
    | [], acc => acc
    | op :: rest, acc => Op.freeVariablesList bound rest (Op.freeVariablesAux bound op acc)
  termination_by l => sizeOf l
end

/-- Free variables referenced in `e` (excluding closure-bound parameters). -/
def Expression.freeVariables (e : Expression) : Array UInt32 :=
  Op.freeVariablesList #[] e.ops.toList #[]

def Expression.validate (e : Expression) : Except ValidationError Unit :=
  Op.validateList e.ops.toList

def Expression.isWellFormed (e : Expression) : Bool :=
  (Expression.validate e).isOk

mutual
  /-- Detect whether any closure parameter shadows a variable in `bound` or repeats in `params`. -/
  def Op.checkShadowing (bound : Array UInt32) : Op → Except ValidationError Unit
    | .closure params (.mk ops) => do
        let bound' ← params.foldlM (init := bound) fun acc p =>
          if acc.contains p then .error (.shadowedVariable p)
          else .ok (acc.push p)
        Op.checkShadowingList bound' ops
    | _ => .ok ()
  termination_by op => sizeOf op

  def Op.checkShadowingList (bound : Array UInt32) : List Op → Except ValidationError Unit
    | [] => .ok ()
    | op :: rest => do
        Op.checkShadowing bound op
        Op.checkShadowingList bound rest
  termination_by l => sizeOf l
end

def Expression.hasShadowedVariable (bound : Array UInt32) (e : Expression) : Bool :=
  !(Op.checkShadowingList bound e.ops.toList).isOk

/-- Validate a ground `Fact`: all terms must be well-formed constants (no variables). -/
def Fact.validate (f : Fact) : Except ValidationError Unit :=
  f.predicate.terms.forM fun t => do
    if !t.isConstant then throw .variableInFact
    Term.validate t

def Fact.isWellFormed (f : Fact) : Bool :=
  (Fact.validate f).isOk

/-- Validate a `Rule`: well-formed terms, all head variables and expression free variables bound in `body`.
    (Closure parameter shadowing is checked at runtime per Eclipse Biscuit v3.3.) -/
def Rule.validate (r : Rule) : Except ValidationError Unit := do
  r.head.validate
  r.body.forM Predicate.validate
  r.expressions.forM Expression.validate
  let bodyVars := r.body.foldl (init := #[]) fun acc p =>
    (p.variables).foldl pushUniqueVar acc
  for v in r.head.variables do
    if !bodyVars.contains v then
      throw (.unboundHeadVariable v)
  for e in r.expressions do
    for v in e.freeVariables do
      if !bodyVars.contains v then
        throw (.unboundExpressionVariable v)

def Rule.isWellFormed (r : Rule) : Bool :=
  (Rule.validate r).isOk

/-- Validate a `Check` (non-empty list of valid queries). -/
def Check.validate (c : Check) : Except ValidationError Unit := do
  if c.queries.isEmpty then throw .emptyCheck
  c.queries.forM Rule.validate

def Check.isWellFormed (c : Check) : Bool :=
  (Check.validate c).isOk

/-- Validate a `Policy` (non-empty list of valid queries). -/
def Policy.validate (p : Policy) : Except ValidationError Unit := do
  if p.queries.isEmpty then throw .emptyPolicy
  p.queries.forM Rule.validate

def Policy.isWellFormed (p : Policy) : Bool :=
  (Policy.validate p).isOk

end Biscuit.Datalog
