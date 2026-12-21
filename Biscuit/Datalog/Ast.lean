/-
  Biscuit/Datalog/Ast.lean

  Complete Eclipse Biscuit v3.3+ Datalog abstract syntax tree matching `spec/schema.proto`:
  * All 10 `Term` variants (`Variable`, `Integer`, `Str`, `Date`, `Bytes`, `Bool`, `Set`,
    `Null`, `Array`, `Map`)
  * All 5 `OpUnary`, 30 `OpBinary`, and `OpClosure` expression operations
  * `Scope` (`Authority`, `Previous`, `PublicKey`), `Origin`, `CheckKind` (`One`/`All`/`Reject`),
    `PolicyKind` (`Allow`/`Deny`), and `RunLimits`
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
  deriving BEq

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

end Biscuit.Datalog
