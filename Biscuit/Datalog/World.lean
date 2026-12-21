import Biscuit.Datalog.Ast
import Biscuit.Datalog.Expr

/-! Origin-tagged Datalog fact store and bounded fixed-point evaluation. -/

namespace Biscuit.Datalog

/-- A fact paired with the exact set of origins that contributed to its derivation. -/
structure TaggedFact where
  origins : Array Origin
  fact    : Fact
  deriving BEq

/-- Fixed-point evaluation failure modes (bounded by `RunLimits`). -/
inductive RunError where
  | tooManyFacts
  | tooManyIterations
  | tooManySteps
  | timeout
  | exprError (err : Expr.EvalError)
  deriving Repr, BEq

/-- Authorizer evaluation world holding base facts, derived facts, and iteration count. -/
structure World where
  facts      : Array TaggedFact := #[]
  iterations : UInt64 := 0
  steps      : UInt64 := 0
  deriving BEq

end Biscuit.Datalog
