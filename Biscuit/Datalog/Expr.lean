import Biscuit.Datalog.Ast
import Biscuit.Format.SymbolTable

/-! Stack-based Datalog expression evaluator. -/

namespace Biscuit.Datalog.Expr

/-- Expression evaluation errors (strictly typed; never silently coerces). -/
inductive EvalError where
  | stackUnderflow
  | unboundVariable (id : UInt32)
  | typeMismatch (op : String)
  | integerOverflow
  | divisionByZero
  | invalidRegex (pattern : String)
  | unknownSymbol (id : UInt64)
  | unsupportedFfi (name : UInt64)
  | nonBooleanResult
  deriving Repr, BEq

/-- Variable substitution map produced while matching a rule/check body. -/
abbrev Bindings := Array (UInt32 × Term)

end Biscuit.Datalog.Expr
