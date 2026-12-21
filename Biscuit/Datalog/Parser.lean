import Biscuit.Datalog.Ast

/-! Biscuit Datalog text-format parser and pretty-printer. -/

namespace Biscuit.Datalog.Parser

/-- Syntax error returned by the Datalog text parser. -/
structure ParseError where
  offset  : Nat
  message : String
  deriving Repr, BEq

end Biscuit.Datalog.Parser
