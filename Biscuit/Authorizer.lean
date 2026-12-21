import Biscuit.Crypto.Chain
import Biscuit.Format.Protobuf
import Biscuit.Format.SymbolTable
import Biscuit.Datalog.World
import Biscuit.Datalog.Parser

/-! Authorizer evaluation pipeline: chain verification, decoding, rule closure, checks, and policies. -/

namespace Biscuit

/-- Authorization failure taxonomy matching Eclipse Biscuit conformance outcomes. -/
inductive AuthError where
  | crypto (err : Crypto.CryptoError)
  | decode (err : Format.Protobuf.DecodeError)
  | datalog (err : Datalog.RunError)
  | failedCheck (blockOrigin : Datalog.Origin) (checkIndex : Nat)
  | deniedByPolicy (policyIndex : Nat)
  | noMatchingPolicy
  deriving Repr, BEq

/-- Top-level authorization verdict. -/
inductive AuthDecision where
  | allow (matchedPolicyIndex : Nat)
  | deny  (reason : AuthError)
  deriving Repr, BEq

/-- Authorizer configuration holding ambient facts, rules, checks, policies, and limits. -/
structure Authorizer where
  symbols  : Format.SymbolTable := {}
  facts    : Array Datalog.Fact := #[]
  rules    : Array Datalog.Rule := #[]
  checks   : Array Datalog.Check := #[]
  policies : Array Datalog.Policy := #[]
  limits   : Datalog.RunLimits := {}

end Biscuit
