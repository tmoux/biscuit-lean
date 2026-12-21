/-
  Biscuit/Format/SymbolTable.lean

  Symbol and public-key interning tables per Eclipse Biscuit v2/v3 specification:
  * Default symbol table (indices 0..1023 reserved for spec defaults)
  * Block-accumulated symbol table (indices ≥ 1024)
  * Strict isolation for third-party blocks (self-contained symbol tables)
-/
import Biscuit.Crypto.Interface

namespace Biscuit.Format

/-- Reserved index offset where user/block-defined symbols start in Biscuit v2/v3. -/
def defaultSymbolOffset : Nat := 1024

/-- Interning table mapping integer IDs to strings and public keys. -/
structure SymbolTable where
  defaultSymbols : Array String := #[]
  symbols        : Array String := #[]
  publicKeys     : Array Biscuit.Crypto.PublicKey := #[]
  deriving BEq

namespace SymbolTable

/-- Resolve a symbol index (default symbols `< 1024`, block symbols `≥ 1024`). -/
def resolve? (st : SymbolTable) (idx : UInt64) : Option String :=
  let n := idx.toNat
  if n < defaultSymbolOffset then
    st.defaultSymbols[n]?
  else
    st.symbols[n - defaultSymbolOffset]?

/-- Resolve an interned public key index for `Scope.publicKey`. -/
def resolvePublicKey? (st : SymbolTable) (idx : Nat) : Option Biscuit.Crypto.PublicKey :=
  st.publicKeys[idx]?

end SymbolTable

end Biscuit.Format
