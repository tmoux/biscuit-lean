import Biscuit.Crypto.Interface

/-! Eclipse Biscuit v2/v3 symbol and public-key interning tables. -/

namespace Biscuit.Format

/-- Reserved index offset where block-defined symbols begin (`0..1023` reserved for defaults). -/
def defaultSymbolOffset : Nat := 1024

/-- Eclipse Biscuit v2/v3 default symbol table (indices `0..27`). -/
def defaultSymbols : Array String := #[
  "read", "write", "resource", "operation", "right", "time", "role",
  "owner", "tenant", "namespace", "user", "team", "service", "admin",
  "email", "group", "member", "ip_address", "client", "client_ip",
  "domain", "path", "version", "cluster", "node", "hostname", "nonce",
  "query"
]

inductive SymbolError where
  | symbolOverlap (symbol : String)
  | publicKeyOverlap
  | unknownSymbol (idx : UInt64)
  | unknownPublicKey (idx : Nat)
  deriving Repr, DecidableEq, BEq

/-- Interning table mapping integer IDs to strings and public keys. -/
structure SymbolTable where
  defaultSymbols : Array String := Biscuit.Format.defaultSymbols
  symbols        : Array String := #[]
  publicKeys     : Array Biscuit.Crypto.PublicKey := #[]
  deriving BEq

namespace SymbolTable

def empty : SymbolTable := {}

/-- Resolve a symbol index (`< 1024` in defaults, `≥ 1024` in block-accumulated symbols). -/
def resolve? (st : SymbolTable) (idx : UInt64) : Option String :=
  let n := idx.toNat
  if n < defaultSymbolOffset then
    st.defaultSymbols[n]?
  else
    st.symbols[n - defaultSymbolOffset]?

def resolve (st : SymbolTable) (idx : UInt64) : Except SymbolError String :=
  match st.resolve? idx with
  | some s => .ok s
  | none   => .error (.unknownSymbol idx)

/-- Look up the symbol index for `s` (default symbols take precedence over user symbols). -/
def indexOf? (st : SymbolTable) (s : String) : Option UInt64 :=
  match st.defaultSymbols.findIdx? (· == s) with
  | some i => some i.toUInt64
  | none =>
      match st.symbols.findIdx? (· == s) with
      | some i => some (defaultSymbolOffset + i).toUInt64
      | none   => none

/-- Intern `s`, returning the (possibly extended) table and its symbol index. -/
def intern (st : SymbolTable) (s : String) : SymbolTable × UInt64 :=
  match st.indexOf? s with
  | some idx => (st, idx)
  | none =>
      let idx := (defaultSymbolOffset + st.symbols.size).toUInt64
      ({ st with symbols := st.symbols.push s }, idx)

/-- Resolve an interned public key index for `Scope.publicKey`. -/
def resolvePublicKey? (st : SymbolTable) (idx : Nat) : Option Biscuit.Crypto.PublicKey :=
  st.publicKeys[idx]?

def resolvePublicKey (st : SymbolTable) (idx : Nat) : Except SymbolError Biscuit.Crypto.PublicKey :=
  match st.resolvePublicKey? idx with
  | some pk => .ok pk
  | none    => .error (.unknownPublicKey idx)

def indexOfPublicKey? (st : SymbolTable) (pk : Biscuit.Crypto.PublicKey) : Option Nat :=
  st.publicKeys.findIdx? (· == pk)

/-- Intern a public key, returning the (possibly extended) table and its index. -/
def internPublicKey (st : SymbolTable) (pk : Biscuit.Crypto.PublicKey) : SymbolTable × Nat :=
  match st.indexOfPublicKey? pk with
  | some idx => (st, idx)
  | none =>
      let idx := st.publicKeys.size
      ({ st with publicKeys := st.publicKeys.push pk }, idx)

/-- Append a block's symbols, rejecting any overlap with defaults, prior symbols, or duplicates. -/
def appendBlockSymbols (st : SymbolTable) (syms : Array String) : Except SymbolError SymbolTable :=
  syms.foldlM (init := st) fun acc s =>
    if acc.indexOf? s |>.isSome then
      .error (.symbolOverlap s)
    else
      .ok { acc with symbols := acc.symbols.push s }

/-- Append a block's public keys, rejecting any overlap with prior keys or duplicates. -/
def appendBlockPublicKeys (st : SymbolTable) (pks : Array Biscuit.Crypto.PublicKey) :
    Except SymbolError SymbolTable :=
  pks.foldlM (init := st) fun acc pk =>
    if acc.indexOfPublicKey? pk |>.isSome then
      .error .publicKeyOverlap
    else
      .ok { acc with publicKeys := acc.publicKeys.push pk }

/-- Extend `st` with a first-party block's symbols and public keys. -/
def extendBlock (st : SymbolTable) (syms : Array String) (pks : Array Biscuit.Crypto.PublicKey) :
    Except SymbolError SymbolTable := do
  let st1 ← st.appendBlockSymbols syms
  st1.appendBlockPublicKeys pks

/-- Build an isolated local symbol table for a third-party block (default symbols + block-local only). -/
def isolated (syms : Array String) (pks : Array Biscuit.Crypto.PublicKey) :
    Except SymbolError SymbolTable :=
  SymbolTable.empty.extendBlock syms pks

/-- Process a block's symbol/public-key tables, returning `(nextTokenTable, blockEffectiveTable)`.
    Third-party blocks get an isolated table and never mutate `tokenSt`. -/
def forBlock (tokenSt : SymbolTable) (isThirdParty : Bool)
    (syms : Array String) (pks : Array Biscuit.Crypto.PublicKey) :
    Except SymbolError (SymbolTable × SymbolTable) :=
  if isThirdParty then do
    let localSt ← isolated syms pks
    pure (tokenSt, localSt)
  else do
    let nextSt ← tokenSt.extendBlock syms pks
    pure (nextSt, nextSt)

def currentSymbolOffset (st : SymbolTable) : Nat := st.symbols.size

def currentPublicKeyOffset (st : SymbolTable) : Nat := st.publicKeys.size

/-- Extract newly interned symbols starting at `offset` (for serializing a newly built block). -/
def splitSymbolsFrom (st : SymbolTable) (offset : Nat) : Array String :=
  st.symbols.extract offset st.symbols.size

/-- Extract newly interned public keys starting at `offset` (for serializing a newly built block). -/
def splitPublicKeysFrom (st : SymbolTable) (offset : Nat) : Array Biscuit.Crypto.PublicKey :=
  st.publicKeys.extract offset st.publicKeys.size

end SymbolTable

end Biscuit.Format
