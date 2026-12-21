import Biscuit.Datalog.Ast
import Biscuit.Format.SymbolTable

/-! Shared types, encoding/date helpers, and pretty-printer for Biscuit v3.3 Datalog. -/

namespace Biscuit.Datalog.Parser

open Biscuit.Format (SymbolTable)
open Biscuit.Crypto (Algorithm PublicKey)

/-- Syntax error returned by the Datalog text parser. -/
structure ParseError where
  offset  : Nat
  message : String
  deriving Repr, BEq, Inhabited

/-- Parameter values for `{param}` placeholders in Datalog templates. -/
inductive ParamValue where
  | integer (v : Int64)
  | string  (s : String)
  | date    (epochSeconds : UInt64)
  | bytes   (data : ByteArray)
  | bool    (b : Bool)
  | null
  | set     (elems : Array ParamValue)
  | array   (elems : Array ParamValue)
  | map     (entries : Array (ParamValue × ParamValue))
  | term    (t : Term)
  deriving BEq

/-- Optional parameter bindings for `{param}` term and public-key placeholders. -/
structure Params where
  terms      : Array (String × ParamValue) := #[]
  publicKeys : Array (String × PublicKey) := #[]
  deriving BEq

/-- Parsed Biscuit token block (block-level scopes, facts, rules, and checks). -/
structure ParsedBlock where
  symbols : SymbolTable
  scopes  : Array Scope := #[]
  facts   : Array Fact := #[]
  rules   : Array Rule := #[]
  checks  : Array Check := #[]
  deriving BEq

/-- Parsed Biscuit authorizer source (scopes, facts, rules, checks, and policies). -/
structure ParsedAuthorizer where
  symbols  : SymbolTable
  scopes   : Array Scope := #[]
  facts    : Array Fact := #[]
  rules    : Array Rule := #[]
  checks   : Array Check := #[]
  policies : Array Policy := #[]
  deriving BEq

/-! ### Encoding & Calendar Helpers -/

@[inline] def hexByteVal? (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else none

private def hexDigit (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + v - 10)

/-- Encode a `ByteArray` as lowercase hexadecimal. -/
def encodeHex (bs : ByteArray) : String := Id.run do
  let mut out : Array Char := Array.mkEmpty (bs.size * 2)
  for b in bs.data do
    out := out.push (hexDigit (b >>> 4))
    out := out.push (hexDigit (b &&& 0x0F))
  return String.ofList out.toList

def decodeHexRange (bs : ByteArray) (start stop : Nat) : Except String ByteArray := do
  let len := stop - start
  if len % 2 != 0 then
    throw "hex literal must have an even number of digits"
  let mut out := ByteArray.emptyWithCapacity (len / 2)
  let mut i := start
  while i + 1 < stop do
    match hexByteVal? (bs.get! i), hexByteVal? (bs.get! (i + 1)) with
    | some hi, some lo => out := out.push ((hi <<< 4) ||| lo)
    | _, _ => throw "invalid hexadecimal digit"
    i := i + 2
  return out

/-- Decode an even-length hexadecimal string into a `ByteArray`. -/
def decodeHex (s : String) : Except String ByteArray :=
  let bs := s.toUTF8
  decodeHexRange bs 0 bs.size

private def isLeapYear (y : Int) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

private def daysInMonth (y : Int) : Nat → Nat
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Days since 1970-01-01 from a Gregorian civil date (Howard Hinnant's algorithm). -/
private def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := (if y' ≥ 0 then y' else y' - 399) / 400
  let yoe : Int := y' - era * 400
  let m' : Int := (m : Int) + (if m > 2 then -3 else 9)
  let doy : Int := (153 * m' + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Gregorian `(year, month, day)` from non-negative days since 1970-01-01. -/
private def civilFromDays (z : Int) : Int × Nat × Nat :=
  let z' := z + 719468
  let era := (if z' ≥ 0 then z' else z' - 146096) / 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let yFinal := if m ≤ 2 then y + 1 else y
  (yFinal, m.toNat, d.toNat)

private def padNat (width : Nat) (n : Nat) : String :=
  let s := toString n
  if s.length < width then
    String.ofList (List.replicate (width - s.length) '0') ++ s
  else s

/-- Format a UTC Unix timestamp (seconds) as RFC 3339 `YYYY-MM-DDTHH:MM:SSZ`. -/
def printDate (epochSeconds : UInt64) : String :=
  let total := epochSeconds.toNat
  let days := total / 86400
  let rem := total % 86400
  let hh := rem / 3600
  let mm := (rem % 3600) / 60
  let ss := rem % 60
  let (y, mo, d) := civilFromDays (days : Int)
  s!"{padNat 4 y.toNat}-{padNat 2 mo}-{padNat 2 d}T{padNat 2 hh}:{padNat 2 mm}:{padNat 2 ss}Z"

private def escapeString (s : String) : String := Id.run do
  let mut out : Array Char := Array.mkEmpty s.length
  for c in s.toList do
    match c with
    | '\\' => out := out.push '\\' |>.push '\\'
    | '"'  => out := out.push '\\' |>.push '"'
    | '\n' => out := out.push '\\' |>.push 'n'
    | _    => out := out.push c
  return String.ofList out.toList

@[inline] private def isAsciiDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

@[inline] private def readNat2Checked (bs : ByteArray) (i stop : Nat) : Except String Nat :=
  if i + 2 ≤ stop && i + 2 ≤ bs.size then
    let b0 := bs.get! i
    let b1 := bs.get! (i + 1)
    if isAsciiDigit b0 && isAsciiDigit b1 then
      .ok ((b0.toNat - 48) * 10 + (b1.toNat - 48))
    else
      .error "expected two ASCII digits in date literal"
  else
    .error "truncated date literal"

def parseDateRange (bs : ByteArray) (start stop : Nat) : Except String UInt64 := do
  if stop > bs.size || start + 20 > stop then
    throw "truncated date literal"
  let mut year : Nat := 0
  for off in [0 : 4] do
    let b := bs.get! (start + off)
    if !isAsciiDigit b then
      throw "expected 4-digit year in date literal"
    year := year * 10 + (b.toNat - 48)
  let yEnd := start + 4
  if bs.get! yEnd != 45 || bs.get! (yEnd + 3) != 45 ||
      (bs.get! (yEnd + 6) != 84 && bs.get! (yEnd + 6) != 116) ||
      bs.get! (yEnd + 9) != 58 || bs.get! (yEnd + 12) != 58 then
    throw "invalid RFC 3339 date separator"
  let month ← readNat2Checked bs (yEnd + 1) stop
  let day ← readNat2Checked bs (yEnd + 4) stop
  let hour ← readNat2Checked bs (yEnd + 7) stop
  let minute ← readNat2Checked bs (yEnd + 10) stop
  let second ← readNat2Checked bs (yEnd + 13) stop
  let mut idx := yEnd + 15
  if idx < stop && bs.get! idx == 46 then
    idx := idx + 1
    if idx >= stop || !isAsciiDigit (bs.get! idx) then
      throw "expected fractional seconds digits in date literal"
    while idx < stop && isAsciiDigit (bs.get! idx) do
      idx := idx + 1
  let tzOffsetSecs : Int ←
    if idx < stop then
      let b := bs.get! idx
      if b == 90 || b == 122 then
        if idx + 1 != stop then throw "unexpected trailing characters in date literal"
        pure 0
      else if b == 43 || b == 45 then
        if idx + 6 != stop || bs.get! (idx + 3) != 58 then
          throw "invalid timezone offset in date literal"
        let oh ← readNat2Checked bs (idx + 1) stop
        let om ← readNat2Checked bs (idx + 4) stop
        if oh > 23 || om > 59 then throw "invalid timezone offset in date literal"
        let off : Int := ((oh * 3600 + om * 60 : Nat) : Int)
        pure (if b == 43 then off else -off)
      else throw "expected 'Z' or timezone offset in date literal"
    else throw "expected 'Z' or timezone offset in date literal"
  let yInt : Int := (year : Int)
  if month < 1 || month > 12 then throw "invalid month in date literal"
  if day < 1 || day > daysInMonth yInt month then throw "invalid day in date literal"
  if hour > 23 || minute > 59 || second > 59 then throw "invalid time in date literal"
  let days := daysFromCivil yInt month day
  let totalSecs : Int :=
    days * 86400 + (hour * 3600 + minute * 60 + second : Nat) - tzOffsetSecs
  if totalSecs < 0 then throw "date precedes Unix epoch (1970-01-01T00:00:00Z)"
  if totalSecs ≥ (UInt64.size : Int) then throw "date exceeds UInt64 timestamp range"
  return UInt64.ofNat totalSecs.toNat


/-! ### Pretty-Printer -/

private def resolveSym (st : SymbolTable) (idx : UInt64) : String :=
  st.resolve? idx |>.getD s!"#{idx}"

private def printVar (st : SymbolTable) (id : UInt32) : String :=
  match st.resolve? id.toUInt64 with
  | some s => "$" ++ s
  | none => s!"${id}"

private def printMapKey (st : SymbolTable) : MapKey → String
  | .integer v => toString v
  | .string sym => "\"" ++ escapeString (resolveSym st sym) ++ "\""

/-- Pretty-print a `Term` using `st`. -/
partial def printTerm (st : SymbolTable) : Term → String
  | .variable id => printVar st id
  | .integer v => toString v
  | .string sym => "\"" ++ escapeString (resolveSym st sym) ++ "\""
  | .date ts => printDate ts
  | .bytes bs => "hex:" ++ encodeHex bs
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .set elems =>
      if elems.isEmpty then "{,}"
      else "{" ++ ", ".intercalate (elems.toList.map (printTerm st)) ++ "}"
  | .array elems =>
      "[" ++ ", ".intercalate (elems.toList.map (printTerm st)) ++ "]"
  | .map entries =>
      if entries.isEmpty then "{}"
      else
        let parts := entries.toList.map fun (k, v) =>
          s!"{printMapKey st k}: {printTerm st v}"
        "{" ++ ", ".intercalate parts ++ "}"

/-- Pretty-print a `Predicate` using `st`. -/
def printPredicate (st : SymbolTable) (p : Predicate) : String :=
  let args := ", ".intercalate (p.terms.toList.map (printTerm st))
  s!"{resolveSym st p.name}({args})"

/-- Pretty-print a `Fact` using `st`. -/
def printFact (st : SymbolTable) (f : Fact) : String :=
  printPredicate st f.predicate

private def printAlgorithm : Algorithm → String
  | .ed25519   => "ed25519"
  | .secp256r1 => "secp256r1"
  | .secp384r1 => "secp384r1"

/-- Pretty-print a `Scope` using `st`. -/
def printScope (st : SymbolTable) : Scope → String
  | .authority => "authority"
  | .previous => "previous"
  | .publicKey pkIdx =>
      if pkIdx.toInt < 0 then s!"pk#{pkIdx}"
      else
        match st.resolvePublicKey? pkIdx.toInt.toNat with
        | some pk => s!"{printAlgorithm pk.algorithm}/{encodeHex pk.bytes}"
        | none => s!"pk#{pkIdx}"

private def printScopes (st : SymbolTable) (scopes : Array Scope) : String :=
  if scopes.isEmpty then ""
  else " trusting " ++ ", ".intercalate (scopes.toList.map (printScope st))

private partial def printOps (st : SymbolTable) (ops : Array Op) : String := Id.run do
  let mut stack : Array String := #[]
  for op in ops do
    match op with
    | .value t =>
        stack := stack.push (printTerm st t)
    | .closure params body =>
        let bodyStr := printOps st body
        if params.isEmpty then
          stack := stack.push bodyStr
        else
          let ps := ", ".intercalate (params.toList.map (printVar st))
          stack := stack.push s!"{ps} -> {bodyStr}"
    | .unary u =>
        let a := stack.back?.getD "<underflow>"
        stack := stack.pop
        let s := match u with
          | .negate => s!"!{a}"
          | .parens => s!"({a})"
          | .length => s!"{a}.length()"
          | .typeOf => s!"{a}.type()"
          | .ffi name => s!"{a}.extern::{resolveSym st name}()"
        stack := stack.push s
    | .binary b =>
        let rhs := stack.back?.getD "<underflow>"
        stack := stack.pop
        let lhs := stack.back?.getD "<underflow>"
        stack := stack.pop
        let s := match b with
          | .lessThan => s!"{lhs} < {rhs}"
          | .greaterThan => s!"{lhs} > {rhs}"
          | .lessOrEqual => s!"{lhs} <= {rhs}"
          | .greaterOrEqual => s!"{lhs} >= {rhs}"
          | .equal => s!"{lhs} === {rhs}"
          | .notEqual => s!"{lhs} !== {rhs}"
          | .heterogeneousEqual => s!"{lhs} == {rhs}"
          | .heterogeneousNotEqual => s!"{lhs} != {rhs}"
          | .add => s!"{lhs} + {rhs}"
          | .sub => s!"{lhs} - {rhs}"
          | .mul => s!"{lhs} * {rhs}"
          | .div => s!"{lhs} / {rhs}"
          | .and | .lazyAnd => s!"{lhs} && {rhs}"
          | .or | .lazyOr => s!"{lhs} || {rhs}"
          | .bitwiseAnd => s!"{lhs} & {rhs}"
          | .bitwiseOr => s!"{lhs} | {rhs}"
          | .bitwiseXor => s!"{lhs} ^ {rhs}"
          | .contains => s!"{lhs}.contains({rhs})"
          | .prefixOp => s!"{lhs}.starts_with({rhs})"
          | .suffixOp => s!"{lhs}.ends_with({rhs})"
          | .regex => s!"{lhs}.matches({rhs})"
          | .intersection => s!"{lhs}.intersection({rhs})"
          | .union => s!"{lhs}.union({rhs})"
          | .all => s!"{lhs}.all({rhs})"
          | .any => s!"{lhs}.any({rhs})"
          | .get => s!"{lhs}.get({rhs})"
          | .tryOr => s!"{lhs}.try_or({rhs})"
          | .ffi name => s!"{lhs}.extern::{resolveSym st name}({rhs})"
        stack := stack.push s
  return stack.back?.getD ""

/-- Pretty-print an `Expression` using `st`. -/
def printExpression (st : SymbolTable) (e : Expression) : String :=
  printOps st e.ops

private def printRuleBody (st : SymbolTable) (r : Rule) : String :=
  let parts := r.body.toList.map (printPredicate st) ++
    r.expressions.toList.map (printExpression st)
  ", ".intercalate parts ++ printScopes st r.scopes

/-- Pretty-print a `Rule` using `st`. -/
def printRule (st : SymbolTable) (r : Rule) : String :=
  s!"{printPredicate st r.head} <- {printRuleBody st r}"

/-- Pretty-print a `Check` using `st`. -/
def printCheck (st : SymbolTable) (c : Check) : String :=
  let kw := match c.kind with
    | .one => "check if"
    | .all => "check all"
    | .reject => "reject if"
  let body := " or ".intercalate (c.queries.toList.map (printRuleBody st))
  s!"{kw} {body}"

/-- Pretty-print a `Policy` using `st`. -/
def printPolicy (st : SymbolTable) (p : Policy) : String :=
  let kw := match p.kind with
    | .allow => "allow if"
    | .deny => "deny if"
  let body := " or ".intercalate (p.queries.toList.map (printRuleBody st))
  s!"{kw} {body}"

end Biscuit.Datalog.Parser
