import Biscuit.Datalog.Ast
import Biscuit.Format.SymbolTable
import Lasp.Codegen
import Std.Data.HashMap

/-! Eclipse Biscuit v3.3 Datalog text-format parser (end-to-end `lasp`-compiled
    fused DFA parser with single-loop `Hoas.precedenceTable` expressions) and
    canonical pretty-printer. -/

namespace Biscuit.Datalog.Parser

open Biscuit.Format (SymbolTable)
open Biscuit.Crypto (Algorithm PublicKey)
open Lasp Lasp.Regex Lasp.Lexer Lasp.Hoas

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

@[inline] private def hexByteVal? (b : UInt8) : Option UInt8 :=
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

private def decodeHexRange (bs : ByteArray) (start stop : Nat) : Except String ByteArray := do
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
    | _    => out := out.push c
  return String.ofList out.toList

@[inline] private def readNat2 (bs : ByteArray) (i : Nat) : Nat :=
  ((bs.get! i).toNat - 48) * 10 + ((bs.get! (i + 1)).toNat - 48)

private def parseDateRange (bs : ByteArray) (start stop : Nat) : Except String UInt64 := do
  let mut yEnd := start
  let mut year : Nat := 0
  while yEnd < stop && (let b := bs.get! yEnd; 48 ≤ b && b ≤ 57) do
    year := year * 10 + ((bs.get! yEnd).toNat - 48)
    yEnd := yEnd + 1
  let month := readNat2 bs (yEnd + 1)
  let day := readNat2 bs (yEnd + 4)
  let hour := readNat2 bs (yEnd + 7)
  let minute := readNat2 bs (yEnd + 10)
  let second := readNat2 bs (yEnd + 13)
  let mut idx := yEnd + 15
  if idx < stop && bs.get! idx == 46 then
    idx := idx + 1
    while idx < stop && (let b := bs.get! idx; 48 ≤ b && b ≤ 57) do
      idx := idx + 1
  let tzOffsetSecs : Int ←
    if idx < stop then
      let b := bs.get! idx
      if b == 90 || b == 122 then pure 0
      else if b == 43 then
        let oh := readNat2 bs (idx + 1)
        let om := readNat2 bs (idx + 4)
        if oh > 23 || om > 59 then throw "invalid timezone offset in date literal"
        pure ((oh * 3600 + om * 60 : Nat) : Int)
      else if b == 45 then
        let oh := readNat2 bs (idx + 1)
        let om := readNat2 bs (idx + 4)
        if oh > 23 || om > 59 then throw "invalid timezone offset in date literal"
        pure (-((oh * 3600 + om * 60 : Nat) : Int))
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

/-! ### End-to-End `lasp`-Compiled Biscuit v3.3 Parser -/

namespace Raw

/-- Unsigned integer literal paired with its starting byte offset (for `-42` adjacency checks). -/
structure NatTok where
  start : USize
  val   : UInt64
  deriving Repr, BEq, Inhabited

/-- Statement-introducing keyword (`check`, `reject`, `allow`, `deny`). -/
inductive StmtKw where
  | check | reject | allow | deny
  deriving Repr, BEq, Inhabited

/-- Uninterned Biscuit v3.3 term AST produced directly by the `lasp` parser. -/
inductive RawTerm where
  | var    (name : String)
  | str    (val : String)
  | date   (res : Except String UInt64)
  | posInt (val : UInt64)
  | negInt (minusEnd : USize) (nat : NatTok)
  | hex    (res : Except String ByteArray)
  | bool   (b : Bool)
  | null
  | param  (name : String)
  | array  (elems : List RawTerm)
  | set    (elems : List RawTerm)
  | map    (entries : List (RawTerm × RawTerm))
  deriving Inhabited

/-- Uninterned Biscuit v3.3 expression AST built by `Hoas.precedenceTable`. -/
inductive RawExpr where
  | term      (t : RawTerm)
  | parens    (e : RawExpr)
  | not       (e : RawExpr)
  | bin       (op : OpBinary) (lhs rhs : RawExpr)
  | index     (base idx : RawExpr)
  | method    (base : RawExpr) (name : String) (arg : Option RawExpr)
  | methodAll (base : RawExpr) (params : Array String) (body : RawExpr)
  | methodAny (base : RawExpr) (params : Array String) (body : RawExpr)
  deriving Inhabited

/-- Uninterned scope entry (`authority`, `previous`, `<alg>/<hex>`, or `{param}`). -/
inductive RawScope where
  | kw     (name : String)
  | pubKey (raw : String)
  | param  (name : String)
  deriving Inhabited

/-- Uninterned predicate (`name(t1, ..., tn)`). -/
structure RawPred where
  name  : String
  terms : Array RawTerm
  deriving Inhabited

/-- Uninterned rule-body item (predicate or expression). -/
inductive RawBodyItem where
  | pred (p : RawPred)
  | expr (e : RawExpr)
  deriving Inhabited

/-- Uninterned rule/query body (`items` + optional `trusting scopes`). -/
structure RawRuleBody where
  items  : Array RawBodyItem
  scopes : Array RawScope
  deriving Inhabited

/-- Tail after `check`/`reject`/`allow`/`deny`: predicate args or `<subKw> queries`. -/
inductive KwStmtTail where
  | pred    (terms : Array RawTerm) (body : Option RawRuleBody)
  | queries (sub : String) (qs : Array RawRuleBody)
  deriving Inhabited

/-- Uninterned top-level statement. -/
inductive RawStmt where
  | factOrRule (head : RawPred) (body : Option RawRuleBody)
  | kwClause   (kw : StmtKw) (sub : String) (queries : Array RawRuleBody)
  deriving Inhabited

/-- Uninterned block / authorizer program. -/
structure RawProgram where
  scopes : Array RawScope
  stmts  : Array RawStmt
  deriving Inhabited

/-- Tagged parser output covering programs and single-item entry points in one compiled grammar. -/
inductive RawInput where
  | program    (p : RawProgram)
  | singleStmt (s : RawStmt)
  | singleExpr (e : RawExpr)
  | singleTerm (t : RawTerm)
  deriving Inhabited

/-- Compact 36-token set for Eclipse Biscuit v3.3 Datalog (statement/quantifier/operator
    classes are merged with unboxed payloads to minimize DFA states and `.olean` size). -/
inductive BTok where
  -- Internal single-item entry selectors (ASCII control bytes 0x01..0x03)
  | modeStmt | modeExpr | modeTerm
  -- Keywords (6)
  | kwTrusting | kwStmt | kwQuant | kwOr | kwBool | kwNull
  -- Punctuation (12)
  | lparen | rparen | lbrack | rbrack | lbrace | rbrace
  | comma | colon | semi | dot | larrow | rarrow
  -- Operators (10)
  | oror | andand | cmpOp | caret | pipe | amp | plus | minus | mulOp | bang
  -- Literals & Identifiers (7)
  | str | date | nat | hexBytes | pubKey | var | ident
  deriving DecidableEq, Repr

instance : TokenName BTok where
  tokenName
    | .modeStmt => "<stmt>" | .modeExpr => "<expr>" | .modeTerm => "<term>"
    | .kwTrusting => "'trusting'" | .kwStmt => "statement keyword"
    | .kwQuant => "'all'/'any'" | .kwOr => "'or'" | .kwBool => "boolean" | .kwNull => "'null'"
    | .lparen => "'('" | .rparen => "')'" | .lbrack => "'['" | .rbrack => "']'"
    | .lbrace => "'{'" | .rbrace => "'}'" | .comma => "','" | .colon => "':'"
    | .semi => "';'" | .dot => "'.'" | .larrow => "'<-'" | .rarrow => "'->'"
    | .oror => "'||'" | .andand => "'&&'" | .cmpOp => "comparison operator"
    | .caret => "'^'" | .pipe => "'|'" | .amp => "'&'" | .plus => "'+'"
    | .minus => "'-'" | .mulOp => "'*'/'/'" | .bang => "'!'"
    | .str => "string" | .date => "date" | .nat => "integer"
    | .hexBytes => "hex literal" | .pubKey => "public key" | .var => "variable" | .ident => "identifier"

def BPayload : BTok → Type
  | .kwStmt   => StmtKw
  | .kwQuant  => Bool -- true = all, false = any
  | .kwBool   => Bool -- true / false
  | .cmpOp    => OpBinary
  | .minus    => USize
  | .mulOp    => OpBinary
  | .str      => String
  | .date     => Except String UInt64
  | .nat      => NatTok
  | .hexBytes => Except String ByteArray
  | .pubKey   => String
  | .var      => String
  | .ident    => String
  | _         => Unit

/-- Zero-copy Biscuit string decoder (`"..."` → unescaped UTF-8 `String`). -/
def decodeStringSpan (span : Lasp.Runtime.ByteSpan) : String :=
  if span.stop <= span.start + 2 then ""
  else
    let innerStart := span.start + 1
    let innerStop := span.stop - 1
    if !Lasp.Runtime.spanContainsByte span.bs innerStart innerStop 92 then
      Lasp.Runtime.sliceToStringUnchecked span.bs innerStart innerStop
    else
      go span.bs (min innerStop.toNat span.bs.size) innerStart.toNat innerStart.toNat ""
where
  go (bs : ByteArray) (stopN chunkStart i : Nat) (acc : String) : String :=
    if i >= stopN then
      if chunkStart < stopN then
        acc ++ Lasp.Runtime.sliceToStringUnchecked bs chunkStart.toUSize stopN.toUSize
      else acc
    else
      let b := bs.get! i
      if b != 92 then go bs stopN chunkStart (i + 1) acc
      else
        let acc1 :=
          if chunkStart < i then
            acc ++ Lasp.Runtime.sliceToStringUnchecked bs chunkStart.toUSize i.toUSize
          else acc
        if i + 1 >= stopN then acc1
        else
          let c : Char := match bs.get! (i + 1) with
            | 34  => '"'
            | 92  => '\\'
            | 110 => '\n'
            | 114 => '\r'
            | 116 => '\t'
            | 48  => Char.ofNat 0
            | other => Char.ofNat other.toNat
          go bs stopN (i + 2) (i + 2) (acc1.push c)
  termination_by stopN - i

/-- Zero-allocation unsigned integer parser capped at `2^63 + 1` (exact for Int64 range checks). -/
@[inline] def parseNatSpan (span : Lasp.Runtime.ByteSpan) : NatTok :=
  let limit : UInt64 := 9223372036854775809
  let stop := min span.stop.toNat span.bs.size
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    if i >= stop then acc
    else
      let d : UInt64 := ((span.bs.get! i) - 48).toUInt64
      let acc' :=
        if acc >= limit then limit
        else if acc > 922337203685477580 then limit
        else
          let next := acc * 10 + d
          if next > limit then limit else next
      go (i + 1) acc'
  termination_by stop - i
  ⟨span.start, go span.start.toNat 0⟩

@[inline] def decodeStmtKw (s : Lasp.Runtime.ByteSpan) : StmtKw :=
  match s.bs.get! s.start.toNat with
  | 99  => .check  -- 'c'
  | 114 => .reject -- 'r'
  | 97  => .allow  -- 'a'
  | _   => .deny   -- 'd'

@[inline] def decodeQuantKw (s : Lasp.Runtime.ByteSpan) : Bool :=
  s.bs.get! (s.start.toNat + 1) == 108 -- 'l' -> all, 'n' -> any

@[inline] def decodeBoolKw (s : Lasp.Runtime.ByteSpan) : Bool :=
  s.bs.get! s.start.toNat == 116 -- 't' -> true, 'f' -> false

@[inline] def decodeCmpOp (s : Lasp.Runtime.ByteSpan) : OpBinary :=
  let b0 := s.bs.get! s.start.toNat
  let len := s.stop - s.start
  if b0 == 61 then if len == 3 then .equal else .heterogeneousEqual
  else if b0 == 33 then if len == 3 then .notEqual else .heterogeneousNotEqual
  else if b0 == 60 then if len == 2 then .lessOrEqual else .lessThan
  else if len == 2 then .greaterOrEqual else .greaterThan

@[inline] def decodeMulOp (s : Lasp.Runtime.ByteSpan) : OpBinary :=
  if s.bs.get! s.start.toNat == 42 then .mul else .div

@[inline] def parseDateSpan (s : Lasp.Runtime.ByteSpan) : Except String UInt64 :=
  parseDateRange s.bs s.start.toNat (min s.stop.toNat s.bs.size)

@[inline] def decodeHexSpan (s : Lasp.Runtime.ByteSpan) : Except String ByteArray :=
  decodeHexRange s.bs (s.start.toNat + 4) (min s.stop.toNat s.bs.size)

@[inline] def spanStop (s : Lasp.Runtime.ByteSpan) : USize := s.stop
@[inline] def spanStr (s : Lasp.Runtime.ByteSpan) : String := s.toStringUnchecked
@[inline] def spanDrop1 (s : Lasp.Runtime.ByteSpan) : String := s.toSubStringUnchecked 1 0

-- Semantic action helpers for `compile_parser`
@[inline] def stmtKwName : StmtKw → String
  | .check => "check" | .reject => "reject" | .allow => "allow" | .deny => "deny"
@[inline] def quantKwName (isAll : Bool) : String := if isAll then "all" else "any"

@[inline] def mkPosInt (n : NatTok) : RawTerm := .posInt n.val
@[inline] def mkNegInt (p : USize × NatTok) : RawTerm := .negInt p.1 p.2
@[inline] def consTerm (p : RawTerm × List RawTerm) : List RawTerm := p.1 :: p.2
@[inline] def mkArrayTerm (p : RawTerm × List RawTerm) : RawTerm := .array (p.1 :: p.2)
@[inline] def consEntry (p : (RawTerm × RawTerm) × List (RawTerm × RawTerm)) : List (RawTerm × RawTerm) := p.1 :: p.2
@[inline] def mkMapTail (p : RawTerm × List (RawTerm × RawTerm)) : RawTerm → RawTerm :=
  fun k0 => .map ((k0, p.1) :: p.2)
@[inline] def mkSetTail (rest : List RawTerm) : RawTerm → RawTerm :=
  fun t0 => .set (t0 :: rest)
@[inline] def applyTermTail (p : RawTerm × (RawTerm → RawTerm)) : RawTerm := p.2 p.1

@[inline] def mkBinOp (op : OpBinary) (a b : RawExpr) : RawExpr := .bin op a b
@[inline] def mkPostIndex (idx : RawExpr) (base : RawExpr) : RawExpr := .index base idx
@[inline] def mkPostMethod (p : String × Option RawExpr) (base : RawExpr) : RawExpr := .method base p.1 p.2
@[inline] def mkPostQuant (p : Bool × (Array String × RawExpr)) (base : RawExpr) : RawExpr :=
  if p.1 then .methodAll base p.2.1 p.2.2 else .methodAny base p.2.1 p.2.2
@[inline] def singletonStr (s : String) : Array String := #[s]
@[inline] def pushStr (p : Array String × String) : Array String := p.1.push p.2

@[inline] def singletonTerm (t : RawTerm) : Array RawTerm := #[t]
@[inline] def pushTerm (p : Array RawTerm × RawTerm) : Array RawTerm := p.1.push p.2
@[inline] def mkPred (p : String × Array RawTerm) : RawPred := ⟨p.1, p.2⟩

@[inline] def singletonScope (s : RawScope) : Array RawScope := #[s]
@[inline] def pushScope (p : Array RawScope × RawScope) : Array RawScope := p.1.push p.2

@[inline] def singletonBodyItem (x : RawBodyItem) : Array RawBodyItem := #[x]
@[inline] def pushBodyItem (p : Array RawBodyItem × RawBodyItem) : Array RawBodyItem := p.1.push p.2
@[inline] def mkRuleBody (p : Array RawBodyItem × Array RawScope) : RawRuleBody := ⟨p.1, p.2⟩
@[inline] def singletonBody (b : RawRuleBody) : Array RawRuleBody := #[b]
@[inline] def pushBody (p : Array RawRuleBody × RawRuleBody) : Array RawRuleBody := p.1.push p.2

@[inline] def mkPredRuleTail (name : String) (tail : Array RawTerm × Option RawRuleBody) : RawStmt :=
  .factOrRule ⟨name, tail.1⟩ tail.2
@[inline] def mkNamedPredRule (p : String × (Array RawTerm × Option RawRuleBody)) : RawStmt :=
  .factOrRule ⟨p.1, p.2.1⟩ p.2.2
@[inline] def mkKwPredTail (tail : Array RawTerm × Option RawRuleBody) : KwStmtTail :=
  .pred tail.1 tail.2
@[inline] def mkKwQueryTail (p : String × Array RawRuleBody) : KwStmtTail :=
  .queries p.1 p.2
@[inline] def mkKwStmt (p : StmtKw × KwStmtTail) : RawStmt :=
  match p.2 with
  | .pred terms body => .factOrRule ⟨stmtKwName p.1, terms⟩ body
  | .queries sub qs  => .kwClause p.1 sub qs

@[inline] def pushStmt (p : Array RawStmt × RawStmt) : Array RawStmt := p.1.push p.2
@[inline] def mkProgWithScopes (p : Array RawScope × Array RawStmt) : RawProgram := ⟨p.1, p.2⟩
@[inline] def mkProgWithFirst (p : RawStmt × Array RawStmt) : RawProgram := ⟨#[], #[p.1] ++ p.2⟩
@[inline] def mkTrustingFirstProg (p : (Array RawTerm × Option RawRuleBody) × Array RawStmt) : RawProgram :=
  ⟨#[], #[.factOrRule ⟨"trusting", p.1.1⟩ p.1.2] ++ p.2⟩

/-- Declarative `lasp` lexer for Eclipse Biscuit v3.3 Datalog (whitespace, `//` and `/* */`
    comments, RFC 3629 UTF-8 strings & identifiers, RFC 3339 dates, `hex:`, public keys,
    `$var`, keywords, and all v3.3 operators). -/
def biscuitLexer : StagedLexer ByteArray BTok BPayload :=
  let lineComment := string "//" ++ᵣ mkStar (noneOf "\n")
  let blockComment :=
    string "/*"
      ++ᵣ mkStar (noneOf "*" |ᵣ (plus (char '*') ++ᵣ noneOf "*/"))
      ++ᵣ plus (char '*') ++ᵣ char '/'
  let strChar :=
    mkBytes ((ByteSet.range 0x00 0x7F).diff (ByteSet.ofString "\"\\"))
      |ᵣ utf8NonAscii
      |ᵣ (byte 92 ++ᵣ oneOf "\"\\nrt0")
  let strLit := byte 34 ++ᵣ mkStar strChar ++ᵣ byte 34
  let d2 := digit ++ᵣ digit
  let dateLit :=
    plus digit ++ᵣ char '-' ++ᵣ d2 ++ᵣ char '-' ++ᵣ d2 ++ᵣ oneOf "Tt"
      ++ᵣ d2 ++ᵣ char ':' ++ᵣ d2 ++ᵣ char ':' ++ᵣ d2
      ++ᵣ opt (char '.' ++ᵣ plus digit)
      ++ᵣ (oneOf "Zz" |ᵣ (oneOf "+-" ++ᵣ d2 ++ᵣ char ':' ++ᵣ d2))
  let identStart := alpha |ᵣ utf8NonAscii
  let identCont := alphaNum |ᵣ oneOf "_:" |ᵣ utf8NonAscii
  let identR := identStart ++ᵣ mkStar identCont
  let varR := char '$' ++ᵣ plus identCont
  let hexR := string "hex:" ++ᵣ mkStar alphaNum
  let pkR := (string "ed25519/" |ᵣ string "secp256r1/" |ᵣ string "secp384r1/") ++ᵣ plus Lasp.Regex.hexDigit
  let stmtKwR := string "check" |ᵣ string "reject" |ᵣ string "allow" |ᵣ string "deny"
  let cmpR :=
    string "===" |ᵣ string "!==" |ᵣ string "==" |ᵣ string "!="
      |ᵣ string "<=" |ᵣ string ">=" |ᵣ char '<' |ᵣ char '>'
  [ plus space   ==> skip
  , lineComment  ==> skip
  , blockComment ==> skip
  , byte 0x01    ==> emit (Payload := BPayload) .modeStmt
  , byte 0x02    ==> emit (Payload := BPayload) .modeExpr
  , byte 0x03    ==> emit (Payload := BPayload) .modeTerm
  , string "trusting" ==> emit (Payload := BPayload) .kwTrusting
  , stmtKwR           ==> emitWithSpan (Payload := BPayload) .kwStmt (act% decodeStmtKw)
  , (string "all" |ᵣ string "any")   ==> emitWithSpan (Payload := BPayload) .kwQuant (act% decodeQuantKw)
  , string "or"                      ==> emit (Payload := BPayload) .kwOr
  , (string "true" |ᵣ string "false") ==> emitWithSpan (Payload := BPayload) .kwBool (act% decodeBoolKw)
  , string "null"                    ==> emit (Payload := BPayload) .kwNull
  , char '('     ==> emit (Payload := BPayload) .lparen
  , char ')'     ==> emit (Payload := BPayload) .rparen
  , char '['     ==> emit (Payload := BPayload) .lbrack
  , char ']'     ==> emit (Payload := BPayload) .rbrack
  , char '{'     ==> emit (Payload := BPayload) .lbrace
  , char '}'     ==> emit (Payload := BPayload) .rbrace
  , char ','     ==> emit (Payload := BPayload) .comma
  , char ':'     ==> emit (Payload := BPayload) .colon
  , char ';'     ==> emit (Payload := BPayload) .semi
  , char '.'     ==> emit (Payload := BPayload) .dot
  , string "<-"  ==> emit (Payload := BPayload) .larrow
  , string "->"  ==> emit (Payload := BPayload) .rarrow
  , cmpR         ==> emitWithSpan (Payload := BPayload) .cmpOp (act% decodeCmpOp)
  , string "||"  ==> emit (Payload := BPayload) .oror
  , string "&&"  ==> emit (Payload := BPayload) .andand
  , char '!'     ==> emit (Payload := BPayload) .bang
  , char '^'     ==> emit (Payload := BPayload) .caret
  , char '|'     ==> emit (Payload := BPayload) .pipe
  , char '&'     ==> emit (Payload := BPayload) .amp
  , char '+'     ==> emit (Payload := BPayload) .plus
  , char '-'     ==> emitWithSpan (Payload := BPayload) .minus (act% spanStop)
  , (char '*' |ᵣ char '/') ==> emitWithSpan (Payload := BPayload) .mulOp (act% decodeMulOp)
  , strLit       ==> emitWithSpan (Payload := BPayload) .str (act% decodeStringSpan)
  , dateLit      ==> emitWithSpan (Payload := BPayload) .date (act% parseDateSpan)
  , plus digit   ==> emitWithSpan (Payload := BPayload) .nat (act% parseNatSpan)
  , hexR         ==> emitWithSpan (Payload := BPayload) .hexBytes (act% decodeHexSpan)
  , pkR          ==> emitWithSpan (Payload := BPayload) .pubKey (act% spanStr)
  , varR         ==> emitWithSpan (Payload := BPayload) .var (act% spanDrop1)
  , identR       ==> emitWithSpan (Payload := BPayload) .ident (act% spanStr)
  ]

private def t {ctx : List Type} (k : BTok) : Hoas ctx SAct BTok BPayload (BPayload k) :=
  Hoas.tok (Payload := BPayload) k

/-- Full Eclipse Biscuit v3.3 Datalog grammar using `Hoas.precedenceTable` for all 8 infix
    expression levels + prefix `!` + postfix `.method(...)` / `[idx]` in a single compiled parser. -/
def biscuitGrammar : StagedGrammar BTok BPayload RawInput :=
  let nonLitIdentG : Hoas _ SAct BTok BPayload String :=
    choice
      [ t .ident
      , t .kwTrusting $>> const% "trusting"
      , act% stmtKwName  <$$> t .kwStmt
      , act% quantKwName <$$> t .kwQuant
      , t .kwOr       $>> const% "or"
      ]
  share nonLitIdentG fun nonLitIdentRef =>
  let termG : Hoas _ SAct BTok BPayload RawTerm :=
    fix fun term =>
      let paramId := weaken nonLitIdentRef
      let arrRest : Hoas _ SAct BTok BPayload (List RawTerm) :=
        fix fun rest =>
          let tm := weaken term
          (t .rbrack $>> const% ([] : List RawTerm))
          <|> (t .comma *>> ((t .rbrack $>> const% ([] : List RawTerm))
                <|> (act% consTerm <$$> Hoas.seq tm rest)))
      let arrTail : Hoas _ SAct BTok BPayload RawTerm :=
        (t .rbrack $>> const% (RawTerm.array []))
        <|> (act% mkArrayTerm <$$> Hoas.seq term arrRest)
      let mapRest : Hoas _ SAct BTok BPayload (List (RawTerm × RawTerm)) :=
        fix fun rest =>
          let tm := weaken term
          (t .rbrace $>> const% ([] : List (RawTerm × RawTerm)))
          <|> (t .comma *>> ((t .rbrace $>> const% ([] : List (RawTerm × RawTerm)))
                <|> (act% consEntry <$$> Hoas.seq (Hoas.seq (tm <<* t .colon) tm) rest)))
      let setRest : Hoas _ SAct BTok BPayload (List RawTerm) :=
        fix fun rest =>
          let tm := weaken term
          (t .rbrace $>> const% ([] : List RawTerm))
          <|> (t .comma *>> ((t .rbrace $>> const% ([] : List RawTerm))
                <|> (act% consTerm <$$> Hoas.seq tm rest)))
      let braceAfterFirst : Hoas _ SAct BTok BPayload (RawTerm → RawTerm) :=
        (act% mkMapTail <$$> (t .colon *>> Hoas.seq term mapRest))
        <|> (act% mkSetTail <$$> setRest)
      let braceTail : Hoas _ SAct BTok BPayload RawTerm :=
        (t .rbrace $>> const% (RawTerm.map []))
        <|> (t .comma *>> t .rbrace $>> const% (RawTerm.set []))
        <|> (act% RawTerm.param <$$> (paramId <<* t .rbrace))
        <|> (act% applyTermTail <$$> Hoas.seq term braceAfterFirst)
      choice
        [ act% RawTerm.var <$$> t .var
        , act% RawTerm.str <$$> t .str
        , act% RawTerm.date <$$> t .date
        , act% mkPosInt <$$> t .nat
        , act% mkNegInt <$$> Hoas.seq (t .minus) (t .nat)
        , act% RawTerm.hex <$$> t .hexBytes
        , act% RawTerm.bool <$$> t .kwBool
        , t .kwNull $>> const% RawTerm.null
        , t .lbrack *>> arrTail
        , t .lbrace *>> braceTail
        ]
  share termG fun termRef =>
  let predArgsG : Hoas _ SAct BTok BPayload (Array RawTerm) :=
    between (t .lparen) (t .rparen)
      (foldL1 (act% pushTerm) (act% singletonTerm <$$> termRef) (t .comma *>> termRef))
  share predArgsG fun predArgsRef =>
  let scopeG : Hoas _ SAct BTok BPayload RawScope :=
    choice
      [ act% RawScope.kw <$$> t .ident
      , act% RawScope.pubKey <$$> t .pubKey
      , act% RawScope.param <$$> (t .lbrace *>> weaken (weaken nonLitIdentRef) <<* t .rbrace)
      ]
  share scopeG fun scopeRef =>
  let scopesG : Hoas _ SAct BTok BPayload (Array RawScope) :=
    foldL1 (act% pushScope) (act% singletonScope <$$> scopeRef) (t .comma *>> scopeRef)
  share scopesG fun scopesRef =>
  let exprG : Hoas _ SAct BTok BPayload RawExpr :=
    fix fun expr =>
      let termInExpr := weaken (weaken (weaken (weaken termRef)))
      let primary : Hoas _ SAct BTok BPayload RawExpr :=
        (act% RawExpr.parens <$$> between (t .lparen) (t .rparen) expr)
        <|> (act% RawExpr.term <$$> termInExpr)
      let closureG : Hoas _ SAct BTok BPayload (Array String × RawExpr) :=
        Hoas.seq
          (foldL1 (act% pushStr) (act% singletonStr <$$> t .var) (t .comma *>> t .var))
          (t .rarrow *>> expr)
      let optArg : Hoas _ SAct BTok BPayload (Option RawExpr) :=
        (t .rparen $>> const% (none : Option RawExpr))
        <|> (act% Option.some <$$> (expr <<* t .rparen))
      let methodCall : Hoas _ SAct BTok BPayload (RawExpr → RawExpr) :=
        (act% mkPostQuant <$$> Hoas.seq (t .kwQuant) (between (t .lparen) (t .rparen) closureG))
        <|> (act% mkPostMethod <$$> Hoas.seq (t .ident) (t .lparen *>> optArg))
      let postOp : Hoas _ SAct BTok BPayload (RawExpr → RawExpr) :=
        (t .dot *>> methodCall)
        <|> (act% mkPostIndex <$$> (t .lbrack *>> expr <<* t .rbrack))
      let preOp : Hoas _ SAct BTok BPayload (RawExpr → RawExpr) :=
        t .bang $>> const% RawExpr.not
      let levels : List (PrecLevel _ BTok BPayload RawExpr) :=
        [ { assoc := .left,     ops := [t .oror   $>> const% (mkBinOp OpBinary.lazyOr)] }
        , { assoc := .left,     ops := [t .andand $>> const% (mkBinOp OpBinary.lazyAnd)] }
        , { assoc := .nonAssoc, ops := [act% mkBinOp <$$> t .cmpOp] }
        , { assoc := .left,     ops := [t .caret  $>> const% (mkBinOp OpBinary.bitwiseXor)] }
        , { assoc := .left,     ops := [t .pipe   $>> const% (mkBinOp OpBinary.bitwiseOr)] }
        , { assoc := .left,     ops := [t .amp    $>> const% (mkBinOp OpBinary.bitwiseAnd)] }
        , { assoc := .left,     ops := [t .plus   $>> const% (mkBinOp OpBinary.add), t .minus $>> const% (mkBinOp OpBinary.sub)] }
        , { assoc := .left,     ops := [act% mkBinOp <$$> t .mulOp] }
        ]
      precedenceTable primary levels (prefixOp := some preOp) (postfixOp := some postOp)
  share exprG fun exprRef =>
  let bodyPredG : Hoas _ SAct BTok BPayload RawBodyItem :=
    act% RawBodyItem.pred <$$>
      (act% mkPred <$$>
        Hoas.seq (weaken (weaken (weaken (weaken (weaken nonLitIdentRef))))) (weaken (weaken (weaken predArgsRef))))
  let bodyItemG : Hoas _ SAct BTok BPayload RawBodyItem :=
    bodyPredG <|> (act% RawBodyItem.expr <$$> exprRef)
  share bodyItemG fun bodyItemRef =>
  let ruleBodyG : Hoas _ SAct BTok BPayload RawRuleBody :=
    act% mkRuleBody <$$>
      Hoas.seq
        (foldL1 (act% pushBodyItem) (act% singletonBodyItem <$$> bodyItemRef) (t .comma *>> bodyItemRef))
        ((t .kwTrusting *>> weaken (weaken scopesRef)) <|> eps (const% (#[] : Array RawScope)))
  share ruleBodyG fun bodyRef =>
  let queriesG : Hoas _ SAct BTok BPayload (Array RawRuleBody) :=
    foldL1 (act% pushBody) (act% singletonBody <$$> bodyRef) (t .kwOr *>> bodyRef)
  share queriesG fun queriesRef =>
  let predRuleTailG : Hoas _ SAct BTok BPayload (Array RawTerm × Option RawRuleBody) :=
    Hoas.seq
      (weaken (weaken (weaken (weaken (weaken (weaken predArgsRef))))))
      ((act% Option.some <$$> (t .larrow *>> weaken bodyRef)) <|> eps (const% (none : Option RawRuleBody)))
  share predRuleTailG fun predRuleTailRef =>
  let qRef := weaken queriesRef
  let nonStmtIdentG : Hoas _ SAct BTok BPayload String :=
    choice
      [ t .ident
      , act% quantKwName <$$> t .kwQuant
      , t .kwOr $>> const% "or"
      ]
  let subKwG : Hoas _ SAct BTok BPayload String :=
    t .ident <|> (act% quantKwName <$$> t .kwQuant)
  let nonTrustStmtG : Hoas _ SAct BTok BPayload RawStmt :=
    (act% mkKwStmt <$$>
      Hoas.seq (t .kwStmt)
        ((act% mkKwPredTail <$$> predRuleTailRef)
         <|> (act% mkKwQueryTail <$$> Hoas.seq subKwG qRef)))
    <|> (act% mkNamedPredRule <$$> Hoas.seq nonStmtIdentG predRuleTailRef)
  share nonTrustStmtG fun nonTrustStmtRef =>
  let stmtCoreG : Hoas _ SAct BTok BPayload RawStmt :=
    nonTrustStmtRef
    <|> (t .kwTrusting *>> (act% (mkPredRuleTail "trusting") <$$> weaken predRuleTailRef))
  share stmtCoreG fun stmtCoreRef =>
  let manyStmtsG : Hoas _ SAct BTok BPayload (Array RawStmt) :=
    manyFoldL (act% pushStmt) (const% (#[] : Array RawStmt)) (stmtCoreRef <<* t .semi)
  share manyStmtsG fun manyStmtsRef =>
  let scopesTop := weaken (weaken (weaken (weaken (weaken (weaken (weaken (weaken scopesRef)))))))
  let predTailTop := weaken (weaken (weaken predRuleTailRef))
  let nonTrustTop := weaken (weaken nonTrustStmtRef)
  let stmtCoreTop := weaken stmtCoreRef
  let progG : Hoas _ SAct BTok BPayload RawProgram :=
    (t .kwTrusting *>>
      ((act% mkProgWithScopes <$$> Hoas.seq (scopesTop <<* t .semi) manyStmtsRef)
       <|> (act% mkTrustingFirstProg <$$> Hoas.seq (predTailTop <<* t .semi) manyStmtsRef)))
    <|> (act% mkProgWithFirst <$$> Hoas.seq (nonTrustTop <<* t .semi) manyStmtsRef)
    <|> eps (const% (RawProgram.mk #[] #[]))
  let optSemi : Hoas _ SAct BTok BPayload Unit :=
    (t .semi $>> const% ()) <|> epsUnit
  let exprTop := weaken (weaken (weaken (weaken (weaken (weaken (weaken exprRef))))))
  let termTop := weaken (weaken (weaken (weaken (weaken (weaken (weaken (weaken (weaken (weaken (weaken termRef))))))))))
  choice
    [ t .modeStmt *>> (act% RawInput.singleStmt <$$> (stmtCoreTop <<* optSemi))
    , t .modeExpr *>> (act% RawInput.singleExpr <$$> exprTop)
    , t .modeTerm *>> (act% RawInput.singleTerm <$$> termTop)
    , act% RawInput.program <$$> progG
    ]

compile_parser parseRaw (biscuitLexer, biscuitGrammar)

end Raw

open Raw (StmtKw RawTerm RawExpr RawScope RawPred RawBodyItem RawRuleBody RawStmt RawProgram RawInput)

/-! ### Linear RC=1 Lowering, O(1) Symbol Interning, and Semantic Validation -/

/-- Precomputed symbol-index map for the standard Biscuit v2/v3 default symbol table. -/
private def defaultSymMap : Std.HashMap String UInt64 := Id.run do
  let mut m : Std.HashMap String UInt64 := Std.HashMap.emptyWithCapacity Biscuit.Format.defaultSymbols.size
  for h : i in [0 : Biscuit.Format.defaultSymbols.size] do
    let s := Biscuit.Format.defaultSymbols[i]
    if !m.contains s then
      m := m.insert s i.toUInt64
  return m

private def buildSymMap (st : SymbolTable) : Std.HashMap String UInt64 := Id.run do
  let mut m : Std.HashMap String UInt64 :=
    if st.defaultSymbols == Biscuit.Format.defaultSymbols then
      defaultSymMap
    else Id.run do
      let mut dm : Std.HashMap String UInt64 := Std.HashMap.emptyWithCapacity st.defaultSymbols.size
      for h : i in [0 : st.defaultSymbols.size] do
        let s := st.defaultSymbols[i]
        if !dm.contains s then
          dm := dm.insert s i.toUInt64
      return dm
  for h : i in [0 : st.symbols.size] do
    let s := st.symbols[i]
    if !m.contains s then
      m := m.insert s (Biscuit.Format.defaultSymbolOffset + i).toUInt64
  return m

private structure LowerState where
  symbols : SymbolTable
  symMap  : Std.HashMap String UInt64
  params  : Params := {}

private abbrev LowerM := EStateM ParseError LowerState

@[inline] private def fail {α : Type} (msg : String) (offset : Nat := 0) : LowerM α :=
  throw { offset := offset, message := msg }

/-- O(1) in-place symbol interning (linearly unpacks `LowerState` so `Array.push` and
    `Std.HashMap.insert` operate at RC=1 with zero copying). -/
@[inline] private def internSym (s : String) : LowerM UInt64 := fun st =>
  match st.symMap[s]? with
  | some idx => .ok idx st
  | none =>
      let ⟨⟨defSyms, userSyms, pks⟩, symMap, params⟩ := st
      let idx := (Biscuit.Format.defaultSymbolOffset + userSyms.size).toUInt64
      let userSyms' := userSyms.push s
      let symMap' := symMap.insert s idx
      .ok idx ⟨⟨defSyms, userSyms', pks⟩, symMap', params⟩

@[inline] private def internVar (s : String) : LowerM UInt32 := do
  return (← internSym s).toUInt32

private def internPk (pk : PublicKey) : LowerM Int64 := fun st =>
  let ⟨syms, symMap, params⟩ := st
  let (syms', idx) := syms.internPublicKey pk
  .ok (Int64.ofNat idx) ⟨syms', symMap, params⟩

private partial def hasHomogeneousSets : Term → Bool
  | .set elems =>
      match elems[0]? with
      | none => true
      | some first =>
          let tag := first.tagRank
          elems.all fun e => e.tagRank == tag && hasHomogeneousSets e
  | .array elems => elems.all hasHomogeneousSets
  | .map entries => entries.all fun (_, v) => hasHomogeneousSets v
  | _ => true

private partial def internParamValue (pv : ParamValue) : LowerM Term := do
  match pv with
  | .integer v => return .integer v
  | .string s => return .string (← internSym s)
  | .date ts => return .date ts
  | .bytes bs => return .bytes bs
  | .bool b => return .bool b
  | .null => return .null
  | .term t =>
      if let .error err := t.validate then
        fail s!"invalid term parameter: {repr err}"
      if !hasHomogeneousSets t then
        fail "set elements must have the same type"
      return t
  | .set elems =>
      let mut out : Array Term := #[]
      let mut expectedTag : Option Nat := none
      for e in elems do
        let t ← internParamValue e
        if !t.isConstant then fail "sets cannot contain variables"
        if t.isSet then fail "sets cannot contain nested sets"
        match expectedTag with
        | none => expectedTag := some t.tagRank
        | some tag => if t.tagRank != tag then fail "set elements must have the same type"
        if !out.contains t then out := out.push t
      return .set out
  | .array elems =>
      let mut out : Array Term := Array.mkEmpty elems.size
      for e in elems do
        let t ← internParamValue e
        if !t.isConstant then fail "arrays cannot contain variables"
        out := out.push t
      return .array out
  | .map entries =>
      let mut out : Array (MapKey × Term) := Array.mkEmpty entries.size
      for (k, v) in entries do
        let kt ← internParamValue k
        let mk ← match kt with
          | .integer i => pure (MapKey.integer i)
          | .string s => pure (MapKey.string s)
          | _ => fail "map keys must be strings or integers"
        if out.any (fun (existing, _) => existing == mk) then
          fail "duplicate key in map parameter"
        let vt ← internParamValue v
        if !vt.isConstant then fail "maps cannot contain variables"
        out := out.push (mk, vt)
      return .map out

@[inline] private def toMapKey (t : Term) : LowerM MapKey :=
  match t with
  | .integer i => return .integer i
  | .string s => return .string s
  | _ => fail "map keys must be strings or integers"

private partial def lowerTerm (allowVar : Bool) : RawTerm → LowerM Term
  | .var name => do
      if !allowVar then fail "variables are not allowed here"
      return .variable (← internVar name)
  | .str s => return .string (← internSym s)
  | .date res =>
      match res with
      | .ok ts => return .date ts
      | .error msg => fail msg
  | .posInt val =>
      if val > 9223372036854775807 then fail "integer literal out of Int64 range"
      else return .integer (Int64.ofUInt64 val)
  | .negInt minusEnd nat =>
      if nat.start != minusEnd then fail "unexpected '-'" (minusEnd.toNat - 1)
      else if nat.val > 9223372036854775808 then fail "integer literal out of Int64 range"
      else return .integer (Int64.ofUInt64 (0 - nat.val))
  | .hex res =>
      match res with
      | .ok bs => return .bytes bs
      | .error msg => fail msg
  | .bool b => return .bool b
  | .null => return .null
  | .param name => do
      let params := (← get).params.terms
      match params.find? (fun (k, _) => k == name) with
      | some (_, pv) =>
          let t ← internParamValue pv
          if !allowVar && !t.isConstant then fail "variables are not allowed here"
          return t
      | none => fail ("unbound parameter '{" ++ name ++ "}'")
  | .array elems => do
      let mut out : Array Term := #[]
      for e in elems do
        out := out.push (← lowerTerm false e)
      return .array out
  | .set elems => do
      match elems with
      | [] => return .set #[]
      | e0 :: rest =>
          let first ← lowerTerm false e0
          if first.isSet then fail "sets cannot contain nested sets"
          let firstTag := first.tagRank
          let mut out : Array Term := #[first]
          for e in rest do
            let elem ← lowerTerm false e
            if elem.isSet then fail "sets cannot contain nested sets"
            if elem.tagRank != firstTag then fail "set elements must have the same type"
            if !out.contains elem then out := out.push elem
          return .set out
  | .map entries => do
      let mut out : Array (MapKey × Term) := #[]
      for (k, v) in entries do
        let mk ← toMapKey (← lowerTerm false k)
        if out.any (fun (existing, _) => existing == mk) then
          fail "duplicate key in map literal"
        let vt ← lowerTerm false v
        out := out.push (mk, vt)
      return .map out

private def binaryMethodOp? : String → Option OpBinary
  | "starts_with"  => some .prefixOp
  | "ends_with"    => some .suffixOp
  | "contains"     => some .contains
  | "matches"      => some .regex
  | "intersection" => some .intersection
  | "union"        => some .union
  | "get"          => some .get
  | _              => none

@[inline] private def isCmpOp : OpBinary → Bool
  | .equal | .notEqual | .heterogeneousEqual | .heterogeneousNotEqual
  | .lessOrEqual | .greaterOrEqual | .lessThan | .greaterThan => true
  | _ => false

@[inline] private def isBareCmp : RawExpr → Bool
  | .bin op _ _ => isCmpOp op
  | _ => false

private partial def lowerExprInto (e : RawExpr) (out : Array Op) : LowerM (Array Op) := do
  match e with
  | .term t => return out.push (.value (← lowerTerm true t))
  | .parens inner =>
      let out1 ← lowerExprInto inner out
      return out1.push (.unary .parens)
  | .not inner =>
      let out1 ← lowerExprInto inner out
      return out1.push (.unary .negate)
  | .bin op lhs rhs =>
      if isCmpOp op && (isBareCmp lhs || isBareCmp rhs) then
        fail "comparison operators are not associative; use parentheses"
      match op with
      | .lazyOr =>
          let out1 ← lowerExprInto lhs out
          let rhsOps ← lowerExprInto rhs #[]
          return (out1.push (.closure #[] rhsOps)).push (.binary .lazyOr)
      | .lazyAnd =>
          let out1 ← lowerExprInto lhs out
          let rhsOps ← lowerExprInto rhs #[]
          return (out1.push (.closure #[] rhsOps)).push (.binary .lazyAnd)
      | _ =>
          let out1 ← lowerExprInto lhs out
          let out2 ← lowerExprInto rhs out1
          return out2.push (.binary op)
  | .index base idx =>
      let out1 ← lowerExprInto base out
      let out2 ← lowerExprInto idx out1
      return out2.push (.binary .get)
  | .methodAll base params body =>
      let out1 ← lowerExprInto base out
      let mut pIds : Array UInt32 := Array.mkEmpty params.size
      for p in params do
        pIds := pIds.push (← internVar p)
      let bodyOps ← lowerExprInto body #[]
      return (out1.push (.closure pIds bodyOps)).push (.binary .all)
  | .methodAny base params body =>
      let out1 ← lowerExprInto base out
      let mut pIds : Array UInt32 := Array.mkEmpty params.size
      for p in params do
        pIds := pIds.push (← internVar p)
      let bodyOps ← lowerExprInto body #[]
      return (out1.push (.closure pIds bodyOps)).push (.binary .any)
  | .method base mname arg? =>
      if mname == "try_or" then
        match arg? with
        | some fallback =>
            let baseOps ← lowerExprInto base #[]
            let out1 := out.push (.closure #[] baseOps)
            let out2 ← lowerExprInto fallback out1
            return out2.push (.binary .tryOr)
        | none => fail "method '.try_or' requires an argument"
      else if mname.startsWith "extern::" then
        let out1 ← lowerExprInto base out
        let fnName := (mname.drop 8).toString
        match fnName.toList with
        | c :: rest =>
            if !(c.isAlpha || c == '_') || rest.any (fun ch => !(ch.isAlphanum || ch == '_')) then
              fail s!"invalid extern method name '{fnName}'"
        | [] => fail "expected function name after 'extern::'"
        let sym ← internSym fnName
        match arg? with
        | none => return out1.push (.unary (.ffi sym))
        | some arg =>
            let out2 ← lowerExprInto arg out1
            return out2.push (.binary (.ffi sym))
      else
        let out1 ← lowerExprInto base out
        match mname, arg? with
        | "length", none => return out1.push (.unary .length)
        | "type", none => return out1.push (.unary .typeOf)
        | _, some arg =>
            match binaryMethodOp? mname with
            | some binOp =>
                let out2 ← lowerExprInto arg out1
                return out2.push (.binary binOp)
            | none => fail s!"unknown method '.{mname}'"
        | _, none =>
            fail s!"unknown method '.{mname}'"

private def parsePubKeyRaw (raw : String) : LowerM PublicKey := do
  let (alg, hexStr) ←
    if raw.startsWith "ed25519/" then pure (Algorithm.ed25519, (raw.drop 8).toString)
    else if raw.startsWith "secp256r1/" then pure (Algorithm.secp256r1, (raw.drop 10).toString)
    else if raw.startsWith "secp384r1/" then pure (Algorithm.secp384r1, (raw.drop 10).toString)
    else fail "expected public key prefix ('ed25519/', 'secp256r1/', or 'secp384r1/')"
  match decodeHex hexStr with
  | .ok bs =>
      if bs.isEmpty then fail "expected non-empty hexadecimal public key"
      return { algorithm := alg, bytes := bs }
  | .error msg => fail msg

private def lowerScope : RawScope → LowerM Scope
  | .kw "authority" => return .authority
  | .kw "previous"  => return .previous
  | .kw _           => fail "expected scope ('authority', 'previous', '<alg>/<hex>', or '{param}')"
  | .pubKey raw     => return .publicKey (← internPk (← parsePubKeyRaw raw))
  | .param name => do
      let pks := (← get).params.publicKeys
      match pks.find? (fun (k, _) => k == name) with
      | some (_, pk) => return .publicKey (← internPk pk)
      | none => fail ("unbound public key parameter '{" ++ name ++ "}'")

private def lowerScopes (raw : Array RawScope) : LowerM (Array Scope) := do
  let mut out : Array Scope := Array.mkEmpty raw.size
  for s in raw do
    out := out.push (← lowerScope s)
  return out

private def lowerPred (allowVar : Bool) (p : RawPred) : LowerM Predicate := do
  let sym ← internSym p.name
  let mut terms : Array Term := Array.mkEmpty p.terms.size
  for t in p.terms do
    terms := terms.push (← lowerTerm allowVar t)
  return { name := sym, terms := terms }

private def lowerRuleBody (rb : RawRuleBody) : LowerM (Array Predicate × Array Expression × Array Scope) := do
  let mut preds : Array Predicate := #[]
  let mut exprs : Array Expression := #[]
  for item in rb.items do
    match item with
    | .pred p => preds := preds.push (← lowerPred true p)
    | .expr e => exprs := exprs.push { ops := ← lowerExprInto e #[] }
  let scopes ← lowerScopes rb.scopes
  return (preds, exprs, scopes)

private def lowerQueries (raw : Array RawRuleBody) : LowerM (Array Rule) := do
  let querySym ← internSym "query"
  let mut out : Array Rule := Array.mkEmpty raw.size
  for rb in raw do
    let (b, e, s) ← lowerRuleBody rb
    out := out.push { head := { name := querySym, terms := #[] }, body := b, expressions := e, scopes := s }
  return out

private def lowerCheckClause (kw : StmtKw) (sub : String) (qs : Array RawRuleBody) : LowerM Check := do
  let kind ← match kw, sub with
    | .check, "if"  => pure CheckKind.one
    | .check, "all" => pure CheckKind.all
    | .check, _     => fail "expected 'if' or 'all' after 'check'"
    | .reject, "if" => pure CheckKind.reject
    | .reject, _    => fail "expected 'if' after 'reject'"
    | _, _          => fail "expected 'check if', 'check all', or 'reject if'"
  return { queries := ← lowerQueries qs, kind := kind }

private def lowerPolicyClause (kw : StmtKw) (sub : String) (qs : Array RawRuleBody) : LowerM Policy := do
  let kind ← match kw, sub with
    | .allow, "if" => pure PolicyKind.allow
    | .deny, "if"  => pure PolicyKind.deny
    | .allow, _ | .deny, _ => fail "expected 'if' in policy"
    | _, _         => fail "expected 'allow if' or 'deny if'"
  return { queries := ← lowerQueries qs, kind := kind }

private def lowerProgram (allowPolicies : Bool) (prog : RawProgram) :
    LowerM (Array Scope × Array Fact × Array Rule × Array Check × Array Policy) := do
  let scopes ← lowerScopes prog.scopes
  let mut facts : Array Fact := #[]
  let mut rules : Array Rule := #[]
  let mut checks : Array Check := #[]
  let mut policies : Array Policy := #[]
  for stmt in prog.stmts do
    match stmt with
    | .factOrRule head none =>
        let pred ← lowerPred true head
        if pred.terms.any (fun t => !t.isConstant) then
          fail "facts cannot contain variables"
        facts := facts.push { predicate := pred }
    | .factOrRule head (some rb) =>
        let pred ← lowerPred true head
        let (body, exprs, rScopes) ← lowerRuleBody rb
        rules := rules.push { head := pred, body := body, expressions := exprs, scopes := rScopes }
    | .kwClause .check sub qs | .kwClause .reject sub qs =>
        let kw := match stmt with | .kwClause k _ _ => k | _ => .check
        checks := checks.push (← lowerCheckClause kw sub qs)
    | .kwClause .allow sub qs | .kwClause .deny sub qs =>
        if !allowPolicies then
          fail "allow/deny policies are only permitted in authorizers, not blocks"
        let kw := match stmt with | .kwClause k _ _ => k | _ => .allow
        policies := policies.push (← lowerPolicyClause kw sub qs)
  return (scopes, facts, rules, checks, policies)

/-! ### Public Parser Entry Points -/

private def runLower {α : Type} (st : SymbolTable) (params : Params) (m : LowerM α) :
    Except ParseError (α × SymbolTable) :=
  match m { symbols := st, symMap := buildSymMap st, params := params } with
  | .ok val finalSt => .ok (val, finalSt.symbols)
  | .error e _ => .error e

private def prefixTag (tag : UInt8) (input : String) : ByteArray :=
  let src := input.toUTF8
  let out := ByteArray.emptyWithCapacity (src.size + 1)
  (out.push tag) ++ src

private def parseWithTag {α : Type} (tag : UInt8) (input : String)
    (st : SymbolTable) (params : Params) (k : RawInput → LowerM α) :
    Except ParseError (α × SymbolTable) := do
  let bs := prefixTag tag input
  let raw ← match Raw.parseRaw bs with
    | .ok v => .ok v
    | .error e => .error { offset := e.offset - 1, message := s!"unexpected {e.found}" }
  runLower st params (k raw)

/-- Parse a complete Biscuit block source (optional `trusting ...;`, facts, rules, checks). -/
def parseBlock (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError ParsedBlock := do
  let bs := input.toUTF8
  let raw ← match Raw.parseRaw bs with
    | .ok (.program p) => .ok p
    | .ok _ => .error { offset := 0, message := "unexpected control byte" }
    | .error e => .error { offset := e.offset, message := s!"unexpected {e.found}" }
  let ((scopes, facts, rules, checks, _), syms) ←
    runLower st params (lowerProgram (allowPolicies := false) raw)
  return { symbols := syms, scopes := scopes, facts := facts, rules := rules, checks := checks }

/-- Parse a complete Biscuit authorizer source (optional `trusting ...;`, facts, rules, checks, policies). -/
def parseAuthorizer (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError ParsedAuthorizer := do
  let bs := input.toUTF8
  let raw ← match Raw.parseRaw bs with
    | .ok (.program p) => .ok p
    | .ok _ => .error { offset := 0, message := "unexpected control byte" }
    | .error e => .error { offset := e.offset, message := s!"unexpected {e.found}" }
  let ((scopes, facts, rules, checks, policies), syms) ←
    runLower st params (lowerProgram (allowPolicies := true) raw)
  return {
    symbols := syms
    scopes := scopes
    facts := facts
    rules := rules
    checks := checks
    policies := policies
  }

/-- Parse a single ground fact (trailing `;` optional). -/
def parseFact (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Fact × SymbolTable) :=
  parseWithTag 0x01 input st params fun
    | .singleStmt (.factOrRule head none) => do
        return { predicate := ← lowerPred false head }
    | _ => fail "expected fact"

/-- Parse a single Datalog rule (trailing `;` optional). -/
def parseRule (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Rule × SymbolTable) :=
  parseWithTag 0x01 input st params fun
    | .singleStmt (.factOrRule head (some rb)) => do
        let pred ← lowerPred true head
        let (body, exprs, scopes) ← lowerRuleBody rb
        return { head := pred, body := body, expressions := exprs, scopes := scopes }
    | _ => fail "expected rule"

/-- Parse a single check (`check if`, `check all`, or `reject if`; trailing `;` optional). -/
def parseCheck (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Check × SymbolTable) :=
  parseWithTag 0x01 input st params fun
    | .singleStmt (.kwClause kw sub qs) => lowerCheckClause kw sub qs
    | _ => fail "expected 'check if', 'check all', or 'reject if'"

/-- Parse a single authorizer policy (`allow if` or `deny if`; trailing `;` optional). -/
def parsePolicy (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Policy × SymbolTable) :=
  parseWithTag 0x01 input st params fun
    | .singleStmt (.kwClause kw sub qs) => lowerPolicyClause kw sub qs
    | _ => fail "expected 'allow if' or 'deny if'"

/-- Parse a single expression into reverse-Polish `Expression` opcodes. -/
def parseExpression (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Expression × SymbolTable) :=
  parseWithTag 0x02 input st params fun
    | .singleExpr e => do
        return { ops := ← lowerExprInto e #[] }
    | _ => fail "expected expression"

/-- Parse a single Datalog term. -/
def parseTerm (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Term × SymbolTable) :=
  parseWithTag 0x03 input st params fun
    | .singleTerm t => lowerTerm true t
    | _ => fail "expected term"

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
