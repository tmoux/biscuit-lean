import Biscuit.Datalog.Ast
import Biscuit.Format.SymbolTable
import Lasp.Codegen

/-! Eclipse Biscuit v3.3 Datalog text-format parser (backed by a `lasp`-compiled
    fused DFA lexer) and canonical pretty-printer. -/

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

private def hexVal? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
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

/-- Decode an even-length hexadecimal string into a `ByteArray`. -/
def decodeHex (s : String) : Except String ByteArray := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then
    throw "hex literal must have an even number of digits"
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  let mut i := 0
  while i + 1 < cs.size do
    match hexVal? cs[i]!, hexVal? cs[i + 1]! with
    | some hi, some lo => out := out.push ((hi <<< 4) ||| lo)
    | _, _ => throw "invalid hexadecimal digit"
    i := i + 2
  return out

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

private def parseDateString (raw : String) : Except String UInt64 := do
  let cs := raw.toList.toArray
  let readNat (start count : Nat) : Nat := Id.run do
    let mut acc := 0
    for k in [:count] do
      acc := acc * 10 + (cs[start + k]!.toNat - '0'.toNat)
    return acc
  let mut yEnd := 0
  while yEnd < cs.size && cs[yEnd]!.isDigit do yEnd := yEnd + 1
  let year := readNat 0 yEnd
  let month := readNat (yEnd + 1) 2
  let day := readNat (yEnd + 4) 2
  let hour := readNat (yEnd + 7) 2
  let minute := readNat (yEnd + 10) 2
  let second := readNat (yEnd + 13) 2
  let mut idx := yEnd + 15
  if idx < cs.size && cs[idx]! == '.' then
    idx := idx + 1
    while idx < cs.size && cs[idx]!.isDigit do idx := idx + 1
  let tzOffsetSecs : Int ←
    match cs[idx]? with
    | some 'Z' | some 'z' => pure 0
    | some '+' =>
        let oh := readNat (idx + 1) 2
        let om := readNat (idx + 4) 2
        if oh > 23 || om > 59 then throw "invalid timezone offset in date literal"
        pure ((oh * 3600 + om * 60 : Nat) : Int)
    | some '-' =>
        let oh := readNat (idx + 1) 2
        let om := readNat (idx + 4) 2
        if oh > 23 || om > 59 then throw "invalid timezone offset in date literal"
        pure (-((oh * 3600 + om * 60 : Nat) : Int))
    | _ => throw "expected 'Z' or timezone offset in date literal"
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

private def parseInt64Digits (neg : Bool) (digits : String) : Except String Int64 := do
  let mut acc : Nat := 0
  for c in digits.toList do
    acc := acc * 10 + (c.toNat - '0'.toNat)
  if neg then
    if acc > 9223372036854775808 then throw "integer literal out of Int64 range"
    return Int64.ofInt (-(acc : Int))
  else
    if acc > 9223372036854775807 then throw "integer literal out of Int64 range"
    return Int64.ofNat acc

/-! ### `lasp`-Compiled Fused DFA Lexer -/

namespace Lex

/-- Lexical token kinds for Eclipse Biscuit v3.3 Datalog. -/
inductive TokKind where
  | lparen | rparen | lbrack | rbrack | lbrace | rbrace
  | comma | colon | semi | dot | larrow | rarrow
  | bang | oror | andand | eq | ne | heq | hne | le | ge | lt | gt
  | caret | pipe | amp | plus | minus | mul | div
  | str (val : String)
  | date (raw : String)
  | nat (digits : String)
  | hexBytes (raw : String)
  | pubKey (raw : String)
  | var (name : String)
  | ident (name : String)
  deriving Repr, BEq, Inhabited

/-- Token paired with its byte offset in the input buffer. -/
structure SpanTok where
  offset : Nat
  kind   : TokKind
  deriving Repr, BEq, Inhabited

inductive OneTok where | tok deriving DecidableEq, Repr

instance : TokenName OneTok where
  tokenName | .tok => "token"

def OnePayload : OneTok → Type
  | .tok => SpanTok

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

@[inline] def mkConstTok (k : TokKind) (s : Lasp.Runtime.ByteSpan) : SpanTok := ⟨s.start.toNat, k⟩
@[inline] def mkStrTok (s : Lasp.Runtime.ByteSpan) : SpanTok := ⟨s.start.toNat, .str (decodeStringSpan s)⟩
@[inline] def mkDateTok (s : Lasp.Runtime.ByteSpan) : SpanTok := ⟨s.start.toNat, .date s.toStringUnchecked⟩
@[inline] def mkNatTok (s : Lasp.Runtime.ByteSpan) : SpanTok := ⟨s.start.toNat, .nat s.toStringUnchecked⟩
@[inline] def mkHexTok (s : Lasp.Runtime.ByteSpan) : SpanTok := ⟨s.start.toNat, .hexBytes (s.toSubStringUnchecked 4 0)⟩
@[inline] def mkPkTok (s : Lasp.Runtime.ByteSpan) : SpanTok := ⟨s.start.toNat, .pubKey s.toStringUnchecked⟩
@[inline] def mkVarTok (s : Lasp.Runtime.ByteSpan) : SpanTok := ⟨s.start.toNat, .var (s.toSubStringUnchecked 1 0)⟩
@[inline] def mkIdentTok (s : Lasp.Runtime.ByteSpan) : SpanTok := ⟨s.start.toNat, .ident s.toStringUnchecked⟩
@[inline] def pushTok (p : Array SpanTok × SpanTok) : Array SpanTok := p.1.push p.2

/-- Declarative `lasp` lexer for Eclipse Biscuit v3.3 Datalog (whitespace, `//` and `/* */`
    comments, RFC 3629 UTF-8 strings & identifiers, RFC 3339 dates, `hex:`, public keys,
    `$var`, and all v3.3 operators). -/
def biscuitLexer : StagedLexer ByteArray OneTok OnePayload :=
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
  let eC (r : Regex) (f : SAct Lasp.Runtime.ByteSpan SpanTok) :
      LexRule SAct ByteArray OneTok OnePayload :=
    r ==> emitWithSpan (Payload := OnePayload) OneTok.tok f
  [ plus space   ==> skip
  , lineComment  ==> skip
  , blockComment ==> skip
  , eC (char '(')     (act% (mkConstTok TokKind.lparen))
  , eC (char ')')     (act% (mkConstTok TokKind.rparen))
  , eC (char '[')     (act% (mkConstTok TokKind.lbrack))
  , eC (char ']')     (act% (mkConstTok TokKind.rbrack))
  , eC (char '{')     (act% (mkConstTok TokKind.lbrace))
  , eC (char '}')     (act% (mkConstTok TokKind.rbrace))
  , eC (char ',')     (act% (mkConstTok TokKind.comma))
  , eC (char ':')     (act% (mkConstTok TokKind.colon))
  , eC (char ';')     (act% (mkConstTok TokKind.semi))
  , eC (char '.')     (act% (mkConstTok TokKind.dot))
  , eC (string "<-")  (act% (mkConstTok TokKind.larrow))
  , eC (string "->")  (act% (mkConstTok TokKind.rarrow))
  , eC (string "===") (act% (mkConstTok TokKind.eq))
  , eC (string "!==") (act% (mkConstTok TokKind.ne))
  , eC (string "==")  (act% (mkConstTok TokKind.heq))
  , eC (string "!=")  (act% (mkConstTok TokKind.hne))
  , eC (string "<=")  (act% (mkConstTok TokKind.le))
  , eC (string ">=")  (act% (mkConstTok TokKind.ge))
  , eC (char '<')     (act% (mkConstTok TokKind.lt))
  , eC (char '>')     (act% (mkConstTok TokKind.gt))
  , eC (string "||")  (act% (mkConstTok TokKind.oror))
  , eC (string "&&")  (act% (mkConstTok TokKind.andand))
  , eC (char '!')     (act% (mkConstTok TokKind.bang))
  , eC (char '^')     (act% (mkConstTok TokKind.caret))
  , eC (char '|')     (act% (mkConstTok TokKind.pipe))
  , eC (char '&')     (act% (mkConstTok TokKind.amp))
  , eC (char '+')     (act% (mkConstTok TokKind.plus))
  , eC (char '-')     (act% (mkConstTok TokKind.minus))
  , eC (char '*')     (act% (mkConstTok TokKind.mul))
  , eC (char '/')     (act% (mkConstTok TokKind.div))
  , eC strLit         (act% mkStrTok)
  , eC dateLit        (act% mkDateTok)
  , eC (plus digit)   (act% mkNatTok)
  , eC hexR           (act% mkHexTok)
  , eC pkR            (act% mkPkTok)
  , eC varR           (act% mkVarTok)
  , eC identR         (act% mkIdentTok)
  ]

def biscuitTokGrammar : StagedGrammar OneTok OnePayload (Array SpanTok) :=
  manyFoldL (act% pushTok) (const% (#[] : Array SpanTok)) (tok OneTok.tok)

compile_parser tokenizeBiscuit (biscuitLexer, biscuitTokGrammar)

end Lex

open Lex (TokKind SpanTok)

/-! ### LL(1) Token Parser State & Helpers -/

private structure PState where
  tokens  : Array SpanTok
  pos     : Nat := 0
  eofOff  : Nat := 0
  symbols : SymbolTable
  params  : Params := {}

private abbrev ParserM := StateT PState (Except ParseError)

private def curOffset : ParserM Nat := do
  let st ← get
  match st.tokens[st.pos]? with
  | some tok => return tok.offset
  | none => return st.eofOff

private def fail {α : Type} (msg : String) : ParserM α := do
  throw { offset := ← curOffset, message := msg }

private def peekAt? (delta : Nat := 0) : ParserM (Option SpanTok) := do
  let st ← get
  return st.tokens[st.pos + delta]?

private def peekKind? (delta : Nat := 0) : ParserM (Option TokKind) := do
  return (← peekAt? delta).map (·.kind)

private def advance : ParserM Unit :=
  modify fun st => { st with pos := st.pos + 1 }

private def isEof : ParserM Bool := do
  let st ← get
  return st.pos ≥ st.tokens.size

private def expectKind (k : TokKind) (label : String) : ParserM Unit := do
  match ← peekKind? 0 with
  | some got =>
      if got == k then advance
      else fail s!"expected {label}"
  | none => fail s!"expected {label}, got end of input"

private def tryKind (k : TokKind) : ParserM Bool := do
  if (← peekKind? 0) == some k then
    advance
    return true
  return false

private def tryKeyword (kw : String) : ParserM Bool := do
  if (← peekKind? 0) == some (.ident kw) then
    advance
    return true
  return false

/-- Match keyword `kw` provided the next token is not `(` (allowing predicates named `kw(...)`). -/
private def tryKeywordNotCall (kw : String) : ParserM Bool := do
  if (← peekKind? 0) == some (.ident kw) && (← peekKind? 1) != some .lparen then
    advance
    return true
  return false

private def internSym (s : String) : ParserM UInt64 := do
  let st ← get
  let (syms', idx) := st.symbols.intern s
  set { st with symbols := syms' }
  return idx

private def internVar (s : String) : ParserM UInt32 := do
  return (← internSym s).toUInt32

private def internPk (pk : PublicKey) : ParserM Int64 := do
  let st ← get
  let (syms', idx) := st.symbols.internPublicKey pk
  set { st with symbols := syms' }
  return Int64.ofNat idx

private def parseIdentTok : ParserM String := do
  match ← peekKind? 0 with
  | some (.ident s) => advance; return s
  | some _ => fail "expected identifier"
  | none => fail "expected identifier, got end of input"

private def parseVarTok : ParserM UInt32 := do
  match ← peekKind? 0 with
  | some (.var s) => advance; internVar s
  | some _ => fail "expected variable '$...'"
  | none => fail "expected variable, got end of input"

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

private partial def internParamValue (pv : ParamValue) : ParserM Term := do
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

/-! ### Term Parser -/

private def toMapKey (t : Term) : ParserM MapKey :=
  match t with
  | .integer i => return .integer i
  | .string s => return .string s
  | _ => fail "map keys must be strings or integers"

private partial def parseTermM (allowVar : Bool := true) : ParserM Term := do
  match ← peekAt? 0 with
  | some ⟨_, .var name⟩ =>
      if !allowVar then fail "variables are not allowed here"
      advance
      return .variable (← internVar name)
  | some ⟨_, .str s⟩ =>
      advance
      return .string (← internSym s)
  | some ⟨_, .date raw⟩ =>
      advance
      match parseDateString raw with
      | .ok ts => return .date ts
      | .error msg => fail msg
  | some ⟨_, .nat digits⟩ =>
      advance
      match parseInt64Digits false digits with
      | .ok v => return .integer v
      | .error msg => fail msg
  | some ⟨mOff, .minus⟩ =>
      match ← peekAt? 1 with
      | some ⟨nOff, .nat digits⟩ =>
          if nOff != mOff + 1 then fail "unexpected '-'"
          advance; advance
          match parseInt64Digits true digits with
          | .ok v => return .integer v
          | .error msg => fail msg
      | _ => fail "unexpected '-'"
  | some ⟨_, .hexBytes raw⟩ =>
      advance
      match decodeHex raw with
      | .ok bs => return .bytes bs
      | .error msg => fail msg
  | some ⟨_, .ident "true"⟩  => advance; return .bool true
  | some ⟨_, .ident "false"⟩ => advance; return .bool false
  | some ⟨_, .ident "null"⟩  => advance; return .null
  | some ⟨_, .lbrack⟩ =>
      advance
      let mut elems : Array Term := #[]
      if ← tryKind .rbrack then return .array elems
      while true do
        elems := elems.push (← parseTermM false)
        if ← tryKind .comma then
          if ← tryKind .rbrack then break
        else
          expectKind .rbrack "']'"
          break
      return .array elems
  | some ⟨_, .lbrace⟩ =>
      advance
      -- Empty map `{}`
      if ← tryKind .rbrace then return .map #[]
      -- Empty set `{,}`
      if ← tryKind .comma then
        expectKind .rbrace "'}'"
        return .set #[]
      -- Template parameter `{param}` (bare non-literal identifier followed by `}`)
      match ← peekKind? 0, ← peekKind? 1 with
      | some (.ident name), some .rbrace =>
          if name != "true" && name != "false" && name != "null" then
            advance; advance
            let st ← get
            match st.params.terms.find? (fun (k, _) => k == name) with
            | some (_, pv) =>
                let t ← internParamValue pv
                if !allowVar && !t.isConstant then fail "variables are not allowed here"
                return t
            | none => fail ("unbound parameter '{" ++ name ++ "}'")
      | _, _ => pure ()
      -- Non-empty map or set (collections cannot contain variables)
      let first ← parseTermM false
      if ← tryKind .colon then
        let mk0 ← toMapKey first
        let v0 ← parseTermM false
        let mut entries : Array (MapKey × Term) := #[(mk0, v0)]
        while ← tryKind .comma do
          if (← peekKind? 0) == some .rbrace then break
          let mk ← toMapKey (← parseTermM false)
          if entries.any (fun (k, _) => k == mk) then fail "duplicate key in map literal"
          expectKind .colon "':'"
          let v ← parseTermM false
          entries := entries.push (mk, v)
        expectKind .rbrace "'}'"
        return .map entries
      else
        if first.isSet then fail "sets cannot contain nested sets"
        let firstTag := first.tagRank
        let mut elems : Array Term := #[first]
        while ← tryKind .comma do
          if (← peekKind? 0) == some .rbrace then break
          let elem ← parseTermM false
          if elem.isSet then fail "sets cannot contain nested sets"
          if elem.tagRank != firstTag then fail "set elements must have the same type"
          if !elems.contains elem then elems := elems.push elem
        expectKind .rbrace "'}'"
        return .set elems
  | some _ => fail "unexpected token while parsing term"
  | none => fail "unexpected end of input while parsing term"

/-! ### Expression Parser (Compiles to Reverse-Polish `Array Op`) -/

private def binaryMethodOp? : String → Option OpBinary
  | "starts_with"  => some .prefixOp
  | "ends_with"    => some .suffixOp
  | "contains"     => some .contains
  | "matches"      => some .regex
  | "intersection" => some .intersection
  | "union"        => some .union
  | "get"          => some .get
  | _              => none

private def tryCmpOp : ParserM (Option OpBinary) := do
  let op? : Option OpBinary := match ← peekKind? 0 with
    | some .eq  => some .equal
    | some .ne  => some .notEqual
    | some .heq => some .heterogeneousEqual
    | some .hne => some .heterogeneousNotEqual
    | some .le  => some .lessOrEqual
    | some .ge  => some .greaterOrEqual
    | some .lt  => some .lessThan
    | some .gt  => some .greaterThan
    | _ => none
  if op?.isSome then advance
  return op?

mutual

private partial def parseExpr : ParserM (Array Op) := parseOr

private partial def parseOr : ParserM (Array Op) := do
  let mut lhs ← parseAnd
  while ← tryKind .oror do
    let rhs ← parseAnd
    lhs := lhs ++ #[Op.closure #[] rhs, Op.binary .lazyOr]
  return lhs

private partial def parseAnd : ParserM (Array Op) := do
  let mut lhs ← parseCmp
  while ← tryKind .andand do
    let rhs ← parseCmp
    lhs := lhs ++ #[Op.closure #[] rhs, Op.binary .lazyAnd]
  return lhs

private partial def parseCmp : ParserM (Array Op) := do
  let lhs ← parseBitXor
  match ← tryCmpOp with
  | none => return lhs
  | some op =>
      let rhs ← parseBitXor
      let saved ← get
      if (← tryCmpOp).isSome then
        set saved
        fail "comparison operators are not associative; use parentheses"
      return lhs ++ rhs ++ #[Op.binary op]

private partial def parseBitXor : ParserM (Array Op) := do
  let mut lhs ← parseBitOr
  while ← tryKind .caret do
    lhs := lhs ++ (← parseBitOr) ++ #[Op.binary .bitwiseXor]
  return lhs

private partial def parseBitOr : ParserM (Array Op) := do
  let mut lhs ← parseBitAnd
  while ← tryKind .pipe do
    lhs := lhs ++ (← parseBitAnd) ++ #[Op.binary .bitwiseOr]
  return lhs

private partial def parseBitAnd : ParserM (Array Op) := do
  let mut lhs ← parseAdd
  while ← tryKind .amp do
    lhs := lhs ++ (← parseAdd) ++ #[Op.binary .bitwiseAnd]
  return lhs

private partial def parseAdd : ParserM (Array Op) := do
  let mut lhs ← parseMul
  while true do
    if ← tryKind .plus then
      lhs := lhs ++ (← parseMul) ++ #[Op.binary .add]
    else if ← tryKind .minus then
      lhs := lhs ++ (← parseMul) ++ #[Op.binary .sub]
    else break
  return lhs

private partial def parseMul : ParserM (Array Op) := do
  let mut lhs ← parseUnary
  while true do
    if ← tryKind .mul then
      lhs := lhs ++ (← parseUnary) ++ #[Op.binary .mul]
    else if ← tryKind .div then
      lhs := lhs ++ (← parseUnary) ++ #[Op.binary .div]
    else break
  return lhs

private partial def parseUnary : ParserM (Array Op) := do
  if ← tryKind .bang then
    return (← parseUnary).push (.unary .negate)
  parsePostfix

private partial def parseClosure : ParserM (Array UInt32 × Array Op) := do
  let mut params : Array UInt32 := #[← parseVarTok]
  while ← tryKind .comma do
    params := params.push (← parseVarTok)
  expectKind .rarrow "'->'"
  return (params, ← parseExpr)

private partial def parsePostfix : ParserM (Array Op) := do
  let mut acc ← parsePrimary
  while true do
    if ← tryKind .dot then
      let mname ← parseIdentTok
      expectKind .lparen "'('"
      if mname.startsWith "extern::" then
        let fnName := (mname.drop 8).toString
        match fnName.toList with
        | c :: rest =>
            if !(c.isAlpha || c == '_') || rest.any (fun ch => !(ch.isAlphanum || ch == '_')) then
              fail s!"invalid extern method name '{fnName}'"
        | [] => fail "expected function name after 'extern::'"
        let sym ← internSym fnName
        if ← tryKind .rparen then
          acc := acc.push (.unary (.ffi sym))
        else
          let arg ← parseExpr
          expectKind .rparen "')'"
          acc := acc ++ arg ++ #[.binary (.ffi sym)]
      else
        match mname with
        | "length" =>
            expectKind .rparen "')'"
            acc := acc.push (.unary .length)
        | "type" =>
            expectKind .rparen "')'"
            acc := acc.push (.unary .typeOf)
        | "try_or" =>
            let fallback ← parseExpr
            expectKind .rparen "')'"
            acc := #[Op.closure #[] acc] ++ fallback ++ #[.binary .tryOr]
        | "all" =>
            let (params, body) ← parseClosure
            expectKind .rparen "')'"
            acc := acc ++ #[Op.closure params body, .binary .all]
        | "any" =>
            let (params, body) ← parseClosure
            expectKind .rparen "')'"
            acc := acc ++ #[Op.closure params body, .binary .any]
        | _ =>
            match binaryMethodOp? mname with
            | some binOp =>
                let arg ← parseExpr
                expectKind .rparen "')'"
                acc := acc ++ arg ++ #[.binary binOp]
            | none => fail s!"unknown method '.{mname}'"
    else if ← tryKind .lbrack then
      let idx ← parseExpr
      expectKind .rbrack "']'"
      acc := acc ++ idx ++ #[.binary .get]
    else break
  return acc

private partial def parsePrimary : ParserM (Array Op) := do
  if ← tryKind .lparen then
    let inner ← parseExpr
    expectKind .rparen "')'"
    return inner.push (.unary .parens)
  return #[.value (← parseTermM true)]

end

/-! ### Predicates, Scopes, Rules, Checks, and Policies -/

private def parsePubKeyRaw (raw : String) : ParserM PublicKey := do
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

private def parseScope : ParserM Scope := do
  match ← peekKind? 0 with
  | some (.ident "authority") => advance; return .authority
  | some (.ident "previous")  => advance; return .previous
  | some (.pubKey raw) =>
      advance
      return .publicKey (← internPk (← parsePubKeyRaw raw))
  | some .lbrace =>
      advance
      let name ← parseIdentTok
      expectKind .rbrace "'}'"
      let st ← get
      match st.params.publicKeys.find? (fun (k, _) => k == name) with
      | some (_, pk) => return .publicKey (← internPk pk)
      | none => fail ("unbound public key parameter '{" ++ name ++ "}'")
  | _ => fail "expected scope ('authority', 'previous', '<alg>/<hex>', or '{param}')"

private def parseScopes : ParserM (Array Scope) := do
  let mut scopes : Array Scope := #[← parseScope]
  while ← tryKind .comma do
    scopes := scopes.push (← parseScope)
  return scopes

private def parsePredicate (allowVar : Bool := true) : ParserM Predicate := do
  let name ← parseIdentTok
  let sym ← internSym name
  expectKind .lparen "'('"
  if (← peekKind? 0) == some .rparen then
    fail s!"predicate '{name}' must have at least one term"
  let mut terms : Array Term := #[← parseTermM allowVar]
  while ← tryKind .comma do
    terms := terms.push (← parseTermM allowVar)
  expectKind .rparen "')'"
  return { name := sym, terms := terms }

private def looksLikePredicate : ParserM Bool := do
  match ← peekKind? 0, ← peekKind? 1 with
  | some (.ident _), some .lparen => return true
  | _, _ => return false

private def parseRuleBody : ParserM (Array Predicate × Array Expression × Array Scope) := do
  let mut preds : Array Predicate := #[]
  let mut exprs : Array Expression := #[]
  while true do
    if ← looksLikePredicate then
      preds := preds.push (← parsePredicate true)
    else
      exprs := exprs.push { ops := ← parseExpr }
    if !(← tryKind .comma) then break
  let scopes ←
    if ← tryKeywordNotCall "trusting" then parseScopes
    else pure #[]
  return (preds, exprs, scopes)

private def parseQueries : ParserM (Array Rule) := do
  let querySym ← internSym "query"
  let mkQuery (b : Array Predicate) (e : Array Expression) (s : Array Scope) : Rule :=
    { head := { name := querySym, terms := #[] }, body := b, expressions := e, scopes := s }
  let (b0, e0, s0) ← parseRuleBody
  let mut queries : Array Rule := #[mkQuery b0 e0 s0]
  while ← tryKeywordNotCall "or" do
    let (bi, ei, si) ← parseRuleBody
    queries := queries.push (mkQuery bi ei si)
  return queries

private def parseCheckInner : ParserM Check := do
  if ← tryKeywordNotCall "check" then
    let kind ←
      if ← tryKeyword "if" then pure CheckKind.one
      else if ← tryKeyword "all" then pure CheckKind.all
      else fail "expected 'if' or 'all' after 'check'"
    return { queries := ← parseQueries, kind := kind }
  else if ← tryKeywordNotCall "reject" then
    if !(← tryKeyword "if") then fail "expected 'if' after 'reject'"
    return { queries := ← parseQueries, kind := .reject }
  else
    fail "expected 'check if', 'check all', or 'reject if'"

private def parsePolicyInner : ParserM Policy := do
  let kind ←
    if ← tryKeywordNotCall "allow" then pure PolicyKind.allow
    else if ← tryKeywordNotCall "deny" then pure PolicyKind.deny
    else fail "expected 'allow if' or 'deny if'"
  if !(← tryKeyword "if") then fail "expected 'if' in policy"
  return { queries := ← parseQueries, kind := kind }

private def parseRuleInner : ParserM Rule := do
  let head ← parsePredicate true
  expectKind .larrow "'<-'"
  let (body, exprs, scopes) ← parseRuleBody
  return { head := head, body := body, expressions := exprs, scopes := scopes }

private def expectEof (allowTrailingSemi : Bool := false) : ParserM Unit := do
  if allowTrailingSemi then discard <| tryKind .semi
  if !(← isEof) then fail "unexpected trailing token"

private def parseStatements (allowPolicies : Bool) :
    ParserM (Array Scope × Array Fact × Array Rule × Array Check × Array Policy) := do
  let mut blockScopes : Array Scope := #[]
  let mut facts : Array Fact := #[]
  let mut rules : Array Rule := #[]
  let mut checks : Array Check := #[]
  let mut policies : Array Policy := #[]
  if ← tryKeywordNotCall "trusting" then
    blockScopes ← parseScopes
    expectKind .semi "';'"
  while !(← isEof) do
    let saved ← get
    if ← tryKeywordNotCall "trusting" then
      fail "block-level 'trusting' declaration must appear before statements"
    else if (← tryKeywordNotCall "check") || (← tryKeywordNotCall "reject") then
      set saved
      checks := checks.push (← parseCheckInner)
    else if (← tryKeywordNotCall "allow") || (← tryKeywordNotCall "deny") then
      if !allowPolicies then
        set saved
        fail "allow/deny policies are only permitted in authorizers, not blocks"
      set saved
      policies := policies.push (← parsePolicyInner)
    else
      let pred ← parsePredicate true
      if ← tryKind .larrow then
        let (body, exprs, scopes) ← parseRuleBody
        rules := rules.push { head := pred, body := body, expressions := exprs, scopes := scopes }
      else
        if pred.terms.any (fun t => !t.isConstant) then
          fail "facts cannot contain variables"
        facts := facts.push { predicate := pred }
    expectKind .semi "';'"
  return (blockScopes, facts, rules, checks, policies)

/-! ### Public Parser Entry Points -/

private def runParser {α : Type} (input : String) (st : SymbolTable) (params : Params)
    (p : ParserM α) : Except ParseError (α × SymbolTable) := do
  let bs := input.toUTF8
  let tokens ← match Lex.tokenizeBiscuit bs with
    | .ok ts => .ok ts
    | .error e => .error { offset := e.offset, message := s!"unexpected {e.found}" }
  match p.run { tokens := tokens, eofOff := bs.size, symbols := st, params := params } with
  | .ok (val, finalSt) => .ok (val, finalSt.symbols)
  | .error e => .error e

/-- Parse a complete Biscuit block source (optional `trusting ...;`, facts, rules, checks). -/
def parseBlock (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError ParsedBlock := do
  let ((scopes, facts, rules, checks, _), syms) ←
    runParser input st params (parseStatements (allowPolicies := false))
  return { symbols := syms, scopes := scopes, facts := facts, rules := rules, checks := checks }

/-- Parse a complete Biscuit authorizer source (optional `trusting ...;`, facts, rules, checks, policies). -/
def parseAuthorizer (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError ParsedAuthorizer := do
  let ((scopes, facts, rules, checks, policies), syms) ←
    runParser input st params (parseStatements (allowPolicies := true))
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
  runParser input st params do
    let f : Fact := { predicate := ← parsePredicate false }
    expectEof (allowTrailingSemi := true)
    return f

/-- Parse a single Datalog rule (trailing `;` optional). -/
def parseRule (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Rule × SymbolTable) :=
  runParser input st params do
    let r ← parseRuleInner
    expectEof (allowTrailingSemi := true)
    return r

/-- Parse a single check (`check if`, `check all`, or `reject if`; trailing `;` optional). -/
def parseCheck (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Check × SymbolTable) :=
  runParser input st params do
    let c ← parseCheckInner
    expectEof (allowTrailingSemi := true)
    return c

/-- Parse a single authorizer policy (`allow if` or `deny if`; trailing `;` optional). -/
def parsePolicy (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Policy × SymbolTable) :=
  runParser input st params do
    let p ← parsePolicyInner
    expectEof (allowTrailingSemi := true)
    return p

/-- Parse a single expression into reverse-Polish `Expression` opcodes. -/
def parseExpression (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Expression × SymbolTable) :=
  runParser input st params do
    let ops ← parseExpr
    expectEof (allowTrailingSemi := false)
    return { ops := ops }

/-- Parse a single Datalog term. -/
def parseTerm (input : String) (st : SymbolTable := .empty) (params : Params := {}) :
    Except ParseError (Term × SymbolTable) :=
  runParser input st params do
    let t ← parseTermM true
    expectEof (allowTrailingSemi := false)
    return t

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
