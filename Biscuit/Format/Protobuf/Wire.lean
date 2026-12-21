import Biscuit.Crypto.Chain
import Biscuit.Datalog.Ast

/-! Complete Proto2 binary wire codec for `spec/schema.proto`. -/

namespace Biscuit.Format.Protobuf

open Biscuit.Crypto
open Biscuit.Datalog

/-- Protobuf wire type tags (Proto2 specification). -/
inductive WireType where
  | varint          -- 0
  | fixed64         -- 1
  | lengthDelimited -- 2
  | startGroup      -- 3 (deprecated)
  | endGroup        -- 4 (deprecated)
  | fixed32         -- 5
  deriving Repr, DecidableEq, BEq

namespace WireType

def toUInt64 : WireType → UInt64
  | .varint          => 0
  | .fixed64         => 1
  | .lengthDelimited => 2
  | .startGroup      => 3
  | .endGroup        => 4
  | .fixed32         => 5

def ofUInt8? : UInt8 → Option WireType
  | 0 => some .varint
  | 1 => some .fixed64
  | 2 => some .lengthDelimited
  | 3 => some .startGroup
  | 4 => some .endGroup
  | 5 => some .fixed32
  | _ => none

end WireType

inductive DecodeError where
  | unexpectedEof
  | malformedVarint
  | unknownWireType (tag : UInt8)
  | unexpectedWireType (fieldNum : UInt32) (expected actual : WireType)
  | invalidFieldNumber
  | missingRequiredField (message field : String)
  | invalidEnumValue (enumName : String) (val : UInt64)
  | invalidUtf8
  | depthLimitExceeded
  | sizeLimitExceeded
  | trailingBytes
  | invalidFfiName (message : String)
  deriving Repr, DecidableEq, BEq

structure DecodeLimits where
  maxDepth       : Nat := 64
  maxMessageSize : Nat := 16 * 1024 * 1024
  deriving Repr, DecidableEq, BEq

/-! ### Schema message types not already defined in `Biscuit.Crypto` or `Biscuit.Datalog` -/

/-- Decoded Datalog block (`Block` in `schema.proto`). -/
structure Block where
  symbols    : Array String := #[]
  context    : Option String := none
  version    : Option UInt32 := none
  facts      : Array Fact := #[]
  rules      : Array Rule := #[]
  checks     : Array Check := #[]
  scope      : Array Scope := #[]
  publicKeys : Array PublicKey := #[]
  deriving BEq

/-- Serialized authorizer policies bundle (`AuthorizerPolicies` in `schema.proto`). -/
structure AuthorizerPolicies where
  symbols  : Array String := #[]
  version  : Option UInt32 := none
  facts    : Array Fact := #[]
  rules    : Array Rule := #[]
  checks   : Array Check := #[]
  policies : Array Policy := #[]
  deriving BEq

/-- Request sent to an external signer (`ThirdPartyBlockRequest` in `schema.proto`,
    including legacy fields for wire-level detection of outdated implementations). -/
structure ThirdPartyBlockRequest where
  legacyPreviousKey : Option PublicKey := none
  legacyPublicKeys  : Array PublicKey := #[]
  previousSignature : ByteArray
  deriving BEq

/-- Derived facts grouped by origin set (`GeneratedFacts` in `schema.proto`). -/
structure GeneratedFacts where
  origins : Array Origin := #[]
  facts   : Array Fact := #[]
  deriving BEq

/-- Block stored inside an `AuthorizerWorld` snapshot (`SnapshotBlock` in `schema.proto`). -/
structure SnapshotBlock where
  context     : Option String := none
  version     : Option UInt32 := none
  facts       : Array Fact := #[]
  rules       : Array Rule := #[]
  checks      : Array Check := #[]
  scope       : Array Scope := #[]
  externalKey : Option PublicKey := none
  deriving BEq

/-- Authorizer world state (`AuthorizerWorld` in `schema.proto`). -/
structure AuthorizerWorld where
  version            : Option UInt32 := none
  symbols            : Array String := #[]
  publicKeys         : Array PublicKey := #[]
  blocks             : Array SnapshotBlock := #[]
  authorizerBlock    : SnapshotBlock
  authorizerPolicies : Array Policy := #[]
  generatedFacts     : Array GeneratedFacts := #[]
  iterations         : UInt64 := 0
  deriving BEq

/-- Full authorizer snapshot (`AuthorizerSnapshot` in `schema.proto`). -/
structure AuthorizerSnapshot where
  limits        : RunLimits
  executionTime : UInt64
  world         : AuthorizerWorld
  elapsedSteps  : Option UInt64 := none
  deriving BEq

/-! ### Total Wire Primitives -/

def encodeVarintAux : Nat → UInt64 → List UInt8
  | 0, _ => []
  | fuel + 1, v =>
      if v < 0x80 then
        [v.toUInt8]
      else
        ((v &&& 0x7F) ||| 0x80).toUInt8 :: encodeVarintAux fuel (v >>> 7)

/-- Encode an unsigned 64-bit integer as a Protobuf base-128 varint (at most 10 bytes). -/
def encodeVarint (n : UInt64) : ByteArray :=
  ByteArray.mk (encodeVarintAux 10 n).toArray

def decodeVarintLoop : Nat → ByteArray → Nat → UInt64 → UInt64 → Except DecodeError (UInt64 × Nat)
  | 0, _, _, _, _ => .error .malformedVarint
  | fuel' + 1, buf, idx, shift, acc =>
      if h : idx < buf.size then
        let b := buf[idx]
        if fuel' == 0 && b > 1 then
          .error .malformedVarint
        else
          let low := (b &&& 0x7F).toUInt64
          let acc' := acc ||| (low <<< shift)
          if (b &&& 0x80) == 0 then
            .ok (acc', idx + 1)
          else
            decodeVarintLoop fuel' buf (idx + 1) (shift + 7) acc'
      else
        .error .unexpectedEof

/-- Decode a base-128 varint starting at offset `pos`, returning `(value, nextPos)`. -/
def decodeVarint (buf : ByteArray) (pos : Nat) : Except DecodeError (UInt64 × Nat) :=
  decodeVarintLoop 10 buf pos 0 0

def encodeUInt32 (n : UInt32) : ByteArray :=
  encodeVarint n.toUInt64

def decodeUInt32 (buf : ByteArray) (pos : Nat) : Except DecodeError (UInt32 × Nat) := do
  let (v, next) ← decodeVarint buf pos
  if v > 0xFFFFFFFF then throw .malformedVarint
  pure (v.toUInt32, next)

def encodeInt64 (n : Int64) : ByteArray :=
  encodeVarint n.toUInt64

def decodeInt64 (buf : ByteArray) (pos : Nat) : Except DecodeError (Int64 × Nat) := do
  let (v, next) ← decodeVarint buf pos
  pure (v.toInt64, next)

def encodeZigZag64 (n : Int64) : UInt64 :=
  let u := n.toUInt64
  if n < 0 then ~~~(u <<< 1) else u <<< 1

def decodeZigZag64 (u : UInt64) : Int64 :=
  ((u >>> 1) ^^^ (0 - (u &&& 1))).toInt64

def encodeSint64 (n : Int64) : ByteArray :=
  encodeVarint (encodeZigZag64 n)

def decodeSint64 (buf : ByteArray) (pos : Nat) : Except DecodeError (Int64 × Nat) := do
  let (v, next) ← decodeVarint buf pos
  pure (decodeZigZag64 v, next)

def encodeBool (b : Bool) : ByteArray :=
  encodeVarint (if b then 1 else 0)

def decodeBool (buf : ByteArray) (pos : Nat) : Except DecodeError (Bool × Nat) := do
  let (v, next) ← decodeVarint buf pos
  pure (v != 0, next)

def encodeFixed32 (n : UInt32) : ByteArray :=
  ByteArray.mk #[
    (n &&& 0xFF).toUInt8,
    ((n >>> 8) &&& 0xFF).toUInt8,
    ((n >>> 16) &&& 0xFF).toUInt8,
    ((n >>> 24) &&& 0xFF).toUInt8
  ]

def decodeFixed32 (buf : ByteArray) (pos : Nat) : Except DecodeError (UInt32 × Nat) :=
  if h : pos + 4 ≤ buf.size then
    let b0 := buf[pos]'(by omega) |>.toUInt32
    let b1 := buf[pos + 1]'(by omega) |>.toUInt32
    let b2 := buf[pos + 2]'(by omega) |>.toUInt32
    let b3 := buf[pos + 3]'(by omega) |>.toUInt32
    .ok (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24), pos + 4)
  else
    .error .unexpectedEof

def encodeFixed64 (n : UInt64) : ByteArray :=
  ByteArray.mk #[
    (n &&& 0xFF).toUInt8,
    ((n >>> 8) &&& 0xFF).toUInt8,
    ((n >>> 16) &&& 0xFF).toUInt8,
    ((n >>> 24) &&& 0xFF).toUInt8,
    ((n >>> 32) &&& 0xFF).toUInt8,
    ((n >>> 40) &&& 0xFF).toUInt8,
    ((n >>> 48) &&& 0xFF).toUInt8,
    ((n >>> 56) &&& 0xFF).toUInt8
  ]

def decodeFixed64 (buf : ByteArray) (pos : Nat) : Except DecodeError (UInt64 × Nat) :=
  if h : pos + 8 ≤ buf.size then
    let b0 := buf[pos]'(by omega) |>.toUInt64
    let b1 := buf[pos + 1]'(by omega) |>.toUInt64
    let b2 := buf[pos + 2]'(by omega) |>.toUInt64
    let b3 := buf[pos + 3]'(by omega) |>.toUInt64
    let b4 := buf[pos + 4]'(by omega) |>.toUInt64
    let b5 := buf[pos + 5]'(by omega) |>.toUInt64
    let b6 := buf[pos + 6]'(by omega) |>.toUInt64
    let b7 := buf[pos + 7]'(by omega) |>.toUInt64
    .ok (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
         (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56), pos + 8)
  else
    .error .unexpectedEof

def encodeTag (fieldNum : UInt32) (wt : WireType) : ByteArray :=
  encodeVarint ((fieldNum.toUInt64 <<< 3) ||| wt.toUInt64)

def decodeTag (buf : ByteArray) (pos : Nat) : Except DecodeError (UInt32 × WireType × Nat) := do
  let (t, next) ← decodeVarint buf pos
  let fieldNum := t >>> 3
  if fieldNum == 0 || fieldNum > 0x1FFFFFFF then
    throw .invalidFieldNumber
  let wtByte := (t &&& 7).toUInt8
  match WireType.ofUInt8? wtByte with
  | some wt => pure (fieldNum.toUInt32, wt, next)
  | none    => throw (.unknownWireType wtByte)

def encodeBytes (data : ByteArray) : ByteArray :=
  encodeVarint data.size.toUInt64 ++ data

def decodeBytes (buf : ByteArray) (pos endPos : Nat) : Except DecodeError (ByteArray × Nat) := do
  let (len, next) ← decodeVarint buf pos
  if next ≤ endPos && len.toNat ≤ endPos - next && next + len.toNat ≤ buf.size then
    let sliceEnd := next + len.toNat
    pure (buf.extract next sliceEnd, sliceEnd)
  else
    throw .unexpectedEof

def encodeString (s : String) : ByteArray :=
  encodeBytes s.toUTF8

def decodeString (buf : ByteArray) (pos endPos : Nat) : Except DecodeError (String × Nat) := do
  let (raw, next) ← decodeBytes buf pos endPos
  match String.fromUTF8? raw with
  | some s => pure (s, next)
  | none   => throw .invalidUtf8

/-! ### Field Encoders & Generic Message-Loop Combinators -/

def fieldVarint (num : UInt32) (v : UInt64) : ByteArray :=
  encodeTag num .varint ++ encodeVarint v

def fieldUInt32 (num : UInt32) (v : UInt32) : ByteArray :=
  fieldVarint num v.toUInt64

def fieldInt64 (num : UInt32) (v : Int64) : ByteArray :=
  fieldVarint num v.toUInt64

def fieldBool (num : UInt32) (b : Bool) : ByteArray :=
  fieldVarint num (if b then 1 else 0)

def fieldFixed32 (num : UInt32) (v : UInt32) : ByteArray :=
  encodeTag num .fixed32 ++ encodeFixed32 v

def fieldFixed64 (num : UInt32) (v : UInt64) : ByteArray :=
  encodeTag num .fixed64 ++ encodeFixed64 v

def fieldBytes (num : UInt32) (b : ByteArray) : ByteArray :=
  encodeTag num .lengthDelimited ++ encodeBytes b

def fieldString (num : UInt32) (s : String) : ByteArray :=
  fieldBytes num s.toUTF8

def fieldMessage (num : UInt32) (encoded : ByteArray) : ByteArray :=
  fieldBytes num encoded

def encodePackedVarints (num : UInt32) (vals : Array UInt64) : ByteArray :=
  if vals.isEmpty then ByteArray.empty
  else
    let body := vals.foldl (init := ByteArray.empty) fun acc v => acc ++ encodeVarint v
    fieldBytes num body

def encodePackedUInt32s (num : UInt32) (vals : Array UInt32) : ByteArray :=
  if vals.isEmpty then ByteArray.empty
  else
    let body := vals.foldl (init := ByteArray.empty) fun acc v => acc ++ encodeUInt32 v
    fieldBytes num body

def decodePackedVarints (buf : ByteArray) (pos endPos : Nat) : Except DecodeError (Array UInt64) :=
  let rec loop (fuel cur : Nat) (acc : Array UInt64) : Except DecodeError (Array UInt64) :=
    if cur ≥ endPos then
      if cur == endPos then .ok acc else .error .unexpectedEof
    else match fuel with
    | 0 => .error .unexpectedEof
    | fuel' + 1 =>
        match decodeVarint buf cur with
        | .error e => .error e
        | .ok (v, next) =>
            if next ≤ cur || next > endPos then .error .unexpectedEof
            else loop fuel' next (acc.push v)
  loop (endPos - pos) pos #[]

def decodePackedUInt32s (buf : ByteArray) (pos endPos : Nat) : Except DecodeError (Array UInt32) :=
  let rec loop (fuel cur : Nat) (acc : Array UInt32) : Except DecodeError (Array UInt32) :=
    if cur ≥ endPos then
      if cur == endPos then .ok acc else .error .unexpectedEof
    else match fuel with
    | 0 => .error .unexpectedEof
    | fuel' + 1 =>
        match decodeUInt32 buf cur with
        | .error e => .error e
        | .ok (v, next) =>
            if next ≤ cur || next > endPos then .error .unexpectedEof
            else loop fuel' next (acc.push v)
  loop (endPos - pos) pos #[]

/-- Skip an unknown field (including deprecated Proto2 groups, bounded by `depth`). -/
def skipField : Nat → ByteArray → UInt32 → WireType → Nat → Nat → Except DecodeError Nat
  | _, buf, _, .varint, pos, endPos => do
      let (_, next) ← decodeVarint buf pos
      if next > endPos then throw .unexpectedEof
      pure next
  | _, _, _, .fixed64, pos, endPos =>
      if pos ≤ endPos && 8 ≤ endPos - pos then pure (pos + 8) else throw .unexpectedEof
  | _, buf, _, .lengthDelimited, pos, endPos => do
      let (len, next) ← decodeVarint buf pos
      if next ≤ endPos && len.toNat ≤ endPos - next then pure (next + len.toNat)
      else throw .unexpectedEof
  | _, _, _, .fixed32, pos, endPos =>
      if pos ≤ endPos && 4 ≤ endPos - pos then pure (pos + 4) else throw .unexpectedEof
  | _, _, _, .endGroup, _, _ =>
      throw (.unknownWireType 4)
  | 0, _, _, .startGroup, _, _ =>
      throw .depthLimitExceeded
  | depth' + 1, buf, fieldNum, .startGroup, pos, endPos =>
      let rec skipGroup (fuel cur : Nat) : Except DecodeError Nat :=
        if cur ≥ endPos then .error .unexpectedEof
        else match fuel with
        | 0 => .error .unexpectedEof
        | fuel' + 1 =>
            match decodeTag buf cur with
            | .error e => .error e
            | .ok (fn, gwt, afterTag) =>
                if afterTag > endPos then .error .unexpectedEof
                else if gwt == .endGroup then
                  if fn == fieldNum then .ok afterTag else .error (.unknownWireType 4)
                else
                  match skipField depth' buf fn gwt afterTag endPos with
                  | .error e => .error e
                  | .ok next =>
                      if next ≤ cur || next > endPos then .error .unexpectedEof
                      else skipGroup fuel' next
      skipGroup (endPos - pos) pos

def decodeFieldsLoop {α : Type} (buf : ByteArray) (endPos : Nat)
    (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat)) :
    Nat → Nat → α → Except DecodeError α
  | fuel, cur, st =>
      if cur ≥ endPos then
        if cur == endPos then .ok st else .error .unexpectedEof
      else match fuel with
      | 0 => .error .unexpectedEof
      | fuel' + 1 =>
          match decodeTag buf cur with
          | .error e => .error e
          | .ok (fieldNum, wt, afterTag) =>
              if afterTag > endPos then .error .unexpectedEof
              else match step st fieldNum wt afterTag with
              | .error e => .error e
              | .ok (st', nextPos) =>
                  if nextPos ≤ cur || nextPos > endPos then .error .unexpectedEof
                  else decodeFieldsLoop buf endPos step fuel' nextPos st'

/-- Total loop decoding Proto2 fields in `buf[pos..endPos)`. -/
def decodeFields {α : Type} (buf : ByteArray) (pos endPos : Nat)
    (init : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat)) :
    Except DecodeError α :=
  decodeFieldsLoop buf endPos step (endPos - pos) pos init

@[inline] def expectWireType (fieldNum : UInt32) (expected actual : WireType) :
    Except DecodeError Unit :=
  if expected == actual then .ok () else .error (.unexpectedWireType fieldNum expected actual)

@[inline] def decodeSubmessage {α : Type} (buf : ByteArray) (fieldNum : UInt32)
    (wt : WireType) (pos endPos : Nat)
    (dec : ByteArray → Nat → Nat → Except DecodeError α) : Except DecodeError (α × Nat) := do
  expectWireType fieldNum .lengthDelimited wt
  let (len, next) ← decodeVarint buf pos
  if next ≤ endPos && len.toNat ≤ endPos - next && next + len.toNat ≤ buf.size then
    let sliceEnd := next + len.toNat
    let val ← dec buf next sliceEnd
    pure (val, sliceEnd)
  else
    throw .unexpectedEof

@[inline] def decodeVarintField (buf : ByteArray) (fieldNum : UInt32) (wt : WireType)
    (pos endPos : Nat) : Except DecodeError (UInt64 × Nat) := do
  expectWireType fieldNum .varint wt
  let (v, next) ← decodeVarint buf pos
  if next > endPos then throw .unexpectedEof
  pure (v, next)

@[inline] def decodeUInt32Field (buf : ByteArray) (fieldNum : UInt32) (wt : WireType)
    (pos endPos : Nat) : Except DecodeError (UInt32 × Nat) := do
  expectWireType fieldNum .varint wt
  let (v, next) ← decodeUInt32 buf pos
  if next > endPos then throw .unexpectedEof
  pure (v, next)

@[inline] def decodeInt64Field (buf : ByteArray) (fieldNum : UInt32) (wt : WireType)
    (pos endPos : Nat) : Except DecodeError (Int64 × Nat) := do
  expectWireType fieldNum .varint wt
  let (v, next) ← decodeInt64 buf pos
  if next > endPos then throw .unexpectedEof
  pure (v, next)

@[inline] def decodeBoolField (buf : ByteArray) (fieldNum : UInt32) (wt : WireType)
    (pos endPos : Nat) : Except DecodeError (Bool × Nat) := do
  expectWireType fieldNum .varint wt
  let (v, next) ← decodeBool buf pos
  if next > endPos then throw .unexpectedEof
  pure (v, next)

@[inline] def decodeBytesField (buf : ByteArray) (fieldNum : UInt32) (wt : WireType)
    (pos endPos : Nat) : Except DecodeError (ByteArray × Nat) := do
  expectWireType fieldNum .lengthDelimited wt
  decodeBytes buf pos endPos

@[inline] def decodeStringField (buf : ByteArray) (fieldNum : UInt32) (wt : WireType)
    (pos endPos : Nat) : Except DecodeError (String × Nat) := do
  expectWireType fieldNum .lengthDelimited wt
  decodeString buf pos endPos

@[inline] def requireField {α : Type} (msg field : String) : Option α → Except DecodeError α
  | some v => .ok v
  | none   => .error (.missingRequiredField msg field)

@[inline] def decodeTopLevel {α : Type} (limits : DecodeLimits) (buf : ByteArray)
    (dec : Nat → ByteArray → Nat → Nat → Except DecodeError α) : Except DecodeError α :=
  if buf.size > limits.maxMessageSize then
    .error .sizeLimitExceeded
  else
    dec limits.maxDepth buf 0 buf.size

/-! ### Enum Converters -/

def algorithmOfUInt64? (v : UInt64) : Option Algorithm :=
  if v ≤ 2 then Algorithm.ofUInt32? v.toUInt32 else none

def checkKindToUInt64 : CheckKind → UInt64
  | .one    => 0
  | .all    => 1
  | .reject => 2

def checkKindOfUInt64? : UInt64 → Option CheckKind
  | 0 => some .one
  | 1 => some .all
  | 2 => some .reject
  | _ => none

def policyKindToUInt64 : PolicyKind → UInt64
  | .allow => 0
  | .deny  => 1

def policyKindOfUInt64? : UInt64 → Option PolicyKind
  | 0 => some .allow
  | 1 => some .deny
  | _ => none

def opUnaryKindToUInt64 : OpUnary → UInt64
  | .negate => 0
  | .parens => 1
  | .length => 2
  | .typeOf => 3
  | .ffi _  => 4

def opBinaryKindToUInt64 : OpBinary → UInt64
  | .lessThan              => 0
  | .greaterThan           => 1
  | .lessOrEqual           => 2
  | .greaterOrEqual        => 3
  | .equal                 => 4
  | .contains              => 5
  | .prefixOp              => 6
  | .suffixOp              => 7
  | .regex                 => 8
  | .add                   => 9
  | .sub                   => 10
  | .mul                   => 11
  | .div                   => 12
  | .and                   => 13
  | .or                    => 14
  | .intersection          => 15
  | .union                 => 16
  | .bitwiseAnd            => 17
  | .bitwiseOr             => 18
  | .bitwiseXor            => 19
  | .notEqual              => 20
  | .heterogeneousEqual    => 21
  | .heterogeneousNotEqual => 22
  | .lazyAnd               => 23
  | .lazyOr                => 24
  | .all                   => 25
  | .any                   => 26
  | .get                   => 27
  | .ffi _                 => 28
  | .tryOr                 => 29

/-! ### Empty Message -/

def encodeEmpty : ByteArray := ByteArray.empty

def decodeEmptySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) : Except DecodeError Unit :=
  decodeFields buf pos endPos () fun _ fn wt cur => do
    let next ← skipField depth buf fn wt cur endPos
    pure ((), next)


end Biscuit.Format.Protobuf
