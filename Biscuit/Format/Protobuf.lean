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

/-! ### Token Wrapper Messages (`PublicKey`, `ExternalSignature`, `SignedBlock`, `Proof`, `Biscuit`) -/

def encodePublicKey (pk : PublicKey) : ByteArray :=
  fieldVarint 1 pk.algorithm.toUInt32.toUInt64 ++
  fieldBytes 2 pk.bytes

def decodePublicKeySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError PublicKey := do
  let (alg?, key?) ← decodeFields buf pos endPos (none, none) fun (a, k) fn wt cur =>
    match fn with
    | 1 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        match algorithmOfUInt64? v with
        | some alg => pure ((some alg, k), next)
        | none     => throw (.invalidEnumValue "PublicKey.Algorithm" v)
    | 2 => do
        let (bs, next) ← decodeBytesField buf fn wt cur endPos
        pure ((a, some bs), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure ((a, k), next)
  let algorithm ← requireField "PublicKey" "algorithm" alg?
  let bytes ← requireField "PublicKey" "key" key?
  pure { algorithm, bytes }

def decodePublicKey (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError PublicKey :=
  decodeTopLevel limits buf decodePublicKeySlice

def encodeExternalSignature (es : ExternalSignature) : ByteArray :=
  fieldBytes 1 es.signature ++
  fieldMessage 2 (encodePublicKey es.publicKey)

def decodeExternalSignatureSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError ExternalSignature :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (sig?, pk?) ← decodeFields buf pos endPos (none, none) fun (s, p) fn wt cur =>
        match fn with
        | 1 => do
            let (bs, next) ← decodeBytesField buf fn wt cur endPos
            pure ((some bs, p), next)
        | 2 => do
            let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
            pure ((s, some pk), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure ((s, p), next)
      let signature ← requireField "ExternalSignature" "signature" sig?
      let publicKey ← requireField "ExternalSignature" "publicKey" pk?
      pure { signature, publicKey }

def decodeExternalSignature (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError ExternalSignature :=
  decodeTopLevel limits buf decodeExternalSignatureSlice

def encodeSignedBlock (sb : SignedBlock) : ByteArray :=
  let base :=
    fieldBytes 1 sb.block ++
    fieldMessage 2 (encodePublicKey sb.nextKey) ++
    fieldBytes 3 sb.signature
  let withExt := match sb.externalSignature with
    | none    => base
    | some es => base ++ fieldMessage 4 (encodeExternalSignature es)
  if sb.version == 0 then withExt else withExt ++ fieldUInt32 5 sb.version

def decodeSignedBlockSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError SignedBlock :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (blk?, nk?, sig?, ext?, ver) ←
        decodeFields buf pos endPos (none, none, none, none, (0 : UInt32))
          fun (b, nk, s, e, v) fn wt cur =>
            match fn with
            | 1 => do
                let (bs, next) ← decodeBytesField buf fn wt cur endPos
                pure ((some bs, nk, s, e, v), next)
            | 2 => do
                let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
                pure ((b, some pk, s, e, v), next)
            | 3 => do
                let (bs, next) ← decodeBytesField buf fn wt cur endPos
                pure ((b, nk, some bs, e, v), next)
            | 4 => do
                let (es, next) ← decodeSubmessage buf fn wt cur endPos (decodeExternalSignatureSlice depth')
                pure ((b, nk, s, some es, v), next)
            | 5 => do
                let (ver', next) ← decodeUInt32Field buf fn wt cur endPos
                pure ((b, nk, s, e, ver'), next)
            | _ => do
                let next ← skipField depth' buf fn wt cur endPos
                pure ((b, nk, s, e, v), next)
      let block ← requireField "SignedBlock" "block" blk?
      let nextKey ← requireField "SignedBlock" "nextKey" nk?
      let signature ← requireField "SignedBlock" "signature" sig?
      pure { block, nextKey, signature, externalSignature := ext?, version := ver }

def decodeSignedBlock (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError SignedBlock :=
  decodeTopLevel limits buf decodeSignedBlockSlice

def encodeProof : Proof → ByteArray
  | .nextSecret sk      => fieldBytes 1 sk
  | .finalSignature sig => fieldBytes 2 sig

def decodeProofSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Proof := do
  let res? ← decodeFields buf pos endPos (none : Option Proof) fun acc fn wt cur =>
    match fn with
    | 1 => do
        let (bs, next) ← decodeBytesField buf fn wt cur endPos
        pure (some (.nextSecret bs), next)
    | 2 => do
        let (bs, next) ← decodeBytesField buf fn wt cur endPos
        pure (some (.finalSignature bs), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure (acc, next)
  requireField "Proof" "Content" res?

def decodeProof (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Proof :=
  decodeTopLevel limits buf decodeProofSlice

def encodeRawToken (tok : RawToken) : ByteArray :=
  let withRoot := match tok.rootKeyId with
    | none    => ByteArray.empty
    | some id => fieldUInt32 1 id
  let withAuth := withRoot ++ fieldMessage 2 (encodeSignedBlock tok.authority)
  let withBlocks := tok.blocks.foldl (init := withAuth) fun acc blk =>
    acc ++ fieldMessage 3 (encodeSignedBlock blk)
  withBlocks ++ fieldMessage 4 (encodeProof tok.proof)

def decodeRawTokenSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError RawToken :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (rootId?, auth?, blks, proof?) ←
        decodeFields buf pos endPos (none, none, #[], none) fun (r, a, bs, p) fn wt cur =>
          match fn with
          | 1 => do
              let (id, next) ← decodeUInt32Field buf fn wt cur endPos
              pure ((some id, a, bs, p), next)
          | 2 => do
              let (sb, next) ← decodeSubmessage buf fn wt cur endPos (decodeSignedBlockSlice depth')
              pure ((r, some sb, bs, p), next)
          | 3 => do
              let (sb, next) ← decodeSubmessage buf fn wt cur endPos (decodeSignedBlockSlice depth')
              pure ((r, a, bs.push sb, p), next)
          | 4 => do
              let (pr, next) ← decodeSubmessage buf fn wt cur endPos (decodeProofSlice depth')
              pure ((r, a, bs, some pr), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((r, a, bs, p), next)
      let authority ← requireField "Biscuit" "authority" auth?
      let proof ← requireField "Biscuit" "proof" proof?
      pure { rootKeyId := rootId?, authority, blocks := blks, proof }

def decodeRawToken (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError RawToken :=
  decodeTopLevel limits buf decodeRawTokenSlice

/-! ### Datalog Messages (`Scope`, `MapKey`, `Term`, `Predicate`, `Fact`, `Op*`, `Expression`, `Rule`, `Check`, `Policy`) -/

def encodeScope : Scope → ByteArray
  | .authority      => fieldVarint 1 0
  | .previous       => fieldVarint 1 1
  | .publicKey idx  => fieldInt64 2 idx

def decodeScopeSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Scope := do
  let res? ← decodeFields buf pos endPos (none : Option Scope) fun acc fn wt cur =>
    match fn with
    | 1 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        match v with
        | 0 => pure (some .authority, next)
        | 1 => pure (some .previous, next)
        | _ => throw (.invalidEnumValue "Scope.ScopeType" v)
    | 2 => do
        let (pkIdx, next) ← decodeInt64Field buf fn wt cur endPos
        pure (some (.publicKey pkIdx), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure (acc, next)
  requireField "Scope" "Content" res?

def decodeScope (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Scope :=
  decodeTopLevel limits buf decodeScopeSlice

def encodeMapKey : MapKey → ByteArray
  | .integer v  => fieldInt64 1 v
  | .string sym => fieldVarint 2 sym

def decodeMapKeySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError MapKey := do
  let res? ← decodeFields buf pos endPos (none : Option MapKey) fun acc fn wt cur =>
    match fn with
    | 1 => do
        let (v, next) ← decodeInt64Field buf fn wt cur endPos
        pure (some (.integer v), next)
    | 2 => do
        let (s, next) ← decodeVarintField buf fn wt cur endPos
        pure (some (.string s), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure (acc, next)
  requireField "MapKey" "Content" res?

def decodeMapKey (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError MapKey :=
  decodeTopLevel limits buf decodeMapKeySlice

mutual
  def encodeTerm : Term → ByteArray
    | .variable id => fieldUInt32 1 id
    | .integer v   => fieldInt64 2 v
    | .string s    => fieldVarint 3 s
    | .date d      => fieldVarint 4 d
    | .bytes bs    => fieldBytes 5 bs
    | .bool b      => fieldBool 6 b
    | .set elems   => fieldMessage 7 (encodeTermList 1 elems.toList)
    | .null        => fieldMessage 8 encodeEmpty
    | .array elems => fieldMessage 9 (encodeTermList 1 elems.toList)
    | .map entries => fieldMessage 10 (encodeMapEntryList entries.toList)

  def encodeTermList (fieldNum : UInt32) : List Term → ByteArray
    | []      => ByteArray.empty
    | t :: ts => fieldMessage fieldNum (encodeTerm t) ++ encodeTermList fieldNum ts

  def encodeMapEntryList : List (MapKey × Term) → ByteArray
    | []           => ByteArray.empty
    | (k, v) :: es =>
        let entry := fieldMessage 1 (encodeMapKey k) ++ fieldMessage 2 (encodeTerm v)
        fieldMessage 1 entry ++ encodeMapEntryList es
end

def decodeTermSlice : Nat → ByteArray → Nat → Nat → Except DecodeError Term
  | 0, _, _, _ => .error .depthLimitExceeded
  | depth' + 1, buf, pos, endPos => do
      let res? ← decodeFields buf pos endPos (none : Option Term) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (v, next) ← decodeUInt32Field buf fn wt cur endPos
            pure (some (.variable v), next)
        | 2 => do
            let (v, next) ← decodeInt64Field buf fn wt cur endPos
            pure (some (.integer v), next)
        | 3 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            pure (some (.string v), next)
        | 4 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            pure (some (.date v), next)
        | 5 => do
            let (bs, next) ← decodeBytesField buf fn wt cur endPos
            pure (some (.bytes bs), next)
        | 6 => do
            let (b, next) ← decodeBoolField buf fn wt cur endPos
            pure (some (.bool b), next)
        | 7 => do
            let (elems, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
              decodeFields b s e #[] fun ts tfn twt tcur =>
                if tfn == 1 then do
                  let (t, tnext) ← decodeSubmessage b tfn twt tcur e (decodeTermSlice depth')
                  pure (ts.push t, tnext)
                else do
                  let tnext ← skipField depth' b tfn twt tcur e
                  pure (ts, tnext)
            pure (some (.set elems), next)
        | 8 => do
            let ((), next) ← decodeSubmessage buf fn wt cur endPos (decodeEmptySlice depth')
            pure (some .null, next)
        | 9 => do
            let (elems, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
              decodeFields b s e #[] fun ts tfn twt tcur =>
                if tfn == 1 then do
                  let (t, tnext) ← decodeSubmessage b tfn twt tcur e (decodeTermSlice depth')
                  pure (ts.push t, tnext)
                else do
                  let tnext ← skipField depth' b tfn twt tcur e
                  pure (ts, tnext)
            pure (some (.array elems), next)
        | 10 => do
            let (entries, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
              decodeFields b s e #[] fun es efn ewt ecur =>
                if efn == 1 then do
                  let (entry, enext) ← decodeSubmessage b efn ewt ecur e fun eb es' ee' => do
                    let (k?, v?) ← decodeFields eb es' ee' (none, none) fun (mk, mv) kfn kwt kcur =>
                      match kfn with
                      | 1 => do
                          let (k, knext) ← decodeSubmessage eb kfn kwt kcur ee' (decodeMapKeySlice depth')
                          pure ((some k, mv), knext)
                      | 2 => do
                          let (v, vnext) ← decodeSubmessage eb kfn kwt kcur ee' (decodeTermSlice depth')
                          pure ((mk, some v), vnext)
                      | _ => do
                          let knext ← skipField depth' eb kfn kwt kcur ee'
                          pure ((mk, mv), knext)
                    let key ← requireField "MapEntry" "key" k?
                    let val ← requireField "MapEntry" "value" v?
                    pure (key, val)
                  pure (es.push entry, enext)
                else do
                  let enext ← skipField depth' b efn ewt ecur e
                  pure (es, enext)
            pure (some (.map entries), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      requireField "Term" "Content" res?

def decodeTerm (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Term :=
  decodeTopLevel limits buf decodeTermSlice

def encodePredicate (p : Predicate) : ByteArray :=
  let base := fieldVarint 1 p.name
  p.terms.foldl (init := base) fun acc t => acc ++ fieldMessage 2 (encodeTerm t)

def decodePredicateSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Predicate :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (name?, terms) ← decodeFields buf pos endPos (none, #[]) fun (n, ts) fn wt cur =>
        match fn with
        | 1 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            pure ((some v, ts), next)
        | 2 => do
            let (t, next) ← decodeSubmessage buf fn wt cur endPos (decodeTermSlice depth')
            pure ((n, ts.push t), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure ((n, ts), next)
      let name ← requireField "Predicate" "name" name?
      pure { name, terms }

def decodePredicate (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Predicate :=
  decodeTopLevel limits buf decodePredicateSlice

def encodeFact (f : Fact) : ByteArray :=
  fieldMessage 1 (encodePredicate f.predicate)

def decodeFactSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Fact :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let pred? ← decodeFields buf pos endPos (none : Option Predicate) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
            pure (some p, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      let predicate ← requireField "Fact" "predicate" pred?
      pure { predicate }

def decodeFact (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Fact :=
  decodeTopLevel limits buf decodeFactSlice

def encodeOpUnary (u : OpUnary) : ByteArray :=
  let base := fieldVarint 1 (opUnaryKindToUInt64 u)
  match u with
  | .ffi name => base ++ fieldVarint 2 name
  | _         => base

def decodeOpUnarySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError OpUnary := do
  let (kind?, ffi?) ← decodeFields buf pos endPos (none, none) fun (k, f) fn wt cur =>
    match fn with
    | 1 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        pure ((some v, f), next)
    | 2 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        pure ((k, some v), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure ((k, f), next)
  let kind ← requireField "OpUnary" "kind" kind?
  match kind, ffi? with
  | 0, none   => pure .negate
  | 1, none   => pure .parens
  | 2, none   => pure .length
  | 3, none   => pure .typeOf
  | 4, some n => pure (.ffi n)
  | 4, none   => throw (.invalidFfiName "OpUnary")
  | k, some _ =>
      if k ≤ 3 then throw (.invalidFfiName "OpUnary")
      else throw (.invalidEnumValue "OpUnary.Kind" k)
  | k, none   => throw (.invalidEnumValue "OpUnary.Kind" k)

def decodeOpUnary (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError OpUnary :=
  decodeTopLevel limits buf decodeOpUnarySlice

def encodeOpBinary (b : OpBinary) : ByteArray :=
  let base := fieldVarint 1 (opBinaryKindToUInt64 b)
  match b with
  | .ffi name => base ++ fieldVarint 2 name
  | _         => base

def decodeOpBinarySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError OpBinary := do
  let (kind?, ffi?) ← decodeFields buf pos endPos (none, none) fun (k, f) fn wt cur =>
    match fn with
    | 1 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        pure ((some v, f), next)
    | 2 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        pure ((k, some v), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure ((k, f), next)
  let kind ← requireField "OpBinary" "kind" kind?
  match kind, ffi? with
  | 0, none    => pure .lessThan
  | 1, none    => pure .greaterThan
  | 2, none    => pure .lessOrEqual
  | 3, none    => pure .greaterOrEqual
  | 4, none    => pure .equal
  | 5, none    => pure .contains
  | 6, none    => pure .prefixOp
  | 7, none    => pure .suffixOp
  | 8, none    => pure .regex
  | 9, none    => pure .add
  | 10, none   => pure .sub
  | 11, none   => pure .mul
  | 12, none   => pure .div
  | 13, none   => pure .and
  | 14, none   => pure .or
  | 15, none   => pure .intersection
  | 16, none   => pure .union
  | 17, none   => pure .bitwiseAnd
  | 18, none   => pure .bitwiseOr
  | 19, none   => pure .bitwiseXor
  | 20, none   => pure .notEqual
  | 21, none   => pure .heterogeneousEqual
  | 22, none   => pure .heterogeneousNotEqual
  | 23, none   => pure .lazyAnd
  | 24, none   => pure .lazyOr
  | 25, none   => pure .all
  | 26, none   => pure .any
  | 27, none   => pure .get
  | 28, some n => pure (.ffi n)
  | 28, none   => throw (.invalidFfiName "OpBinary")
  | 29, none   => pure .tryOr
  | k, some _  =>
      if k ≤ 29 then throw (.invalidFfiName "OpBinary")
      else throw (.invalidEnumValue "OpBinary.Kind" k)
  | k, none    => throw (.invalidEnumValue "OpBinary.Kind" k)

def decodeOpBinary (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError OpBinary :=
  decodeTopLevel limits buf decodeOpBinarySlice

mutual
  def encodeOp : Op → ByteArray
    | .value t             => fieldMessage 1 (encodeTerm t)
    | .unary u             => fieldMessage 2 (encodeOpUnary u)
    | .binary b            => fieldMessage 3 (encodeOpBinary b)
    | .closure params ops  =>
        let pBytes := params.foldl (init := ByteArray.empty) fun acc p => acc ++ fieldUInt32 1 p
        let oBytes := encodeOpList 2 ops.toList
        fieldMessage 4 (pBytes ++ oBytes)

  def encodeOpList (fieldNum : UInt32) : List Op → ByteArray
    | []      => ByteArray.empty
    | o :: os => fieldMessage fieldNum (encodeOp o) ++ encodeOpList fieldNum os
end

def decodeOpSlice : Nat → ByteArray → Nat → Nat → Except DecodeError Op
  | 0, _, _, _ => .error .depthLimitExceeded
  | depth' + 1, buf, pos, endPos => do
      let res? ← decodeFields buf pos endPos (none : Option Op) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (t, next) ← decodeSubmessage buf fn wt cur endPos (decodeTermSlice depth')
            pure (some (.value t), next)
        | 2 => do
            let (u, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpUnarySlice depth')
            pure (some (.unary u), next)
        | 3 => do
            let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpBinarySlice depth')
            pure (some (.binary b), next)
        | 4 => do
            let ((params, ops), next) ← decodeSubmessage buf fn wt cur endPos fun cb cs ce =>
              decodeFields cb cs ce (#[], #[]) fun (ps, os) cfn cwt ccur =>
                match cfn with
                | 1 =>
                    match cwt with
                    | .varint => do
                        let (p, cnext) ← decodeUInt32 cb ccur
                        if cnext > ce then throw .unexpectedEof
                        pure ((ps.push p, os), cnext)
                    | .lengthDelimited => do
                        let (packed, cnext) ← decodeSubmessage cb cfn cwt ccur ce decodePackedUInt32s
                        pure ((ps ++ packed, os), cnext)
                    | _ => throw (.unexpectedWireType cfn .varint cwt)
                | 2 => do
                    let (op, cnext) ← decodeSubmessage cb cfn cwt ccur ce (decodeOpSlice depth')
                    pure ((ps, os.push op), cnext)
                | _ => do
                    let cnext ← skipField depth' cb cfn cwt ccur ce
                    pure ((ps, os), cnext)
            pure (some (.closure params ops), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      requireField "Op" "Content" res?

def decodeOp (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Op :=
  decodeTopLevel limits buf decodeOpSlice

def encodeExpression (e : Expression) : ByteArray :=
  encodeOpList 1 e.ops.toList

def decodeExpressionSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Expression :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let ops ← decodeFields buf pos endPos #[] fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (op, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpSlice depth')
            pure (acc.push op, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      pure { ops }

def decodeExpression (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError Expression :=
  decodeTopLevel limits buf decodeExpressionSlice

def encodeRule (r : Rule) : ByteArray :=
  let base := fieldMessage 1 (encodePredicate r.head)
  let withBody := r.body.foldl (init := base) fun acc p => acc ++ fieldMessage 2 (encodePredicate p)
  let withExpr := r.expressions.foldl (init := withBody) fun acc e => acc ++ fieldMessage 3 (encodeExpression e)
  r.scopes.foldl (init := withExpr) fun acc s => acc ++ fieldMessage 4 (encodeScope s)

def decodeRuleSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Rule :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (head?, body, exprs, scopes) ←
        decodeFields buf pos endPos (none, #[], #[], #[]) fun (h, b, e, sc) fn wt cur =>
          match fn with
          | 1 => do
              let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
              pure ((some p, b, e, sc), next)
          | 2 => do
              let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
              pure ((h, b.push p, e, sc), next)
          | 3 => do
              let (ex, next) ← decodeSubmessage buf fn wt cur endPos (decodeExpressionSlice depth')
              pure ((h, b, e.push ex, sc), next)
          | 4 => do
              let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
              pure ((h, b, e, sc.push s), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((h, b, e, sc), next)
      let head ← requireField "Rule" "head" head?
      pure { head, body, expressions := exprs, scopes }

def decodeRule (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Rule :=
  decodeTopLevel limits buf decodeRuleSlice

def encodeCheck (c : Check) : ByteArray :=
  let base := c.queries.foldl (init := ByteArray.empty) fun acc q =>
    acc ++ fieldMessage 1 (encodeRule q)
  match c.kind with
  | .one => base
  | k    => base ++ fieldVarint 2 (checkKindToUInt64 k)

def decodeCheckSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Check :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (queries, kind) ← decodeFields buf pos endPos (#[], CheckKind.one) fun (qs, k) fn wt cur =>
        match fn with
        | 1 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ((qs.push r, k), next)
        | 2 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            match checkKindOfUInt64? v with
            | some k' => pure ((qs, k'), next)
            | none    => throw (.invalidEnumValue "Check.Kind" v)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure ((qs, k), next)
      pure { queries, kind }

def decodeCheck (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Check :=
  decodeTopLevel limits buf decodeCheckSlice

def encodePolicy (p : Policy) : ByteArray :=
  let base := p.queries.foldl (init := ByteArray.empty) fun acc q =>
    acc ++ fieldMessage 1 (encodeRule q)
  base ++ fieldVarint 2 (policyKindToUInt64 p.kind)

def decodePolicySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Policy :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (queries, kind?) ← decodeFields buf pos endPos (#[], none) fun (qs, k) fn wt cur =>
        match fn with
        | 1 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ((qs.push r, k), next)
        | 2 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            match policyKindOfUInt64? v with
            | some k' => pure ((qs, some k'), next)
            | none    => throw (.invalidEnumValue "Policy.Kind" v)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure ((qs, k), next)
      let kind ← requireField "Policy" "kind" kind?
      pure { queries, kind }

def decodePolicy (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Policy :=
  decodeTopLevel limits buf decodePolicySlice

/-! ### `Block` & `AuthorizerPolicies` -/

def encodeBlock (b : Block) : ByteArray :=
  let out := b.symbols.foldl (init := ByteArray.empty) fun acc s => acc ++ fieldString 1 s
  let out := match b.context with | none => out | some c => out ++ fieldString 2 c
  let out := match b.version with | none => out | some v => out ++ fieldUInt32 3 v
  let out := b.facts.foldl (init := out) fun acc f => acc ++ fieldMessage 4 (encodeFact f)
  let out := b.rules.foldl (init := out) fun acc r => acc ++ fieldMessage 5 (encodeRule r)
  let out := b.checks.foldl (init := out) fun acc c => acc ++ fieldMessage 6 (encodeCheck c)
  let out := b.scope.foldl (init := out) fun acc s => acc ++ fieldMessage 7 (encodeScope s)
  b.publicKeys.foldl (init := out) fun acc pk => acc ++ fieldMessage 8 (encodePublicKey pk)

def decodeBlockSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Block :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 =>
      decodeFields buf pos endPos ({} : Block) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (s, next) ← decodeStringField buf fn wt cur endPos
            pure ({ acc with symbols := acc.symbols.push s }, next)
        | 2 => do
            let (c, next) ← decodeStringField buf fn wt cur endPos
            pure ({ acc with context := some c }, next)
        | 3 => do
            let (v, next) ← decodeUInt32Field buf fn wt cur endPos
            pure ({ acc with version := some v }, next)
        | 4 => do
            let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
            pure ({ acc with facts := acc.facts.push f }, next)
        | 5 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ({ acc with rules := acc.rules.push r }, next)
        | 6 => do
            let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
            pure ({ acc with checks := acc.checks.push c }, next)
        | 7 => do
            let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
            pure ({ acc with scope := acc.scope.push s }, next)
        | 8 => do
            let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
            pure ({ acc with publicKeys := acc.publicKeys.push pk }, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)

def decodeBlock (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Block :=
  decodeTopLevel limits buf decodeBlockSlice

def encodeAuthorizerPolicies (ap : AuthorizerPolicies) : ByteArray :=
  let out := ap.symbols.foldl (init := ByteArray.empty) fun acc s => acc ++ fieldString 1 s
  let out := match ap.version with | none => out | some v => out ++ fieldUInt32 2 v
  let out := ap.facts.foldl (init := out) fun acc f => acc ++ fieldMessage 3 (encodeFact f)
  let out := ap.rules.foldl (init := out) fun acc r => acc ++ fieldMessage 4 (encodeRule r)
  let out := ap.checks.foldl (init := out) fun acc c => acc ++ fieldMessage 5 (encodeCheck c)
  ap.policies.foldl (init := out) fun acc p => acc ++ fieldMessage 6 (encodePolicy p)

def decodeAuthorizerPoliciesSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError AuthorizerPolicies :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 =>
      decodeFields buf pos endPos ({} : AuthorizerPolicies) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (s, next) ← decodeStringField buf fn wt cur endPos
            pure ({ acc with symbols := acc.symbols.push s }, next)
        | 2 => do
            let (v, next) ← decodeUInt32Field buf fn wt cur endPos
            pure ({ acc with version := some v }, next)
        | 3 => do
            let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
            pure ({ acc with facts := acc.facts.push f }, next)
        | 4 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ({ acc with rules := acc.rules.push r }, next)
        | 5 => do
            let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
            pure ({ acc with checks := acc.checks.push c }, next)
        | 6 => do
            let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePolicySlice depth')
            pure ({ acc with policies := acc.policies.push p }, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)

def decodeAuthorizerPolicies (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError AuthorizerPolicies :=
  decodeTopLevel limits buf decodeAuthorizerPoliciesSlice

/-! ### Third-Party Block Exchange Messages -/

def encodeThirdPartyBlockRequest (req : Protobuf.ThirdPartyBlockRequest) : ByteArray :=
  let out := match req.legacyPreviousKey with
    | none    => ByteArray.empty
    | some pk => fieldMessage 1 (encodePublicKey pk)
  let out := req.legacyPublicKeys.foldl (init := out) fun acc pk =>
    acc ++ fieldMessage 2 (encodePublicKey pk)
  out ++ fieldBytes 3 req.previousSignature

def decodeThirdPartyBlockRequestSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Protobuf.ThirdPartyBlockRequest :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (lpk?, lpks, prevSig?) ←
        decodeFields buf pos endPos (none, #[], none) fun (lp, lps, ps) fn wt cur =>
          match fn with
          | 1 => do
              let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
              pure ((some pk, lps, ps), next)
          | 2 => do
              let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
              pure ((lp, lps.push pk, ps), next)
          | 3 => do
              let (bs, next) ← decodeBytesField buf fn wt cur endPos
              pure ((lp, lps, some bs), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((lp, lps, ps), next)
      let previousSignature ← requireField "ThirdPartyBlockRequest" "previousSignature" prevSig?
      pure { legacyPreviousKey := lpk?, legacyPublicKeys := lpks, previousSignature }

def decodeThirdPartyBlockRequest (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError Protobuf.ThirdPartyBlockRequest :=
  decodeTopLevel limits buf decodeThirdPartyBlockRequestSlice

def encodeThirdPartyBlockContents (c : Crypto.ThirdPartyBlockContents) : ByteArray :=
  fieldBytes 1 c.payload ++
  fieldMessage 2 (encodeExternalSignature c.externalSignature)

def decodeThirdPartyBlockContentsSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Crypto.ThirdPartyBlockContents :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (payload?, extSig?) ←
        decodeFields buf pos endPos (none, none) fun (p, e) fn wt cur =>
          match fn with
          | 1 => do
              let (bs, next) ← decodeBytesField buf fn wt cur endPos
              pure ((some bs, e), next)
          | 2 => do
              let (es, next) ← decodeSubmessage buf fn wt cur endPos (decodeExternalSignatureSlice depth')
              pure ((p, some es), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((p, e), next)
      let payload ← requireField "ThirdPartyBlockContents" "payload" payload?
      let externalSignature ← requireField "ThirdPartyBlockContents" "externalSignature" extSig?
      pure { payload, externalSignature }

def decodeThirdPartyBlockContents (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError Crypto.ThirdPartyBlockContents :=
  decodeTopLevel limits buf decodeThirdPartyBlockContentsSlice

/-! ### Authorizer Snapshot Messages (`RunLimits`, `Origin`, `GeneratedFacts`, `SnapshotBlock`, `AuthorizerWorld`, `AuthorizerSnapshot`) -/

def encodeRunLimits (l : RunLimits) : ByteArray :=
  let base :=
    fieldVarint 1 l.maxFacts ++
    fieldVarint 2 l.maxIterations ++
    fieldVarint 3 l.maxTimeMs
  match l.maxSteps with
  | none   => base
  | some s => base ++ fieldVarint 4 s

def decodeRunLimitsSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError RunLimits := do
  let (mf?, mi?, mt?, ms?) ←
    decodeFields buf pos endPos (none, none, none, none) fun (f, i, t, s) fn wt cur =>
      match fn with
      | 1 => do
          let (v, next) ← decodeVarintField buf fn wt cur endPos
          pure ((some v, i, t, s), next)
      | 2 => do
          let (v, next) ← decodeVarintField buf fn wt cur endPos
          pure ((f, some v, t, s), next)
      | 3 => do
          let (v, next) ← decodeVarintField buf fn wt cur endPos
          pure ((f, i, some v, s), next)
      | 4 => do
          let (v, next) ← decodeVarintField buf fn wt cur endPos
          pure ((f, i, t, some v), next)
      | _ => do
          let next ← skipField depth buf fn wt cur endPos
          pure ((f, i, t, s), next)
  let maxFacts ← requireField "RunLimits" "maxFacts" mf?
  let maxIterations ← requireField "RunLimits" "maxIterations" mi?
  let maxTimeMs ← requireField "RunLimits" "maxTime" mt?
  pure { maxFacts, maxIterations, maxTimeMs, maxSteps := ms? }

def decodeRunLimits (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError RunLimits :=
  decodeTopLevel limits buf decodeRunLimitsSlice

def encodeOrigin : Origin → ByteArray
  | .authorizer => fieldMessage 1 encodeEmpty
  | .block id   => fieldUInt32 2 id.toUInt32

def decodeOriginSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Origin :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let res? ← decodeFields buf pos endPos (none : Option Origin) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let ((), next) ← decodeSubmessage buf fn wt cur endPos (decodeEmptySlice depth')
            pure (some .authorizer, next)
        | 2 => do
            let (id, next) ← decodeUInt32Field buf fn wt cur endPos
            pure (some (.block id.toNat), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      requireField "Origin" "Content" res?

def decodeOrigin (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Origin :=
  decodeTopLevel limits buf decodeOriginSlice

def encodeGeneratedFacts (gf : GeneratedFacts) : ByteArray :=
  let out := gf.origins.foldl (init := ByteArray.empty) fun acc o =>
    acc ++ fieldMessage 1 (encodeOrigin o)
  gf.facts.foldl (init := out) fun acc f => acc ++ fieldMessage 2 (encodeFact f)

def decodeGeneratedFactsSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError GeneratedFacts :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 =>
      decodeFields buf pos endPos ({} : GeneratedFacts) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (o, next) ← decodeSubmessage buf fn wt cur endPos (decodeOriginSlice depth')
            pure ({ acc with origins := acc.origins.push o }, next)
        | 2 => do
            let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
            pure ({ acc with facts := acc.facts.push f }, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)

def decodeGeneratedFacts (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError GeneratedFacts :=
  decodeTopLevel limits buf decodeGeneratedFactsSlice

def encodeSnapshotBlock (sb : SnapshotBlock) : ByteArray :=
  let out := match sb.context with | none => ByteArray.empty | some c => fieldString 1 c
  let out := match sb.version with | none => out | some v => out ++ fieldUInt32 2 v
  let out := sb.facts.foldl (init := out) fun acc f => acc ++ fieldMessage 3 (encodeFact f)
  let out := sb.rules.foldl (init := out) fun acc r => acc ++ fieldMessage 4 (encodeRule r)
  let out := sb.checks.foldl (init := out) fun acc c => acc ++ fieldMessage 5 (encodeCheck c)
  let out := sb.scope.foldl (init := out) fun acc s => acc ++ fieldMessage 6 (encodeScope s)
  match sb.externalKey with
  | none    => out
  | some pk => out ++ fieldMessage 7 (encodePublicKey pk)

def decodeSnapshotBlockSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError SnapshotBlock :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 =>
      decodeFields buf pos endPos ({} : SnapshotBlock) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (c, next) ← decodeStringField buf fn wt cur endPos
            pure ({ acc with context := some c }, next)
        | 2 => do
            let (v, next) ← decodeUInt32Field buf fn wt cur endPos
            pure ({ acc with version := some v }, next)
        | 3 => do
            let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
            pure ({ acc with facts := acc.facts.push f }, next)
        | 4 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ({ acc with rules := acc.rules.push r }, next)
        | 5 => do
            let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
            pure ({ acc with checks := acc.checks.push c }, next)
        | 6 => do
            let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
            pure ({ acc with scope := acc.scope.push s }, next)
        | 7 => do
            let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
            pure ({ acc with externalKey := some pk }, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)

def decodeSnapshotBlock (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError SnapshotBlock :=
  decodeTopLevel limits buf decodeSnapshotBlockSlice

def encodeAuthorizerWorld (w : AuthorizerWorld) : ByteArray :=
  let out := match w.version with | none => ByteArray.empty | some v => fieldUInt32 1 v
  let out := w.symbols.foldl (init := out) fun acc s => acc ++ fieldString 2 s
  let out := w.publicKeys.foldl (init := out) fun acc pk => acc ++ fieldMessage 3 (encodePublicKey pk)
  let out := w.blocks.foldl (init := out) fun acc b => acc ++ fieldMessage 4 (encodeSnapshotBlock b)
  let out := out ++ fieldMessage 5 (encodeSnapshotBlock w.authorizerBlock)
  let out := w.authorizerPolicies.foldl (init := out) fun acc p => acc ++ fieldMessage 6 (encodePolicy p)
  let out := w.generatedFacts.foldl (init := out) fun acc gf => acc ++ fieldMessage 7 (encodeGeneratedFacts gf)
  out ++ fieldVarint 8 w.iterations

def decodeAuthorizerWorldSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError AuthorizerWorld :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (ver?, syms, pks, blks, authBlk?, pols, gfs, iters?) ←
        decodeFields buf pos endPos (none, #[], #[], #[], none, #[], #[], none)
          fun (v, sy, pk, bl, ab, po, gf, it) fn wt cur =>
            match fn with
            | 1 => do
                let (v', next) ← decodeUInt32Field buf fn wt cur endPos
                pure ((some v', sy, pk, bl, ab, po, gf, it), next)
            | 2 => do
                let (s, next) ← decodeStringField buf fn wt cur endPos
                pure ((v, sy.push s, pk, bl, ab, po, gf, it), next)
            | 3 => do
                let (k, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
                pure ((v, sy, pk.push k, bl, ab, po, gf, it), next)
            | 4 => do
                let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeSnapshotBlockSlice depth')
                pure ((v, sy, pk, bl.push b, ab, po, gf, it), next)
            | 5 => do
                let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeSnapshotBlockSlice depth')
                pure ((v, sy, pk, bl, some b, po, gf, it), next)
            | 6 => do
                let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePolicySlice depth')
                pure ((v, sy, pk, bl, ab, po.push p, gf, it), next)
            | 7 => do
                let (g, next) ← decodeSubmessage buf fn wt cur endPos (decodeGeneratedFactsSlice depth')
                pure ((v, sy, pk, bl, ab, po, gf.push g, it), next)
            | 8 => do
                let (n, next) ← decodeVarintField buf fn wt cur endPos
                pure ((v, sy, pk, bl, ab, po, gf, some n), next)
            | _ => do
                let next ← skipField depth' buf fn wt cur endPos
                pure ((v, sy, pk, bl, ab, po, gf, it), next)
      let authorizerBlock ← requireField "AuthorizerWorld" "authorizerBlock" authBlk?
      let iterations ← requireField "AuthorizerWorld" "iterations" iters?
      pure {
        version := ver?, symbols := syms, publicKeys := pks, blocks := blks,
        authorizerBlock, authorizerPolicies := pols, generatedFacts := gfs, iterations
      }

def decodeAuthorizerWorld (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError AuthorizerWorld :=
  decodeTopLevel limits buf decodeAuthorizerWorldSlice

def encodeAuthorizerSnapshot (s : AuthorizerSnapshot) : ByteArray :=
  let out :=
    fieldMessage 1 (encodeRunLimits s.limits) ++
    fieldVarint 2 s.executionTime ++
    fieldMessage 3 (encodeAuthorizerWorld s.world)
  match s.elapsedSteps with
  | none   => out
  | some n => out ++ fieldVarint 4 n

def decodeAuthorizerSnapshotSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError AuthorizerSnapshot :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (lim?, execTime?, world?, steps?) ←
        decodeFields buf pos endPos (none, none, none, none) fun (l, t, w, st) fn wt cur =>
          match fn with
          | 1 => do
              let (rl, next) ← decodeSubmessage buf fn wt cur endPos (decodeRunLimitsSlice depth')
              pure ((some rl, t, w, st), next)
          | 2 => do
              let (et, next) ← decodeVarintField buf fn wt cur endPos
              pure ((l, some et, w, st), next)
          | 3 => do
              let (aw, next) ← decodeSubmessage buf fn wt cur endPos (decodeAuthorizerWorldSlice depth')
              pure ((l, t, some aw, st), next)
          | 4 => do
              let (es, next) ← decodeVarintField buf fn wt cur endPos
              pure ((l, t, w, some es), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((l, t, w, st), next)
      let limits ← requireField "AuthorizerSnapshot" "limits" lim?
      let executionTime ← requireField "AuthorizerSnapshot" "executionTime" execTime?
      let world ← requireField "AuthorizerSnapshot" "world" world?
      pure { limits, executionTime, world, elapsedSteps := steps? }

def decodeAuthorizerSnapshot (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError AuthorizerSnapshot :=
  decodeTopLevel limits buf decodeAuthorizerSnapshotSlice

end Biscuit.Format.Protobuf
