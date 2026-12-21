import Biscuit.Crypto.Chain

/-! Proto2 wire codec for `spec/schema.proto`. -/

namespace Biscuit.Format.Protobuf

/-- Protobuf wire type tags (Proto2 specification). -/
inductive WireType where
  | varint          -- 0
  | fixed64         -- 1
  | lengthDelimited -- 2
  | startGroup      -- 3 (deprecated)
  | endGroup        -- 4 (deprecated)
  | fixed32         -- 5
  deriving Repr, DecidableEq, BEq

inductive DecodeError where
  | unexpectedEof
  | malformedVarint
  | unknownWireType (tag : UInt8)
  | missingRequiredField (message field : String)
  | invalidEnumValue (enumName : String) (val : UInt64)
  | invalidUtf8
  | depthLimitExceeded
  | trailingBytes
  deriving Repr, BEq

/-- Encode an unsigned 64-bit integer as a Protobuf base-128 varint. -/
partial def encodeVarint (n : UInt64) : ByteArray :=
  let rec loop (v : UInt64) (acc : ByteArray) : ByteArray :=
    if v < 0x80 then
      acc.push v.toUInt8
    else
      let byte := ((v &&& 0x7F) ||| 0x80).toUInt8
      loop (v >>> 7) (acc.push byte)
  loop n ByteArray.empty

/-- Decode a base-128 varint starting at offset `pos`, returning `(value, nextPos)`. -/
def decodeVarint (buf : ByteArray) (pos : Nat) : Except DecodeError (UInt64 × Nat) :=
  let rec loop (fuel : Nat) (idx : Nat) (shift : UInt64) (acc : UInt64) :
      Except DecodeError (UInt64 × Nat) :=
    match fuel with
    | 0 => .error .malformedVarint
    | fuel' + 1 =>
        if h : idx < buf.size then
          let b := buf[idx]
          let low := (b &&& 0x7F).toUInt64
          let acc' := acc ||| (low <<< shift)
          if (b &&& 0x80) == 0 then
            .ok (acc', idx + 1)
          else
            loop fuel' (idx + 1) (shift + 7) acc'
        else
          .error .unexpectedEof
  loop 10 pos 0 0

end Biscuit.Format.Protobuf
