/-
  Biscuit/Crypto/Payload.lean

  Exact byte-level signed-payload framing from Eclipse Biscuit `SPECIFICATIONS.md`:
  * Block signature payload v0 (deprecated legacy format, still supported for verification)
  * Block signature payload v1 (current domain-separated format, mandatory for 3rd-party blocks)
  * External signature payload v1 (`\0EXTERNAL\0` bound to `\0PREVSIG\0`)
  * Sealing signature payload (`data_n ‖ alg_{n+1} ‖ pk_{n+1} ‖ sig_n`)
-/
import Biscuit.Crypto.Interface

namespace Biscuit.Crypto.Payload

/-- Encode a `UInt32` in little-endian 4-byte order. -/
def u32ToLeBytes (v : UInt32) : ByteArray :=
  ByteArray.mk #[
    (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8
  ]

/-- Build an ASCII domain-separation tag `\0TAG\0`. -/
private def sepTag (name : String) : ByteArray :=
  let zero := ByteArray.mk #[0]
  zero ++ name.toUTF8 ++ zero

def tagBlock       : ByteArray := sepTag "BLOCK"
def tagExternal    : ByteArray := sepTag "EXTERNAL"
def tagVersion     : ByteArray := sepTag "VERSION"
def tagPayload     : ByteArray := sepTag "PAYLOAD"
def tagAlgorithm   : ByteArray := sepTag "ALGORITHM"
def tagNextKey     : ByteArray := sepTag "NEXTKEY"
def tagPrevSig     : ByteArray := sepTag "PREVSIG"
def tagExternalSig : ByteArray := sepTag "EXTERNALSIG"

/-- Block signature payload v0 (deprecated legacy format):
    `data ‖ (externalSig?) ‖ nextKey.bytes ‖ le32(nextKey.algorithm)` -/
def blockPayloadV0 (blockData : ByteArray) (nextKey : PublicKey)
    (externalSig : Option Signature) : ByteArray :=
  let withExt := match externalSig with
    | none     => blockData
    | some sig => blockData ++ sig
  withExt ++ nextKey.bytes ++ nextKey.algorithm.toLeBytes

/-- Block signature payload v1 (current domain-separated format):
    `\0BLOCK\0 ‖ \0VERSION\0 ‖ le32(1) ‖ \0PAYLOAD\0 ‖ data ‖ \0ALGORITHM\0 ‖ le32(alg)`
    `‖ \0NEXTKEY\0 ‖ nextKey.bytes`
    `‖ (if attenuation: \0PREVSIG\0 ‖ prevSig)`
    `‖ (if externalSig: \0EXTERNALSIG\0 ‖ externalSig)` -/
def blockPayloadV1 (blockData : ByteArray) (nextKey : PublicKey)
    (prevSig : Option Signature) (externalSig : Option Signature) : ByteArray :=
  let base :=
    tagBlock ++
    tagVersion ++ u32ToLeBytes 1 ++
    tagPayload ++ blockData ++
    tagAlgorithm ++ nextKey.algorithm.toLeBytes ++
    tagNextKey ++ nextKey.bytes
  let withPrev := match prevSig with
    | none    => base
    | some ps => base ++ tagPrevSig ++ ps
  match externalSig with
  | none    => withPrev
  | some es => withPrev ++ tagExternalSig ++ es

/-- Select v0 or v1 block payload according to `SignedBlock.version` (default 0). -/
def blockPayload (sigVersion : UInt32) (blockData : ByteArray) (nextKey : PublicKey)
    (prevSig : Option Signature) (externalSig : Option Signature) : Except CryptoError ByteArray :=
  match sigVersion with
  | 0 =>
      match externalSig with
      | some _ => .error .thirdPartyRequiresV1Signature
      | none   => .ok (blockPayloadV0 blockData nextKey none)
  | 1 => .ok (blockPayloadV1 blockData nextKey prevSig externalSig)
  | v => .error (.backendError s!"unsupported SignedBlock signature version: {v}")

/-- External signature payload v1 (for third-party blocks):
    `\0EXTERNAL\0 ‖ \0VERSION\0 ‖ le32(1) ‖ \0PAYLOAD\0 ‖ data ‖ \0PREVSIG\0 ‖ prevSig` -/
def externalPayloadV1 (blockData : ByteArray) (prevSig : Signature) : ByteArray :=
  tagExternal ++
  tagVersion ++ u32ToLeBytes 1 ++
  tagPayload ++ blockData ++
  tagPrevSig ++ prevSig

/-- Sealing final signature payload (signs the last block and its signature):
    `data_n ‖ le32(alg_{n+1}) ‖ pk_{n+1} ‖ sig_n` -/
def sealPayload (lastBlockData : ByteArray) (lastNextKey : PublicKey)
    (lastSig : Signature) : ByteArray :=
  lastBlockData ++ lastNextKey.algorithm.toLeBytes ++ lastNextKey.bytes ++ lastSig

end Biscuit.Crypto.Payload
