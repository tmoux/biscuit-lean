import Biscuit.Format.Protobuf.Wire

/-! Proto2 wire encoders and decoders for Biscuit token wrapper messages. -/

namespace Biscuit.Format.Protobuf

open Biscuit.Crypto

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


end Biscuit.Format.Protobuf
