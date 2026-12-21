import Biscuit.Crypto.Interface
import Biscuit.Crypto.Payload

/-! Biscuit token structures (`SignedBlock`, `ExternalSignature`, `Proof`, `RawToken`)
and signature chain verification (`verifyChain`). -/

namespace Biscuit.Crypto

/-- External signature carried by a third-party block (`ExternalSignature` in `schema.proto`). -/
structure ExternalSignature where
  signature : Signature
  publicKey : PublicKey
  deriving BEq

/-- A single cryptographically signed block in a Biscuit token (`SignedBlock` in `schema.proto`).
    `block` is preserved as raw serialized Protobuf bytes so verification covers exact wire bytes. -/
structure SignedBlock where
  block             : ByteArray
  nextKey           : PublicKey
  signature         : Signature
  externalSignature : Option ExternalSignature := none
  version           : UInt32 := 1
  deriving BEq

/-- Tail proof of a Biscuit token (`Proof` in `schema.proto`). -/
inductive Proof where
  | nextSecret     (secret : ByteArray)
  | finalSignature (sig    : Signature)
  deriving BEq

/-- Wire-level Biscuit token before Datalog decoding (`Biscuit` in `schema.proto`). -/
structure RawToken where
  rootKeyId : Option UInt32 := none
  authority : SignedBlock
  blocks    : Array SignedBlock := #[]
  proof     : Proof
  deriving BEq

/-- Verify the entire cryptographic signature chain of `tok` against `rootPk`,
    using any `SignatureSuite m` backend. -/
def verifyChain {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootPk : PublicKey) (tok : RawToken) : Except CryptoError Unit := do
  -- 1. Authority block cannot carry an external signature (per spec).
  if tok.authority.externalSignature.isSome then
    throw .authorityCannotHaveExternalSignature
  let authPayload ← Payload.blockPayload tok.authority.version
      tok.authority.block tok.authority.nextKey none none
  let authOk ← suite.verify rootPk authPayload tok.authority.signature
  if !authOk then
    throw (.invalidSignature 0)

  -- 2. Walk attenuation & third-party blocks, chaining `nextKey` and `prevSig`.
  let mut curPk  := tok.authority.nextKey
  let mut curSig := tok.authority.signature
  let mut lastBlock := tok.authority
  for h : i in [0 : tok.blocks.size] do
    let blk := tok.blocks[i]
    let blkIdx := i + 1
    let extSigBytes? ← match blk.externalSignature with
      | none => pure none
      | some ext =>
          if blk.version < 1 then
            throw .thirdPartyRequiresV1Signature
          let extPayload := Payload.externalPayloadV1 blk.block curSig
          let extOk ← suite.verify ext.publicKey extPayload ext.signature
          if !extOk then
            throw (.invalidExternalSignature blkIdx)
          pure (some ext.signature)
    let payload ← Payload.blockPayload blk.version blk.block blk.nextKey (some curSig) extSigBytes?
    let ok ← suite.verify curPk payload blk.signature
    if !ok then
      throw (.invalidSignature blkIdx)
    curPk := blk.nextKey
    curSig := blk.signature
    lastBlock := blk

  -- 3. Verify tail Proof (`NextSecret` keypair consistency or `FinalSignature`).
  match tok.proof with
  | .nextSecret skBytes =>
      let derivedPk ← suite.publicFromSk { algorithm := curPk.algorithm, bytes := skBytes }
      if derivedPk != curPk then
        throw .keyPairMismatch
  | .finalSignature finalSig =>
      let sealMsg := Payload.sealPayload lastBlock.block curPk curSig
      let sealOk ← suite.verify curPk sealMsg finalSig
      if !sealOk then
        throw .invalidFinalSignature

end Biscuit.Crypto
