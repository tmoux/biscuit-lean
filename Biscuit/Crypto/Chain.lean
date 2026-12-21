import Biscuit.Crypto.Interface
import Biscuit.Crypto.Payload

/-! Biscuit token cryptographic structures, signature chain operations, verification,
and specification revocation identifiers. -/

namespace Biscuit.Crypto

/-- External signature carried by a third-party block (`ExternalSignature` in `schema.proto`). -/
structure ExternalSignature where
  signature : Signature
  publicKey : PublicKey
  deriving BEq

/-- A single cryptographically signed block (`SignedBlock` in `schema.proto`).
    `block` preserves raw serialized Protobuf bytes so signatures cover exact wire bytes. -/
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

/-- Request sent to an external issuer to create a third-party block (`ThirdPartyBlockRequest`
    in `schema.proto`, including legacy fields for wire compatibility). -/
structure ThirdPartyBlockRequest where
  legacyPreviousKey : Option PublicKey := none
  legacyPublicKeys  : Array PublicKey := #[]
  previousSignature : Signature
  deriving BEq

/-- Signed third-party block returned by an external issuer (`ThirdPartyBlockContents`). -/
structure ThirdPartyBlockContents where
  payload           : ByteArray
  externalSignature : ExternalSignature
  deriving BEq

def RawToken.lastBlock (tok : RawToken) : SignedBlock :=
  tok.blocks.back?.getD tok.authority

def RawToken.isSealed (tok : RawToken) : Bool :=
  match tok.proof with
  | .finalSignature _ => true
  | .nextSecret _     => false

/-- Create a new single-block Biscuit token signed by `rootSk`. -/
def createAuthority {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootSk : SecretKey) (authorityBlock : ByteArray)
    (nextAlg : Algorithm := rootSk.algorithm) (sigVersion : UInt32 := 1)
    (rootKeyId : Option UInt32 := none) : m (Except CryptoError RawToken) :=
  ExceptT.run do
    let nextKp ← ExceptT.mk (suite.keygen nextAlg)
    let payload ← ExceptT.mk (pure (Payload.blockPayload sigVersion authorityBlock nextKp.publicKey none none))
    let sig ← ExceptT.mk (suite.sign rootSk payload)
    pure {
      rootKeyId
      authority := {
        block := authorityBlock
        nextKey := nextKp.publicKey
        signature := sig
        externalSignature := none
        version := sigVersion
      }
      blocks := #[]
      proof := .nextSecret nextKp.secretKey.bytes
    }

def appendSignedBlock {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : RawToken) (blockData : ByteArray) (externalSig : Option ExternalSignature)
    (nextAlg : Algorithm) (sigVersion : UInt32) : m (Except CryptoError RawToken) :=
  ExceptT.run do
    let skBytes ← match tok.proof with
      | .nextSecret s     => pure s
      | .finalSignature _ => throw (.backendError "cannot append to a sealed token")
    let last := tok.lastBlock
    let curSk : SecretKey := { algorithm := last.nextKey.algorithm, bytes := skBytes }
    let nextKp ← ExceptT.mk (suite.keygen nextAlg)
    let payload ← ExceptT.mk (pure (Payload.blockPayload sigVersion blockData nextKp.publicKey
      (some last.signature) (externalSig.map (·.signature))))
    let sig ← ExceptT.mk (suite.sign curSk payload)
    pure {
      tok with
      blocks := tok.blocks.push {
        block := blockData
        nextKey := nextKp.publicKey
        signature := sig
        externalSignature := externalSig
        version := sigVersion
      }
      proof := .nextSecret nextKp.secretKey.bytes
    }

/-- Offline-attenuate an unsealed token by appending a new block signed with a fresh ephemeral keypair. -/
def appendBlock {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : RawToken) (blockData : ByteArray)
    (nextAlg : Algorithm := tok.lastBlock.nextKey.algorithm) (sigVersion : UInt32 := 1) :
    m (Except CryptoError RawToken) :=
  appendSignedBlock suite tok blockData none nextAlg sigVersion

/-- Extract the previous block signature for a third-party block request (rejects sealed tokens). -/
def createThirdPartyRequest (tok : RawToken) : Except CryptoError ThirdPartyBlockRequest :=
  if tok.isSealed then
    .error (.backendError "cannot create third-party request for a sealed token")
  else
    .ok { previousSignature := tok.lastBlock.signature }

/-- Sign `blockData` with `externalSk` over `externalPayloadV1` bound to `req.previousSignature`. -/
def createThirdPartyBlock {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (req : ThirdPartyBlockRequest) (externalSk : SecretKey) (blockData : ByteArray) :
    m (Except CryptoError ThirdPartyBlockContents) :=
  ExceptT.run do
    if req.previousSignature.isEmpty then
      throw (.backendError "missing previousSignature in third-party request")
    let externalPk ← ExceptT.mk (pure (suite.publicFromSk externalSk))
    let extPayload := Payload.externalPayloadV1 blockData req.previousSignature
    let extSig ← ExceptT.mk (suite.sign externalSk extPayload)
    pure {
      payload := blockData
      externalSignature := { signature := extSig, publicKey := externalPk }
    }

/-- Verify a third-party block's external signature against the token tail and bind it via a v1 block signature. -/
def appendThirdPartyBlock {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : RawToken) (contents : ThirdPartyBlockContents)
    (expectedExternalPk : Option PublicKey := none)
    (nextAlg : Algorithm := tok.lastBlock.nextKey.algorithm) :
    m (Except CryptoError RawToken) :=
  ExceptT.run do
    if tok.isSealed then
      throw (.backendError "cannot append to a sealed token")
    let ext := contents.externalSignature
    if let some expectedPk := expectedExternalPk then
      if ext.publicKey != expectedPk then
        throw .keyPairMismatch
    let extPayload := Payload.externalPayloadV1 contents.payload tok.lastBlock.signature
    let extOk ← ExceptT.mk (pure (suite.verify ext.publicKey extPayload ext.signature))
    if !extOk then
      throw (.invalidExternalSignature (tok.blocks.size + 1))
    ExceptT.mk (appendSignedBlock suite tok contents.payload (some ext) nextAlg 1)

/-- Seal an unsealed token by replacing `Proof.nextSecret` with `Proof.finalSignature`. -/
def «seal» {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : RawToken) : m (Except CryptoError RawToken) :=
  ExceptT.run do
    let skBytes ← match tok.proof with
      | .nextSecret s     => pure s
      | .finalSignature _ => throw (.backendError "token is already sealed")
    let last := tok.lastBlock
    let curSk : SecretKey := { algorithm := last.nextKey.algorithm, bytes := skBytes }
    let sealMsg := Payload.sealPayload last.block last.nextKey last.signature
    let finalSig ← ExceptT.mk (suite.sign curSk sealMsg)
    pure { tok with proof := .finalSignature finalSig }

/-- Verify the entire cryptographic signature chain of `tok` against `rootPk`. -/
def verifyChain {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootPk : PublicKey) (tok : RawToken) (allowSealed : Bool := true) :
    Except CryptoError Unit := do
  if !allowSealed && tok.isSealed then
    throw (.backendError "sealed tokens are not allowed")
  if tok.authority.externalSignature.isSome then
    throw .authorityCannotHaveExternalSignature
  let authPayload ← Payload.blockPayload tok.authority.version
      tok.authority.block tok.authority.nextKey none
      (tok.authority.externalSignature.map (·.signature))
  let authOk ← suite.verify rootPk authPayload tok.authority.signature
  if !authOk then
    throw (.invalidSignature 0)

  let mut curPk := tok.authority.nextKey
  let mut curSig := tok.authority.signature
  let mut lastBlock := tok.authority
  for h : i in [0 : tok.blocks.size] do
    let blk := tok.blocks[i]
    let blkIdx := i + 1
    let payload ← Payload.blockPayload blk.version blk.block blk.nextKey
      (some curSig) (blk.externalSignature.map (·.signature))
    if let some ext := blk.externalSignature then
      let extPayload := Payload.externalPayloadV1 blk.block curSig
      let extOk ← suite.verify ext.publicKey extPayload ext.signature
      if !extOk then
        throw (.invalidExternalSignature blkIdx)
    let ok ← suite.verify curPk payload blk.signature
    if !ok then
      throw (.invalidSignature blkIdx)
    curPk := blk.nextKey
    curSig := blk.signature
    lastBlock := blk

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

/-- Compute the other valid `(r, n - s)` ASN.1 DER form of an ECDSA signature. -/
def malleateEcdsaSignature (alg : Algorithm) (sig : Signature) : Option Signature :=
  (ecdsaOtherForm alg sig).toOption

/-- Compute specification revocation identifiers: every block's raw signature in block order,
    followed by the `(r, n - s)` malleated form of each ECDSA block signature in block order. -/
def revocationIds (tok : RawToken) (rootAlg : Option Algorithm := none) : Array ByteArray := Id.run do
  let mut ids : Array ByteArray := #[tok.authority.signature]
  for blk in tok.blocks do
    ids := ids.push blk.signature
  let authAlt := match rootAlg with
    | some alg => malleateEcdsaSignature alg tok.authority.signature
    | none     =>
        malleateEcdsaSignature .secp256r1 tok.authority.signature <|>
        malleateEcdsaSignature .secp384r1 tok.authority.signature
  if let some alt := authAlt then
    ids := ids.push alt
  let mut prevAlg := tok.authority.nextKey.algorithm
  for blk in tok.blocks do
    if let some alt := malleateEcdsaSignature prevAlg blk.signature then
      ids := ids.push alt
    prevAlg := blk.nextKey.algorithm
  ids

end Biscuit.Crypto
