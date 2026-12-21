/-! Signature algorithms, keys, errors, and the `SignatureSuite` interface. -/

namespace Biscuit.Crypto

/-- Signature algorithms defined in `schema.proto` (`PublicKey.Algorithm`). -/
inductive Algorithm where
  | ed25519   -- = 0 (RFC 8032)
  | secp256r1 -- = 1 (SEC2v2 P-256 + SHA-256)
  | secp384r1 -- = 2 (SEC2v2 P-384 + SHA-384)
  deriving Repr, DecidableEq, BEq

namespace Algorithm

/-- Protobuf enum wire tag and little-endian 32-bit algorithm identifier. -/
def toUInt32 : Algorithm → UInt32
  | .ed25519   => 0
  | .secp256r1 => 1
  | .secp384r1 => 2

def ofUInt32? : UInt32 → Option Algorithm
  | 0 => some .ed25519
  | 1 => some .secp256r1
  | 2 => some .secp384r1
  | _ => none

/-- Little-endian 4-byte encoding used in Biscuit v0/v1 signed payloads. -/
def toLeBytes (alg : Algorithm) : ByteArray :=
  let v := alg.toUInt32
  ByteArray.mk #[
    (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8
  ]

end Algorithm

/-- Algorithm-tagged public key (`PublicKey` message in `schema.proto`). -/
structure PublicKey where
  algorithm : Algorithm
  bytes     : ByteArray
  deriving BEq

/-- Algorithm-tagged private key (`nextSecret` uses the algorithm of the last block's `nextKey`). -/
structure SecretKey where
  algorithm : Algorithm
  bytes     : ByteArray

/-- Ephemeral or root key pair. -/
structure KeyPair where
  publicKey : PublicKey
  secretKey : SecretKey

/-- Raw signature bytes (64-byte `R ‖ S` for Ed25519; ASN.1 DER `(r, s)` for ECDSA). -/
abbrev Signature := ByteArray

/-- Cryptographic error taxonomy. -/
inductive CryptoError where
  | invalidKeyFormat (alg : Algorithm) (reason : String)
  | invalidSignatureFormat (alg : Algorithm) (reason : String)
  | invalidSignature (blockIndex : Nat)
  | invalidExternalSignature (blockIndex : Nat)
  | invalidFinalSignature
  | keyPairMismatch
  | authorityCannotHaveExternalSignature
  | thirdPartyRequiresV1Signature
  | unsupportedAlgorithm (alg : Algorithm)
  | backendError (msg : String)
  deriving Repr, BEq

/-- Signature operations parameterized by monad `m`. -/
structure SignatureSuite (m : Type → Type) [Monad m] where
  /-- Generate a fresh random key pair for the requested algorithm. -/
  keygen       : Algorithm → m (Except CryptoError KeyPair)
  /-- Derive the canonical public key corresponding to a secret key. -/
  publicFromSk : SecretKey → Except CryptoError PublicKey
  /-- Sign a framed payload message under `sk`. -/
  sign         : SecretKey → ByteArray → m (Except CryptoError Signature)
  /-- Verify `sig` over `msg` under `pk` (for ECDSA, must accept both low-s and high-s). -/
  verify       : PublicKey → ByteArray → Signature → Except CryptoError Bool
  /-- SHA-256 hash used to compute block revocation identifiers. -/
  sha256       : ByteArray → ByteArray

end Biscuit.Crypto
