/-! Signature algorithms, keys, errors, strict format validation, and `SignatureSuite`. -/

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

/-- Expected encoded public key byte length per Biscuit `SPECIFICATIONS.md`. -/
def publicKeySize : Algorithm → Nat
  | .ed25519   => 32
  | .secp256r1 => 33
  | .secp384r1 => 49

/-- Expected encoded secret key byte length per Biscuit `SPECIFICATIONS.md`. -/
def secretKeySize : Algorithm → Nat
  | .ed25519   => 32
  | .secp256r1 => 32
  | .secp384r1 => 48

/-- Group order `n` of SEC2v2 `secp256r1` (NIST P-256). -/
def secp256r1Order : Nat :=
  0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551

/-- Group order `n` of SEC2v2 `secp384r1` (NIST P-384). -/
def secp384r1Order : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973

/-- Subgroup order `n` for ECDSA algorithms (`none` for Ed25519). -/
def ecdsaOrder? : Algorithm → Option Nat
  | .ed25519   => none
  | .secp256r1 => some secp256r1Order
  | .secp384r1 => some secp384r1Order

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
  deriving BEq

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

/-- Decode a big-endian unsigned integer from `bs[start..stop)`. -/
def beBytesToNatRange (bs : ByteArray) (start stop : Nat) : Nat := Id.run do
  let mut acc : Nat := 0
  for i in [start : stop] do
    acc := (acc <<< 8) ||| (bs.get! i).toNat
  return acc

/-- Decode a big-endian unsigned integer from a `ByteArray`. -/
def beBytesToNat (bs : ByteArray) : Nat :=
  beBytesToNatRange bs 0 bs.size

private def natToMinimalBeBytesAux (n : Nat) (acc : List UInt8) : List UInt8 :=
  if h : n == 0 then
    acc
  else
    have : n / 256 < n := Nat.div_lt_self (Nat.pos_of_ne_zero (by simpa using h)) (by decide)
    natToMinimalBeBytesAux (n / 256) ((n % 256).toUInt8 :: acc)
termination_by n

/-- Encode a `Nat` to minimal big-endian bytes (at least 1 byte). -/
def natToMinimalBeBytes (n : Nat) : ByteArray :=
  if n == 0 then ByteArray.mk #[0]
  else ByteArray.mk (natToMinimalBeBytesAux n []).toArray

/-- Strict X.690 DER length decoder returning `(length, nextOffset)`. -/
private def parseDerLength (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  if pos ≥ bs.size then failure
  let b0 := bs.get! pos
  if b0 < 0x80 then
    return (b0.toNat, pos + 1)
  else
    let numBytes := (b0 &&& 0x7F).toNat
    if numBytes == 0 || numBytes > 4 || pos + 1 + numBytes > bs.size then
      failure
    if bs.get! (pos + 1) == 0 then
      failure
    let len := beBytesToNatRange bs (pos + 1) (pos + 1 + numBytes)
    if len < 0x80 then failure
    return (len, pos + 1 + numBytes)

/-- Strict X.690 DER positive `INTEGER` decoder returning `(value, nextOffset)`. -/
private def parseDerPositiveInt (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  if pos ≥ bs.size || bs.get! pos != 0x02 then failure
  let (len, start) ← parseDerLength bs (pos + 1)
  if len == 0 || start + len > bs.size then failure
  let b0 := bs.get! start
  if b0 ≥ 0x80 then failure
  if len > 1 && b0 == 0x00 && bs.get! (start + 1) < 0x80 then failure
  let v := beBytesToNatRange bs start (start + len)
  if v == 0 then failure
  return (v, start + len)

private def encodeDerLength (len : Nat) : ByteArray :=
  if len < 0x80 then
    ByteArray.mk #[len.toUInt8]
  else
    let lenBytes := natToMinimalBeBytes len
    ByteArray.mk #[(0x80 ||| lenBytes.size).toUInt8] ++ lenBytes

private def encodeDerPositiveInt (v : Nat) : ByteArray :=
  let raw := natToMinimalBeBytes v
  let body := if raw.get! 0 ≥ 0x80 then ByteArray.mk #[0] ++ raw else raw
  ByteArray.mk #[0x02] ++ encodeDerLength body.size ++ body

/-- Encode ECDSA `(r, s)` into canonical ASN.1 DER (`ECDSA-Sig-Value`). -/
def encodeDerEcdsaSig (r s : Nat) : Signature :=
  let body := encodeDerPositiveInt r ++ encodeDerPositiveInt s
  ByteArray.mk #[0x30] ++ encodeDerLength body.size ++ body

/-- Strictly decode and range-check an ASN.1 DER ECDSA `(r, s)` signature (`1 ≤ r, s < n`). -/
def decodeDerEcdsaSig (alg : Algorithm) (sig : Signature) : Except CryptoError (Nat × Nat) := do
  let some n := alg.ecdsaOrder?
    | throw (.unsupportedAlgorithm alg)
  if sig.size < 8 || sig.get! 0 != 0x30 then
    throw (.invalidSignatureFormat alg "expected ASN.1 DER SEQUENCE")
  let some (seqLen, pos1) := parseDerLength sig 1
    | throw (.invalidSignatureFormat alg "invalid ASN.1 DER SEQUENCE length")
  if pos1 + seqLen != sig.size then
    throw (.invalidSignatureFormat alg "ASN.1 DER SEQUENCE length mismatch")
  let some (r, pos2) := parseDerPositiveInt sig pos1
    | throw (.invalidSignatureFormat alg "invalid ASN.1 DER integer r")
  let some (s, pos3) := parseDerPositiveInt sig pos2
    | throw (.invalidSignatureFormat alg "invalid ASN.1 DER integer s")
  if pos3 != sig.size then
    throw (.invalidSignatureFormat alg "trailing bytes in ASN.1 DER signature")
  if r == 0 || r ≥ n || s == 0 || s ≥ n then
    throw (.invalidSignatureFormat alg "ECDSA scalar out of curve order range")
  return (r, s)

/-- Compute the malleated counterpart `(r, n - s)` of an ECDSA DER signature (for revocation IDs). -/
def ecdsaOtherForm (alg : Algorithm) (sig : Signature) : Except CryptoError Signature := do
  let some n := alg.ecdsaOrder?
    | throw (.unsupportedAlgorithm alg)
  let (r, s) ← decodeDerEcdsaSig alg sig
  return encodeDerEcdsaSig r (n - s)

/-- Normalize an ECDSA DER signature to canonical low-`s` form (`s ≤ n / 2`). -/
def ecdsaNormalizeLowS (alg : Algorithm) (sig : Signature) : Except CryptoError Signature := do
  let some n := alg.ecdsaOrder?
    | throw (.unsupportedAlgorithm alg)
  let (r, s) ← decodeDerEcdsaSig alg sig
  let sLow := if s > n / 2 then n - s else s
  return encodeDerEcdsaSig r sLow

/-- Validate public key wire format per Biscuit `SPECIFICATIONS.md`. -/
def validatePublicKey (pk : PublicKey) : Except CryptoError Unit := do
  let expected := pk.algorithm.publicKeySize
  if pk.bytes.size != expected then
    throw (.invalidKeyFormat pk.algorithm s!"expected {expected}-byte public key, got {pk.bytes.size}")
  match pk.algorithm with
  | .ed25519 => pure ()
  | .secp256r1 | .secp384r1 =>
      let prefixByte := pk.bytes.get! 0
      if prefixByte != 0x02 && prefixByte != 0x03 then
        throw (.invalidKeyFormat pk.algorithm "SEC1 compressed public key must start with 0x02 or 0x03")

/-- Validate secret key wire format (and ECDSA scalar range `1 ≤ d < n`) per `SPECIFICATIONS.md`. -/
def validateSecretKey (sk : SecretKey) : Except CryptoError Unit := do
  let expected := sk.algorithm.secretKeySize
  if sk.bytes.size != expected then
    throw (.invalidKeyFormat sk.algorithm s!"expected {expected}-byte secret key, got {sk.bytes.size}")
  match sk.algorithm.ecdsaOrder? with
  | none => pure ()
  | some n =>
      let d := beBytesToNat sk.bytes
      if d == 0 || d ≥ n then
        throw (.invalidKeyFormat sk.algorithm "ECDSA secret scalar out of range [1, n-1]")

/-- Validate signature wire format per Biscuit `SPECIFICATIONS.md`. -/
def validateSignature (alg : Algorithm) (sig : Signature) : Except CryptoError Unit :=
  match alg with
  | .ed25519 =>
      if sig.size == 64 then .ok ()
      else .error (.invalidSignatureFormat alg s!"expected 64-byte Ed25519 signature, got {sig.size}")
  | .secp256r1 | .secp384r1 => do
      let _ ← decodeDerEcdsaSig alg sig
      pure ()

def PublicKey.validate (pk : PublicKey) : Except CryptoError Unit := validatePublicKey pk
def SecretKey.validate (sk : SecretKey) : Except CryptoError Unit := validateSecretKey sk
def Algorithm.validateSignature (alg : Algorithm) (sig : Signature) : Except CryptoError Unit :=
  Biscuit.Crypto.validateSignature alg sig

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
  /-- SHA-256 cryptographic hash function. -/
  sha256       : ByteArray → ByteArray

end Biscuit.Crypto
