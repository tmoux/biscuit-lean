import Biscuit.Crypto.Interface

/-! `OpenSSL libcrypto` FFI bindings for ECDSA (`secp256r1`, `secp384r1`) and SHA-256. -/

namespace BiscuitExtern.OpenSSL

open Biscuit.Crypto

def backendName : String := "OpenSSL libcrypto (ECDSA secp256r1/secp384r1 + SHA-256)"

@[extern "biscuit_ecdsa_keygen"]
private opaque rawEcdsaKeygen (curveId : UInt8) : IO (ByteArray × ByteArray)

@[extern "biscuit_ecdsa_public_from_sk"]
private opaque rawEcdsaPublicFromSk (curveId : UInt8) (sk : @& ByteArray) : Except String ByteArray

@[extern "biscuit_ecdsa_sign"]
private opaque rawEcdsaSign (curveId : UInt8) (sk : @& ByteArray) (msg : @& ByteArray) : IO ByteArray

@[extern "biscuit_ecdsa_verify"]
private opaque rawEcdsaVerify (curveId : UInt8) (pk : @& ByteArray) (msg : @& ByteArray)
    (sig : @& ByteArray) : Except String Bool

@[extern "biscuit_sha256"]
opaque sha256 (data : @& ByteArray) : ByteArray

private def curveIdOf : Algorithm → Except CryptoError UInt8
  | .secp256r1 => .ok 1
  | .secp384r1 => .ok 2
  | alg        => .error (.unsupportedAlgorithm alg)

def keygen (alg : Algorithm) : IO (Except CryptoError KeyPair) := do
  match curveIdOf alg with
  | .error e => return .error e
  | .ok cid =>
      try
        let (pkBytes, skBytes) ← rawEcdsaKeygen cid
        return .ok {
          publicKey := { algorithm := alg, bytes := pkBytes }
          secretKey := { algorithm := alg, bytes := skBytes }
        }
      catch e =>
        return .error (.backendError e.toString)

def publicFromSk (sk : SecretKey) : Except CryptoError PublicKey := do
  let cid ← curveIdOf sk.algorithm
  validateSecretKey sk
  match rawEcdsaPublicFromSk cid sk.bytes with
  | .ok pkBytes => return { algorithm := sk.algorithm, bytes := pkBytes }
  | .error msg  => throw (.invalidKeyFormat sk.algorithm msg)

def sign (sk : SecretKey) (msg : ByteArray) : IO (Except CryptoError Signature) := do
  match curveIdOf sk.algorithm with
  | .error e => return .error e
  | .ok cid =>
      match validateSecretKey sk with
      | .error e => return .error e
      | .ok () =>
          try
            return .ok (← rawEcdsaSign cid sk.bytes msg)
          catch e =>
            return .error (.backendError e.toString)

def verify (pk : PublicKey) (msg : ByteArray) (sig : Signature) : Except CryptoError Bool := do
  let cid ← curveIdOf pk.algorithm
  validatePublicKey pk
  validateSignature pk.algorithm sig
  match rawEcdsaVerify cid pk.bytes msg sig with
  | .ok ok     => return ok
  | .error msg =>
      if msg == "invalid ECDSA public key" then
        throw (.invalidKeyFormat pk.algorithm msg)
      else
        throw (.backendError msg)

end BiscuitExtern.OpenSSL
