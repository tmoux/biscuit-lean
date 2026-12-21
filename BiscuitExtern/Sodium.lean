import Biscuit.Crypto.Interface

/-! `libsodium` FFI bindings for RFC 8032 Ed25519. -/

namespace BiscuitExtern.Sodium

open Biscuit.Crypto

def backendName : String := "libsodium (Ed25519 RFC 8032)"

@[extern "biscuit_ed25519_keygen"]
private opaque rawKeygen : IO (ByteArray × ByteArray)

@[extern "biscuit_ed25519_public_from_sk"]
private opaque rawPublicFromSk (seed : @& ByteArray) : Except String ByteArray

@[extern "biscuit_ed25519_sign"]
private opaque rawSign (seed : @& ByteArray) (msg : @& ByteArray) : IO ByteArray

@[extern "biscuit_ed25519_verify"]
private opaque rawVerify (pk : @& ByteArray) (msg : @& ByteArray) (sig : @& ByteArray) : Except String Bool

def keygen : IO (Except CryptoError KeyPair) := do
  try
    let (pkBytes, skBytes) ← rawKeygen
    return .ok {
      publicKey := { algorithm := .ed25519, bytes := pkBytes }
      secretKey := { algorithm := .ed25519, bytes := skBytes }
    }
  catch e =>
    return .error (.backendError e.toString)

def publicFromSk (sk : SecretKey) : Except CryptoError PublicKey := do
  if sk.algorithm != .ed25519 then
    throw (.unsupportedAlgorithm sk.algorithm)
  validateSecretKey sk
  match rawPublicFromSk sk.bytes with
  | .ok pkBytes => return { algorithm := .ed25519, bytes := pkBytes }
  | .error msg  => throw (.backendError msg)

def sign (sk : SecretKey) (msg : ByteArray) : IO (Except CryptoError Signature) := do
  if sk.algorithm != .ed25519 then
    return .error (.unsupportedAlgorithm sk.algorithm)
  match validateSecretKey sk with
  | .error e => return .error e
  | .ok () =>
      try
        return .ok (← rawSign sk.bytes msg)
      catch e =>
        return .error (.backendError e.toString)

def verify (pk : PublicKey) (msg : ByteArray) (sig : Signature) : Except CryptoError Bool := do
  if pk.algorithm != .ed25519 then
    throw (.unsupportedAlgorithm pk.algorithm)
  validatePublicKey pk
  validateSignature .ed25519 sig
  match rawVerify pk.bytes msg sig with
  | .ok ok     => return ok
  | .error msg => throw (.backendError msg)

end BiscuitExtern.Sodium
