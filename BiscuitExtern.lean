import BiscuitExtern.Sodium
import BiscuitExtern.OpenSSL

/-! Native `SignatureSuite IO` combining `libsodium` (Ed25519) and `OpenSSL` (ECDSA + SHA-256). -/

namespace BiscuitExtern

open Biscuit.Crypto

def suite : SignatureSuite IO where
  keygen
    | .ed25519 => Sodium.keygen
    | alg      => OpenSSL.keygen alg
  publicFromSk sk :=
    match sk.algorithm with
    | .ed25519 => Sodium.publicFromSk sk
    | _        => OpenSSL.publicFromSk sk
  sign sk msg :=
    match sk.algorithm with
    | .ed25519 => Sodium.sign sk msg
    | _        => OpenSSL.sign sk msg
  verify pk msg sig :=
    match pk.algorithm with
    | .ed25519 => Sodium.verify pk msg sig
    | _        => OpenSSL.verify pk msg sig
  sha256 := OpenSSL.sha256

end BiscuitExtern
