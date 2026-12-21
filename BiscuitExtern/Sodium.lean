import Biscuit.Crypto.Interface

/-! `libsodium` FFI bindings for RFC 8032 Ed25519. -/

namespace BiscuitExtern.Sodium

/-- Planned Ed25519 keygen/sign/verify bindings against `libsodium` (`c/biscuit_crypto_ffi.c`). -/
def backendName : String := "libsodium (Ed25519 RFC 8032)"

end BiscuitExtern.Sodium
