import Biscuit.Crypto.Interface

/-! `OpenSSL libcrypto` FFI bindings for ECDSA (`secp256r1`, `secp384r1`) and SHA-256. -/

namespace BiscuitExtern.OpenSSL

/-- Planned ECDSA P-256/P-384 & SHA-256 bindings against `OpenSSL libcrypto`. -/
def backendName : String := "OpenSSL libcrypto (ECDSA secp256r1/secp384r1 + SHA-256)"

end BiscuitExtern.OpenSSL
