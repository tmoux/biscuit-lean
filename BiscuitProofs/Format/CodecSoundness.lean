import BiscuitProofs.Format.WirePrimitives
import BiscuitProofs.Format.MessageRoundtrip
import BiscuitProofs.Format.SymbolTableSoundness
import BiscuitProofs.Crypto.PayloadInjectivity

/-! Re-exports all wire codec, message round-trip, and symbol-table soundness proofs. -/

namespace BiscuitProofs.Format

open Biscuit.Crypto

/-- Alias of `BiscuitProofs.Crypto.blockPayloadV1_ne_externalPayloadV1`. -/
theorem blockPayloadV1_ne_externalPayloadV1
    (d1 d2 : ByteArray) (nk : PublicKey)
    (ps1 es1 : Option Signature) (ps2 : Signature) :
    Payload.blockPayloadV1 d1 nk ps1 es1 ≠ Payload.externalPayloadV1 d2 ps2 :=
  BiscuitProofs.Crypto.blockPayloadV1_ne_externalPayloadV1 d1 d2 nk ps1 es1 ps2

end BiscuitProofs.Format
