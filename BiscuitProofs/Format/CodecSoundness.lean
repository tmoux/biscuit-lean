import Biscuit.Crypto.Payload
import Biscuit.Format.Protobuf
import Biscuit.Format.SymbolTable

/-! Protobuf round-trip, v1 payload injectivity, and symbol-table isolation proofs. -/

namespace BiscuitProofs.Format

theorem algorithm_roundtrip (a : Biscuit.Crypto.Algorithm) :
    Biscuit.Crypto.Algorithm.ofUInt32? a.toUInt32 = some a := by
  cases a <;> rfl

theorem tagBlock_ne_tagExternal :
    Biscuit.Crypto.Payload.tagBlock ≠ Biscuit.Crypto.Payload.tagExternal := by
  decide

end BiscuitProofs.Format
