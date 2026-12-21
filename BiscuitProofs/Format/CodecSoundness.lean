import Biscuit.Crypto.Payload
import Biscuit.Format.Protobuf
import Biscuit.Format.SymbolTable

/-! Machine-checked codec soundness proofs:
- Enum & wire primitive round-trips (`varint`, `uint32`, `int64`, `sint64`, `bool`, `fixed32/64`, `tag`, `bytes`, `string`)
- Core Protobuf message round-trips & injectivity (`PublicKey`, `ExternalSignature`, `Proof`,
  `SignedBlock`, `RawToken`, `Scope`, `MapKey`, `OpUnary`, `OpBinary`, `ThirdPartyBlockContents`)
- Symbol-table resolution, preservation, and third-party isolation
- v1 signed-payload tag pairwise disjointness and block/external domain separation
-/

namespace BiscuitProofs.Format

open Biscuit.Crypto
open Biscuit.Datalog
open Biscuit.Format
open Biscuit.Format.Protobuf

/-! ### 1. Enum Round-Trips -/

theorem algorithm_roundtrip (a : Algorithm) :
    Algorithm.ofUInt32? a.toUInt32 = some a := by
  cases a <;> rfl

theorem algorithm_u64_roundtrip (a : Algorithm) :
    algorithmOfUInt64? a.toUInt32.toUInt64 = some a := by
  cases a <;> rfl

theorem wireType_roundtrip (wt : WireType) :
    WireType.ofUInt8? wt.toUInt64.toUInt8 = some wt := by
  cases wt <;> rfl

theorem checkKind_roundtrip (k : CheckKind) :
    checkKindOfUInt64? (checkKindToUInt64 k) = some k := by
  cases k <;> rfl

theorem policyKind_roundtrip (k : PolicyKind) :
    policyKindOfUInt64? (policyKindToUInt64 k) = some k := by
  cases k <;> rfl

/-! ### 2. `ByteArray` Helpers -/

private theorem ba_size_append (a b : ByteArray) :
    (a ++ b).size = a.size + b.size :=
  ByteArray.size_append

private theorem ba_append_assoc (a b c : ByteArray) :
    (a ++ b) ++ c = a ++ (b ++ c) :=
  ByteArray.append_assoc

private theorem ba_empty_append (a : ByteArray) :
    ByteArray.empty ++ a = a :=
  ByteArray.empty_append

private theorem ba_append_empty (a : ByteArray) :
    a ++ ByteArray.empty = a :=
  ByteArray.append_empty

private theorem ba_get_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b)[i]'(by rw [ba_size_append]; omega) = a[i] := by
  simpa using ByteArray.getElem_append_left (a := a) (b := b) (i := i) h

private theorem ba_get_right (a b : ByteArray) (i : Nat) (h : i < b.size) :
    (a ++ b)[a.size + i]'(by rw [ba_size_append]; omega) = b[i] := by
  have h1 : a.size ≤ a.size + i := Nat.le_add_right _ _
  rw [ByteArray.getElem_append_right h1]
  simp

private theorem ba_get_mid (pre mid post : ByteArray) (i : Nat) (h : i < mid.size) :
    (pre ++ mid ++ post)[pre.size + i]'(by rw [ba_size_append, ba_size_append]; omega) = mid[i] := by
  have h1 : pre.size + i < (pre ++ mid).size := by rw [ba_size_append]; omega
  rw [ba_get_left (pre ++ mid) post (pre.size + i) h1]
  exact ba_get_right pre mid i h

private theorem ba_extract_mid (pre mid post : ByteArray) :
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size) = mid := by
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i h1 h2
    have hmid : i < mid.size := h2
    have hext : i < ((pre ++ mid ++ post).extract pre.size (pre.size + mid.size)).size := h1
    change ((pre ++ mid ++ post).extract pre.size (pre.size + mid.size))[i]'hext = mid[i]'hmid
    rw [ByteArray.getElem_extract (by omega)]
    exact ba_get_mid pre mid post i hmid

/-! ### 3. Wire Primitive Round-Trips -/

private theorem encodeVarintAux_length_pos (fuel : Nat) (v : UInt64) :
    0 < (encodeVarintAux (fuel + 1) v).length := by
  unfold encodeVarintAux
  split <;> simp

theorem encodeVarint_size_pos (n : UInt64) : 0 < (encodeVarint n).size := by
  simpa [encodeVarint, ByteArray.size] using encodeVarintAux_length_pos 9 n

private theorem varint_bv_small (v acc : UInt64) (s : UInt64) (hv : v < 0x80) :
    (v.toUInt8 &&& 0x80) = 0 ∧
    (acc ||| ((v.toUInt8 &&& 0x7F).toUInt64 <<< s)) = (acc ||| (v <<< s)) := by
  have h : v.toNat < 128 := hv
  constructor
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    simp [Nat.testBit_and, Nat.mod_eq_of_lt (show v.toNat < 256 by omega)]
    by_cases h7 : i = 7
    · subst h7; simp [Nat.testBit_lt_two_pow (show v.toNat < 2 ^ 7 by omega)]
    · have : (128 : Nat).testBit i = false := by
        have : (128 : Nat) = 2 ^ 7 := rfl; rw [this, Nat.testBit_two_pow]; simp [Ne.symm h7]
      simp [this]
  · congr 1; congr 1
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show v.toNat < 256 by omega),
          Nat.and_two_pow_sub_one_eq_mod _ 7, Nat.mod_eq_of_lt h]

private theorem varint_bv_top (v : UInt64) (hv : v ≤ 1) : ¬(v.toUInt8 > 1) := by
  have hvNat : v.toNat ≤ 1 := hv
  show ¬(v.toUInt8.toNat > 1)
  have hmod : v.toUInt8.toNat = v.toNat % 256 := rfl
  omega

private theorem varint_bv_step (v acc s : UInt64) (hs : s ≤ 56) :
    let b := ((v &&& 0x7F) ||| 0x80).toUInt8
    (b &&& 0x80) ≠ 0 ∧
    ((acc ||| ((b &&& 0x7F).toUInt64 <<< s)) ||| ((v >>> 7) <<< (s + 7))) = (acc ||| (v <<< s)) := by
  have hsNat : s.toNat ≤ 56 := hs
  constructor
  · intro heq
    have hbit := congrArg (fun x : UInt8 => x.toNat.testBit 7) heq
    simp [Nat.testBit_and, Nat.testBit_or] at hbit
    exact absurd (by decide : Nat.testBit 128 7 = true) (by
      have := hbit (Or.inr (by decide))
      simp [this])
  · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    have hs7 : (s + 7).toNat = s.toNat + 7 := by
      have : UInt64.size = 2 ^ 64 := rfl
      show (s.toNat + 7) % UInt64.size = s.toNat + 7; rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hm1 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
    have hm2 : (s + 7).toNat % 64 = s.toNat + 7 := by rw [hs7]; exact Nat.mod_eq_of_lt (by omega)
    simp only [UInt64.toNat_toBitVec, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
               UInt8.toNat_toUInt64, UInt8.toNat_and, UInt64.toNat_toUInt8, UInt64.toNat_and,
               hm1, hm2, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow,
               Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have h7mod : (7 : UInt64).toNat % 64 = 7 := rfl
    rw [h7mod]
    by_cases hi : i < 64
    · simp only [hi, decide_true, Bool.true_and]
      by_cases h1 : i < s.toNat
      · have h2 : ¬(s.toNat ≤ i) := by omega
        have h3 : ¬(s.toNat + 7 ≤ i) := by omega
        simp [h2, h3]
      · by_cases h2 : i < s.toNat + 7
        · have h7 : i - s.toNat < 7 := by omega
          have h8 : i - s.toNat < 8 := by omega
          have hge : s.toNat ≤ i := by omega
          have hlt2 : ¬(s.toNat + 7 ≤ i) := by omega
          have ht127 : (127 : Nat).testBit (i - s.toNat) = true := by
            have : (127 : Nat) = 2 ^ 7 - 1 := rfl; rw [this, Nat.testBit_two_pow_sub_one]; simpa using h7
          have ht128 : (128 : Nat).testBit (i - s.toNat) = false := by
            have : (128 : Nat) = 2 ^ 7 := rfl; rw [this, Nat.testBit_two_pow]; simp [Nat.ne_of_gt h7]
          simp [hge, hlt2, h8, ht127, ht128]
        · have hge1 : s.toNat ≤ i := by omega
          have hge2 : s.toNat + 7 ≤ i := by omega
          have hf127 : (127 : Nat).testBit (i - s.toNat) = false :=
            Nat.testBit_lt_two_pow (by have : 2 ^ 7 ≤ 2 ^ (i - s.toNat) := Nat.pow_le_pow_right (by omega) (by omega); omega)
          have hidx : 7 + (i - (s.toNat + 7)) = i - s.toNat := by omega
          simp [hge1, hge2, hf127, hidx]
    · simp [hi]

private theorem decodeVarintLoop_aux :
    ∀ (fuel' k : Nat) (v acc : UInt64) (buf : ByteArray) (pos : Nat),
      fuel' + 1 + k = 10 →
      v.toNat < 2 ^ (64 - 7 * k) →
      (∀ i (hi : i < (encodeVarintAux (fuel' + 1) v).length),
        ∃ hbuf : pos + i < buf.size, buf[pos + i]'hbuf = (encodeVarintAux (fuel' + 1) v)[i]'hi) →
      decodeVarintLoop (fuel' + 1) buf pos (7 * k).toUInt64 acc =
        .ok (acc ||| (v <<< (7 * k).toUInt64), pos + (encodeVarintAux (fuel' + 1) v).length)
  | fuel', k, v, acc, buf, pos, hfk, hv, hmatch => by
      by_cases hlt : v < 0x80
      · have henc : encodeVarintAux (fuel' + 1) v = [v.toUInt8] := by
          simp [encodeVarintAux, hlt]
        rw [henc] at hmatch ⊢
        have ⟨hpos, hb⟩ : ∃ hbuf : pos < buf.size, buf[pos]'hbuf = v.toUInt8 := by
          simpa using hmatch 0 (by simp)
        have ⟨hmsb0, hval⟩ := varint_bv_small v acc (7 * k).toUInt64 hlt
        unfold decodeVarintLoop
        simp only [hpos, ↓reduceDIte]
        rw [hb]
        have hcond : (fuel' == 0 && decide (v.toUInt8 > 1)) = false := by
          cases hf : fuel' == 0
          · simp
          · have hf0 : fuel' = 0 := beq_iff_eq.mp hf
            have hk9 : k = 9 := by omega
            subst hk9
            have hv1 : v ≤ 1 := by
              change v.toNat ≤ 1
              omega
            have hnt := varint_bv_top v hv1
            simp [hnt]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hmsb0, beq_self_eq_true, List.length_singleton]
        rw [hval]
      · have hlt9 : k < 9 := by
          match Nat.lt_or_ge k 9 with
          | .inl h => exact h
          | .inr hge9 =>
              have hk9 : k = 9 := by omega
              subst hk9
              have hlt2 : v.toNat < 2 := by simpa using hv
              have : v < 0x80 := by change v.toNat < 128; omega
              exact absurd this hlt
        have hfuelpos : ∃ fuel'', fuel' = fuel'' + 1 := ⟨fuel' - 1, by omega⟩
        rcases hfuelpos with ⟨fuel'', hfeq⟩
        have henc : encodeVarintAux (fuel' + 1) v =
            ((v &&& 0x7F) ||| 0x80).toUInt8 :: encodeVarintAux fuel' (v >>> 7) := by
          simp [encodeVarintAux, hlt]
        rw [henc] at hmatch ⊢
        have ⟨hpos, hb⟩ : ∃ hbuf : pos < buf.size, buf[pos]'hbuf = ((v &&& 0x7F) ||| 0x80).toUInt8 := by
          simpa using hmatch 0 (by simp)
        have hrest : ∀ i (hi : i < (encodeVarintAux fuel' (v >>> 7)).length),
            ∃ hbuf : (pos + 1) + i < buf.size,
              buf[(pos + 1) + i]'hbuf = (encodeVarintAux fuel' (v >>> 7))[i]'hi := by
          intro i hi
          have h := hmatch (i + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        have hs56 : (7 * k).toUInt64 ≤ 56 := by
          rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have ⟨hmsb1, hcomb⟩ := varint_bv_step v acc (7 * k).toUInt64 hs56
        unfold decodeVarintLoop
        simp only [hpos, ↓reduceDIte]
        rw [hb]
        have hfne : (fuel' == 0) = false := by
          have : fuel' ≠ 0 := by omega
          simp [this]
        have hmsb1' : ((((v &&& 0x7F) ||| 0x80).toUInt8 &&& 0x80) == 0) = false :=
          beq_eq_false_iff_ne.mpr hmsb1
        simp only [hfne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmsb1', List.length_cons]
        have hsh : (7 * k).toUInt64 + 7 = (7 * (k + 1)).toUInt64 := by
          rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hsh]
        have hv' : (v >>> 7).toNat < 2 ^ (64 - 7 * (k + 1)) := by
          have hshift : (v >>> 7).toNat = v.toNat / 2 ^ 7 := by
            rw [UInt64.toNat_shiftRight]
            exact Nat.shiftRight_eq_div_pow v.toNat 7
          rw [hshift]
          have hpow : 64 - 7 * k = 64 - 7 * (k + 1) + 7 := by omega
          rw [hpow, Nat.pow_add, Nat.mul_comm] at hv
          exact Nat.div_lt_of_lt_mul hv
        subst hfeq
        have ih := decodeVarintLoop_aux fuel'' (k + 1) (v >>> 7)
          (acc ||| ((((v &&& 0x7F) ||| 0x80).toUInt8 &&& 0x7F).toUInt64 <<< (7 * k).toUInt64))
          buf (pos + 1) (by omega) hv' hrest
        rw [ih, ← hsh, hcomb]
        congr 2
        omega

theorem decodeVarint_at (pre post : ByteArray) (n : UInt64) :
    decodeVarint (pre ++ encodeVarint n ++ post) pre.size =
      .ok (n, pre.size + (encodeVarint n).size) := by
  unfold decodeVarint
  have hmatch : ∀ i (hi : i < (encodeVarintAux 10 n).length),
      ∃ hbuf : pre.size + i < (pre ++ encodeVarint n ++ post).size,
        (pre ++ encodeVarint n ++ post)[pre.size + i]'hbuf = (encodeVarintAux 10 n)[i]'hi := by
    intro i hi
    have hmid : i < (encodeVarint n).size := by simpa [encodeVarint, ByteArray.size] using hi
    refine ⟨by rw [ba_size_append, ba_size_append]; omega, ?_⟩
    rw [ba_get_mid pre (encodeVarint n) post i hmid]
    rfl
  have h := decodeVarintLoop_aux 9 0 n 0 (pre ++ encodeVarint n ++ post) pre.size
    (by omega) (by simpa using n.toBitVec.isLt) hmatch
  have h0 : (0 : UInt64) ||| (n <<< 0) = n := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp
  have hsh0 : (7 * 0 : Nat).toUInt64 = 0 := rfl
  have hlen : (encodeVarint n).size = (encodeVarintAux 10 n).length := by
    simp [encodeVarint, ByteArray.size]
  rw [hsh0, h0] at h
  rw [hlen]
  exact h

theorem decodeVarint_encodeVarint (n : UInt64) (rest : ByteArray) :
    decodeVarint (encodeVarint n ++ rest) 0 = .ok (n, (encodeVarint n).size) := by
  have h := decodeVarint_at ByteArray.empty rest n
  simpa [ba_empty_append] using h

theorem decodeVarint_encodeVarint_exact (n : UInt64) :
    decodeVarint (encodeVarint n) 0 = .ok (n, (encodeVarint n).size) := by
  have h := decodeVarint_encodeVarint n ByteArray.empty
  simpa [ba_append_empty] using h

theorem decodeUInt32_at (pre post : ByteArray) (n : UInt32) :
    decodeUInt32 (pre ++ encodeUInt32 n ++ post) pre.size =
      .ok (n, pre.size + (encodeUInt32 n).size) := by
  unfold decodeUInt32 encodeUInt32
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [decodeVarint_at]
  have hlt : n.toNat < 2 ^ 32 := n.toBitVec.isLt
  have hle : ¬(n.toUInt64 > 0xFFFFFFFF) := by
    show ¬(n.toUInt64.toNat > 0xFFFFFFFF)
    rw [UInt32.toNat_toUInt64]; omega
  have hrt : n.toUInt64.toUInt32 = n := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    simp
  simp [hle, hrt]

theorem decodeInt64_at (pre post : ByteArray) (n : Int64) :
    decodeInt64 (pre ++ encodeInt64 n ++ post) pre.size =
      .ok (n, pre.size + (encodeInt64 n).size) := by
  unfold decodeInt64 encodeInt64
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [decodeVarint_at]
  have hrt : n.toUInt64.toInt64 = n := by
    cases n; rfl
  simp [hrt]

theorem decodeZigZag64_encodeZigZag64 (n : Int64) :
    decodeZigZag64 (encodeZigZag64 n) = n := by
  unfold decodeZigZag64 encodeZigZag64
  cases n with | ofUInt64 u =>
  have hlt : (Int64.ofUInt64 u < 0) ↔ u.toBitVec.slt 0#64 := Int64.lt_iff_toBitVec_slt
  have hmsb : u.toBitVec.slt 0#64 = u.toBitVec.getLsbD 63 := by
    rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_getLsbD_last]
  apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hs : u.toBitVec.getLsbD 63 = true
  · have hlt' : Int64.ofUInt64 u < 0 := hlt.mpr (by rw [hmsb]; exact hs)
    have hb0 : (~~~(u <<< 1) &&& 1 : UInt64) = 1 := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j _
      by_cases hj : j = 0
      · subst hj; simp
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hj]
    have hff : (0 - 1 : UInt64).toBitVec.getLsbD i = true := by
      have : (0 - 1 : UInt64).toBitVec = BitVec.allOnes 64 := rfl
      rw [this, BitVec.getLsbD_allOnes]; simp [hi]
    simp only [hlt', ↓reduceIte, hb0]
    change ((~~~(u <<< 1) >>> 1) ^^^ (0 - 1)).toBitVec.getLsbD i = u.toBitVec.getLsbD i
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight, UInt64.toBitVec_not,
               UInt64.toBitVec_shiftLeft, BitVec.getLsbD_xor, hff]
    by_cases h63 : i < 63
    · have h1i : 1 + i < 64 := by omega
      simp [h1i, BitVec.getLsbD_eq_getElem hi]
    · have : i = 63 := by omega
      subst this; simp [hs]
  · have hlt' : ¬(Int64.ofUInt64 u < 0) := fun h => hs (hmsb ▸ hlt.mp h)
    have hb0 : (u <<< 1 &&& 1 : UInt64) = 0 := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j _
      by_cases hj : j = 0
      · subst hj; simp
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hj]
    have hz : (0 - 0 : UInt64).toBitVec.getLsbD i = false := by simp
    simp only [hlt', ↓reduceIte, hb0]
    change (((u <<< 1) >>> 1) ^^^ (0 - 0)).toBitVec.getLsbD i = u.toBitVec.getLsbD i
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
               BitVec.getLsbD_xor, hz]
    by_cases h63 : i < 63
    · have h1i : 1 + i < 64 := by omega
      simp [h1i, BitVec.getLsbD_eq_getElem hi]
    · have : i = 63 := by omega
      subst this
      rw [BitVec.getLsbD_eq_getElem (by omega)] at hs
      simp [hs]

theorem decodeSint64_at (pre post : ByteArray) (n : Int64) :
    decodeSint64 (pre ++ encodeSint64 n ++ post) pre.size =
      .ok (n, pre.size + (encodeSint64 n).size) := by
  unfold decodeSint64 encodeSint64
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [decodeVarint_at]
  simp [decodeZigZag64_encodeZigZag64]

theorem decodeBool_at (pre post : ByteArray) (b : Bool) :
    decodeBool (pre ++ encodeBool b ++ post) pre.size =
      .ok (b, pre.size + (encodeBool b).size) := by
  unfold decodeBool encodeBool
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [decodeVarint_at]
  cases b <;> simp

theorem decodeFixed32_at (pre post : ByteArray) (n : UInt32) :
    decodeFixed32 (pre ++ encodeFixed32 n ++ post) pre.size =
      .ok (n, pre.size + 4) := by
  unfold decodeFixed32
  have hsz : (encodeFixed32 n).size = 4 := rfl
  have hlt : pre.size + 4 ≤ (pre ++ encodeFixed32 n ++ post).size := by
    rw [ba_size_append, ba_size_append, hsz]; omega
  simp only [hlt, ↓reduceDIte]
  have hb0 := ba_get_mid pre (encodeFixed32 n) post 0 (by omega)
  have hb1 := ba_get_mid pre (encodeFixed32 n) post 1 (by omega)
  have hb2 := ba_get_mid pre (encodeFixed32 n) post 2 (by omega)
  have hb3 := ba_get_mid pre (encodeFixed32 n) post 3 (by omega)
  simp only [Nat.add_zero] at hb0
  rw [hb0, hb1, hb2, hb3]
  have hbv :
      (n &&& 0xFF).toUInt8.toUInt32 |||
      (((n >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
      (((n >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
      (((n >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24) = n := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 32
    · simp only [UInt32.toNat_toBitVec, UInt32.toNat_or, UInt32.toNat_shiftLeft,
                 UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
                 Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
                 Nat.testBit_and, Nat.testBit_shiftRight, hi, decide_true, Bool.true_and]
      have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
      have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
      have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
      have h255 : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := rfl
      rw [h8, h16, h24, h255]
      simp only [Nat.testBit_two_pow_sub_one]
      have hb : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
      rcases hb with h | h | h | h
      · have g1 : ¬(8 ≤ i) := by omega
        have g2 : ¬(16 ≤ i) := by omega
        have g3 : ¬(24 ≤ i) := by omega
        simp [h, g1, g2, g3]
      · have g0 : ¬(i < 8) := by omega
        have g1 : i - 8 < 8 := by omega
        have g2 : ¬(16 ≤ i) := by omega
        have g3 : ¬(24 ≤ i) := by omega
        have e1 : 8 + (i - 8) = i := by omega
        simp [h.1, g0, g1, g2, g3, e1]
      · have g0 : ¬(i < 8) := by omega
        have g1 : ¬(i - 8 < 8) := by omega
        have g2 : i - 16 < 8 := by omega
        have g3 : ¬(24 ≤ i) := by omega
        have e2 : 16 + (i - 16) = i := by omega
        simp [h.1, g0, g1, g2, g3, e2]
      · have g0 : ¬(i < 8) := by omega
        have g1 : ¬(i - 8 < 8) := by omega
        have g2 : ¬(i - 16 < 8) := by omega
        have g3 : i - 24 < 8 := by omega
        have e3 : 24 + (i - 24) = i := by omega
        simp [h.1, g0, g1, g2, g3, e3]
    · have hb1 : ∀ (x : BitVec 32), x.toNat.testBit i = false := fun x =>
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hb1 _, hb1 _]
  exact congrArg (fun x => Except.ok (x, pre.size + 4)) hbv

theorem decodeFixed64_at (pre post : ByteArray) (n : UInt64) :
    decodeFixed64 (pre ++ encodeFixed64 n ++ post) pre.size =
      .ok (n, pre.size + 8) := by
  unfold decodeFixed64
  have hsz : (encodeFixed64 n).size = 8 := rfl
  have hlt : pre.size + 8 ≤ (pre ++ encodeFixed64 n ++ post).size := by
    rw [ba_size_append, ba_size_append, hsz]; omega
  simp only [hlt, ↓reduceDIte]
  have hb0 := ba_get_mid pre (encodeFixed64 n) post 0 (by omega)
  have hb1 := ba_get_mid pre (encodeFixed64 n) post 1 (by omega)
  have hb2 := ba_get_mid pre (encodeFixed64 n) post 2 (by omega)
  have hb3 := ba_get_mid pre (encodeFixed64 n) post 3 (by omega)
  have hb4 := ba_get_mid pre (encodeFixed64 n) post 4 (by omega)
  have hb5 := ba_get_mid pre (encodeFixed64 n) post 5 (by omega)
  have hb6 := ba_get_mid pre (encodeFixed64 n) post 6 (by omega)
  have hb7 := ba_get_mid pre (encodeFixed64 n) post 7 (by omega)
  simp only [Nat.add_zero] at hb0
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hbv :
      (n &&& 0xFF).toUInt8.toUInt64 |||
      (((n >>> 8) &&& 0xFF).toUInt8.toUInt64 <<< 8) |||
      (((n >>> 16) &&& 0xFF).toUInt8.toUInt64 <<< 16) |||
      (((n >>> 24) &&& 0xFF).toUInt8.toUInt64 <<< 24) |||
      (((n >>> 32) &&& 0xFF).toUInt8.toUInt64 <<< 32) |||
      (((n >>> 40) &&& 0xFF).toUInt8.toUInt64 <<< 40) |||
      (((n >>> 48) &&& 0xFF).toUInt8.toUInt64 <<< 48) |||
      (((n >>> 56) &&& 0xFF).toUInt8.toUInt64 <<< 56) = n := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 64
    · simp only [UInt64.toNat_toBitVec, UInt64.toNat_or, UInt64.toNat_shiftLeft,
                 UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight,
                 Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
                 Nat.testBit_and, Nat.testBit_shiftRight, hi, decide_true, Bool.true_and]
      have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
      have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
      have h24 : (24 : UInt64).toNat % 64 = 24 := rfl
      have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
      have h40 : (40 : UInt64).toNat % 64 = 40 := rfl
      have h48 : (48 : UInt64).toNat % 64 = 48 := rfl
      have h56 : (56 : UInt64).toNat % 64 = 56 := rfl
      have h255 : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
      rw [h8, h16, h24, h32, h40, h48, h56, h255]
      simp only [Nat.testBit_two_pow_sub_one]
      have hb : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
          (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
      rcases hb with h | h | h | h | h | h | h | h
      · have : ¬(8 ≤ i) ∧ ¬(16 ≤ i) ∧ ¬(24 ≤ i) ∧ ¬(32 ≤ i) ∧ ¬(40 ≤ i) ∧ ¬(48 ≤ i) ∧ ¬(56 ≤ i) := by omega
        simp [h, this]
      · have : ¬(i < 8) ∧ i - 8 < 8 ∧ 8 + (i - 8) = i ∧ ¬(16 ≤ i) ∧ ¬(24 ≤ i) ∧ ¬(32 ≤ i) ∧ ¬(40 ≤ i) ∧ ¬(48 ≤ i) ∧ ¬(56 ≤ i) := by omega
        simp [h.1, this]
      · have : ¬(i < 8) ∧ ¬(i - 8 < 8) ∧ i - 16 < 8 ∧ 16 + (i - 16) = i ∧ ¬(24 ≤ i) ∧ ¬(32 ≤ i) ∧ ¬(40 ≤ i) ∧ ¬(48 ≤ i) ∧ ¬(56 ≤ i) := by omega
        simp [h.1, this]
      · have : ¬(i < 8) ∧ ¬(i - 8 < 8) ∧ ¬(i - 16 < 8) ∧ i - 24 < 8 ∧ 24 + (i - 24) = i ∧ ¬(32 ≤ i) ∧ ¬(40 ≤ i) ∧ ¬(48 ≤ i) ∧ ¬(56 ≤ i) := by omega
        simp [h.1, this]
      · have : ¬(i < 8) ∧ ¬(i - 8 < 8) ∧ ¬(i - 16 < 8) ∧ ¬(i - 24 < 8) ∧ i - 32 < 8 ∧ 32 + (i - 32) = i ∧ ¬(40 ≤ i) ∧ ¬(48 ≤ i) ∧ ¬(56 ≤ i) := by omega
        simp [h.1, this]
      · have : ¬(i < 8) ∧ ¬(i - 8 < 8) ∧ ¬(i - 16 < 8) ∧ ¬(i - 24 < 8) ∧ ¬(i - 32 < 8) ∧ i - 40 < 8 ∧ 40 + (i - 40) = i ∧ ¬(48 ≤ i) ∧ ¬(56 ≤ i) := by omega
        simp [h.1, this]
      · have : ¬(i < 8) ∧ ¬(i - 8 < 8) ∧ ¬(i - 16 < 8) ∧ ¬(i - 24 < 8) ∧ ¬(i - 32 < 8) ∧ ¬(i - 40 < 8) ∧ i - 48 < 8 ∧ 48 + (i - 48) = i ∧ ¬(56 ≤ i) := by omega
        simp [h.1, this]
      · have : ¬(i < 8) ∧ ¬(i - 8 < 8) ∧ ¬(i - 16 < 8) ∧ ¬(i - 24 < 8) ∧ ¬(i - 32 < 8) ∧ ¬(i - 40 < 8) ∧ ¬(i - 48 < 8) ∧ i - 56 < 8 ∧ 56 + (i - 56) = i := by omega
        simp [h.1, this]
    · have hb1 : ∀ (x : BitVec 64), x.toNat.testBit i = false := fun x =>
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hb1 _, hb1 _]
  exact congrArg (fun x => Except.ok (x, pre.size + 8)) hbv

theorem decodeTag_at (pre post : ByteArray) (fn : UInt32) (wt : WireType)
    (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF) :
    decodeTag (pre ++ encodeTag fn wt ++ post) pre.size =
      .ok (fn, wt, pre.size + (encodeTag fn wt).size) := by
  unfold decodeTag encodeTag
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [decodeVarint_at]
  have hfnNat : fn.toNat ≤ 0x1FFFFFFF := h2
  have hfnPos : 0 < fn.toNat := h1
  have hwtNat : wt.toUInt64.toNat < 8 := by cases wt <;> decide
  have hfn_u64 : fn.toUInt64.toNat = fn.toNat := UInt32.toNat_toUInt64 fn
  have hfn_eq : (((fn.toUInt64 <<< 3) ||| wt.toUInt64) >>> 3) = fn.toUInt64 := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    have h3mod : (3 : UInt64).toNat % 64 = 3 := rfl
    simp only [UInt64.toNat_toBitVec, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
               h3mod, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases h61 : 3 + i < 64
    · have hwt0 : wt.toUInt64.toNat.testBit (3 + i) = false :=
        Nat.testBit_lt_two_pow (by have : 2 ^ 3 ≤ 2 ^ (3 + i) := Nat.pow_le_pow_right (by omega) (by omega); omega)
      have hge3 : 3 ≤ 3 + i := by omega
      simp [h61, hge3, hwt0, Nat.add_sub_cancel_left]
    · have hfn0 : fn.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (by have : 2 ^ 29 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
      have hwt0 : wt.toUInt64.toNat.testBit (3 + i) = false :=
        Nat.testBit_lt_two_pow (by have : 2 ^ 3 ≤ 2 ^ (3 + i) := Nat.pow_le_pow_right (by omega) (by omega); omega)
      simp [h61, hfn0, hwt0]
  have hwt_eq : (((fn.toUInt64 <<< 3) ||| wt.toUInt64) &&& 7).toUInt8 = wt.toUInt64.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    have h3mod : (3 : UInt64).toNat % 64 = 3 := rfl
    simp only [UInt8.toNat_toBitVec, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_or,
               UInt64.toNat_shiftLeft, h3mod, Nat.testBit_mod_two_pow, Nat.testBit_and,
               Nat.testBit_or, Nat.testBit_shiftLeft]
    have h7 : (7 : UInt64).toNat = 2 ^ 3 - 1 := rfl
    rw [h7, Nat.testBit_two_pow_sub_one]
    by_cases h3 : i < 3
    · have hlt8 : i < 8 := by omega
      have hge : ¬(3 ≤ i) := by omega
      simp [h3, hlt8, hge]
    · have hwt0 : wt.toUInt64.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (by have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
      simp [h3, hwt0]
  have hnz : (fn.toUInt64 == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro heq
    have := congrArg UInt64.toNat heq
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  have hle : ¬(fn.toUInt64 > 0x1FFFFFFF) := by
    show ¬(fn.toUInt64.toNat > 0x1FFFFFFF)
    omega
  have hcast : fn.toUInt64.toUInt32 = fn := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    simp
  simp [hfn_eq, hwt_eq, hnz, hle, hcast, wireType_roundtrip]

theorem decodeBytes_at (pre data post : ByteArray) (endPos : Nat)
    (hsz : data.size < UInt64.size)
    (hend : pre.size + (encodeBytes data).size ≤ endPos)
    (_hebuf : endPos ≤ (pre ++ encodeBytes data ++ post).size) :
    decodeBytes (pre ++ encodeBytes data ++ post) pre.size endPos =
      .ok (data, pre.size + (encodeBytes data).size) := by
  unfold encodeBytes at hend _hebuf ⊢
  unfold decodeBytes
  have heq : pre ++ (encodeVarint data.size.toUInt64 ++ data) ++ post =
      pre ++ encodeVarint data.size.toUInt64 ++ (data ++ post) := by
    rw [ba_append_assoc, ba_append_assoc, ba_append_assoc]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, decodeVarint_at]
  dsimp only
  have htoNat : data.size.toUInt64.toNat = data.size := Nat.mod_eq_of_lt hsz
  have hsz_eb : (encodeVarint data.size.toUInt64 ++ data).size =
      (encodeVarint data.size.toUInt64).size + data.size := ba_size_append _ _
  have h1 : pre.size + (encodeVarint data.size.toUInt64).size ≤ endPos := by omega
  have h2 : data.size.toUInt64.toNat ≤ endPos - (pre.size + (encodeVarint data.size.toUInt64).size) := by omega
  have h3 : pre.size + (encodeVarint data.size.toUInt64).size + data.size.toUInt64.toNat ≤
      (pre ++ encodeVarint data.size.toUInt64 ++ (data ++ post)).size := by
    rw [ba_size_append, ba_size_append, ba_size_append]; omega
  simp only [h1, h2, h3, decide_true, Bool.and_self, ↓reduceIte]
  rw [htoNat]
  have heq2 : pre ++ encodeVarint data.size.toUInt64 ++ (data ++ post) =
      (pre ++ encodeVarint data.size.toUInt64) ++ data ++ post := by
    simp [ba_append_assoc]
  rw [heq2]
  have hszpre : (pre ++ encodeVarint data.size.toUInt64).size =
      pre.size + (encodeVarint data.size.toUInt64).size := ba_size_append _ _
  rw [← hszpre, ba_extract_mid, hszpre, hsz_eb, Nat.add_assoc]

theorem decodeString_at (pre post : ByteArray) (s : String) (endPos : Nat)
    (hsz : s.toUTF8.size < UInt64.size)
    (hend : pre.size + (encodeString s).size ≤ endPos)
    (hebuf : endPos ≤ (pre ++ encodeString s ++ post).size) :
    decodeString (pre ++ encodeString s ++ post) pre.size endPos =
      .ok (s, pre.size + (encodeString s).size) := by
  unfold encodeString at hend hebuf ⊢
  unfold decodeString
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [decodeBytes_at pre s.toUTF8 post endPos hsz hend hebuf]
  dsimp only
  have hutf8 : String.fromUTF8? s.toUTF8 = some s := by
    simp [String.fromUTF8?, s.isValidUTF8]
  rw [hutf8]

/-! ### 4. Generic `decodeFields` Stepping Lemmas -/

private theorem decodeFieldsLoop_fuel_irrel {α : Type} (buf : ByteArray) (endPos : Nat)
    (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat)) :
    ∀ (f1 f2 cur : Nat) (st : α),
      endPos - cur ≤ f1 → endPos - cur ≤ f2 →
      decodeFieldsLoop buf endPos step f1 cur st = decodeFieldsLoop buf endPos step f2 cur st
  | f1, f2, cur, st, hf1, hf2 => by
      by_cases hge : cur ≥ endPos
      · unfold decodeFieldsLoop
        simp [hge]
      · cases f1 with
        | zero => omega
        | succ f1' =>
            cases f2 with
            | zero => omega
            | succ f2' =>
                unfold decodeFieldsLoop
                simp only [hge, ↓reduceIte]
                cases htag : decodeTag buf cur with
                | error e => rfl
                | ok res =>
                    rcases res with ⟨fn, wt, afterTag⟩
                    by_cases ha : afterTag > endPos
                    · simp [ha]
                    · simp only [ha, ↓reduceIte]
                      cases hst : step st fn wt afterTag with
                      | error e => rfl
                      | ok res2 =>
                          rcases res2 with ⟨st', nextPos⟩
                          by_cases hbad : nextPos ≤ cur || nextPos > endPos
                          · simp [hbad]
                          · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                            have hlt : cur < nextPos := by
                              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
                              omega
                            exact decodeFieldsLoop_fuel_irrel buf endPos step f1' f2' nextPos st'
                              (by omega) (by omega)

private theorem decodeFields_empty {α : Type} (buf : ByteArray) (pos : Nat) (init : α)
    (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat)) :
    decodeFields buf pos pos init step = .ok init := by
  simp [decodeFields, decodeFieldsLoop]

private theorem decodeFields_step {α : Type} (buf : ByteArray) (pos endPos : Nat)
    (init st' : α) (fn : UInt32) (wt : WireType) (afterTag nextPos : Nat)
    (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hlt : pos < endPos)
    (htag : decodeTag buf pos = .ok (fn, wt, afterTag))
    (ha : afterTag ≤ endPos)
    (hstep : step init fn wt afterTag = .ok (st', nextPos))
    (hprog : pos < nextPos)
    (hnext : nextPos ≤ endPos) :
    decodeFields buf pos endPos init step = decodeFields buf nextPos endPos st' step := by
  have hfuel : ∃ f', endPos - pos = f' + 1 := ⟨endPos - pos - 1, by omega⟩
  rcases hfuel with ⟨f', hf'⟩
  have hnge : ¬(pos ≥ endPos) := by omega
  have hna : ¬(afterTag > endPos) := by omega
  have hnbad : (nextPos ≤ pos || nextPos > endPos) = false := by
    simp [Nat.not_le.mpr hprog, Nat.not_lt.mpr hnext]
  conv =>
    lhs
    unfold decodeFields
    rw [hf']
    unfold decodeFieldsLoop
    simp only [hnge, ↓reduceIte, htag, hna, hstep, hnbad, Bool.false_eq_true]
  exact decodeFieldsLoop_fuel_irrel buf endPos step f' (endPos - nextPos) nextPos st'
    (by omega) (by omega)

/-! ### 5. Core Message Round-Trip & Injectivity Proofs -/

private theorem step_fieldVarint {α : Type} (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : UInt64) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldVarint fn v).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .varint (pre.size + (encodeTag fn .varint).size) =
      .ok (st', pre.size + (fieldVarint fn v).size)) :
    decodeFields (pre ++ fieldVarint fn v ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldVarint fn v ++ post) (pre.size + (fieldVarint fn v).size) endPos st' step := by
  have hpos_tag : 0 < (encodeTag fn .varint).size := encodeVarint_size_pos _
  have hpos_val : 0 < (encodeVarint v).size := encodeVarint_size_pos _
  have hsz : (fieldVarint fn v).size = (encodeTag fn .varint).size + (encodeVarint v).size :=
    ba_size_append _ _
  have heq : pre ++ fieldVarint fn v ++ post =
      pre ++ encodeTag fn .varint ++ (encodeVarint v ++ post) := by
    simp [fieldVarint, ba_append_assoc]
  have htag : decodeTag (pre ++ fieldVarint fn v ++ post) pre.size =
      .ok (fn, .varint, pre.size + (encodeTag fn .varint).size) := by
    rw [heq]; exact decodeTag_at pre (encodeVarint v ++ post) fn .varint h1 h2
  exact decodeFields_step _ _ _ _ _ _ _ _ _ _ (by omega) htag (by omega) hstep (by omega) hend

private theorem step_fieldBytes {α : Type} (pre data post : ByteArray) (endPos : Nat)
    (fn : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldBytes fn data).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .lengthDelimited (pre.size + (encodeTag fn .lengthDelimited).size) =
      .ok (st', pre.size + (fieldBytes fn data).size)) :
    decodeFields (pre ++ fieldBytes fn data ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldBytes fn data ++ post) (pre.size + (fieldBytes fn data).size) endPos st' step := by
  have hpos_tag : 0 < (encodeTag fn .lengthDelimited).size := encodeVarint_size_pos _
  have hsz : (fieldBytes fn data).size = (encodeTag fn .lengthDelimited).size + (encodeBytes data).size :=
    ba_size_append _ _
  have heq : pre ++ fieldBytes fn data ++ post =
      pre ++ encodeTag fn .lengthDelimited ++ (encodeBytes data ++ post) := by
    simp [fieldBytes, ba_append_assoc]
  have htag : decodeTag (pre ++ fieldBytes fn data ++ post) pre.size =
      .ok (fn, .lengthDelimited, pre.size + (encodeTag fn .lengthDelimited).size) := by
    rw [heq]; exact decodeTag_at pre (encodeBytes data ++ post) fn .lengthDelimited h1 h2
  exact decodeFields_step _ _ _ _ _ _ _ _ _ _ (by omega) htag (by omega) hstep (by omega) hend

private theorem step_fieldUInt32 {α : Type} (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldUInt32 fn v).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .varint (pre.size + (encodeTag fn .varint).size) =
      .ok (st', pre.size + (fieldUInt32 fn v).size)) :
    decodeFields (pre ++ fieldUInt32 fn v ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldUInt32 fn v ++ post) (pre.size + (fieldUInt32 fn v).size) endPos st' step :=
  step_fieldVarint pre post endPos fn v.toUInt64 h1 h2 hend init st' step hstep

private theorem step_fieldInt64 {α : Type} (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : Int64) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldInt64 fn v).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .varint (pre.size + (encodeTag fn .varint).size) =
      .ok (st', pre.size + (fieldInt64 fn v).size)) :
    decodeFields (pre ++ fieldInt64 fn v ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldInt64 fn v ++ post) (pre.size + (fieldInt64 fn v).size) endPos st' step :=
  step_fieldVarint pre post endPos fn v.toUInt64 h1 h2 hend init st' step hstep

private theorem step_fieldMessage {α : Type} (pre body post : ByteArray) (endPos : Nat)
    (fn : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldMessage fn body).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .lengthDelimited (pre.size + (encodeTag fn .lengthDelimited).size) =
      .ok (st', pre.size + (fieldMessage fn body).size)) :
    decodeFields (pre ++ fieldMessage fn body ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldMessage fn body ++ post) (pre.size + (fieldMessage fn body).size) endPos st' step :=
  step_fieldBytes pre body post endPos fn h1 h2 hend init st' step hstep

private theorem expectWireType_self (fn : UInt32) (wt : WireType) :
    expectWireType fn wt wt = .ok () := by
  cases wt <;> rfl

private theorem decodeVarintField_at (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : UInt64)
    (hend : pre.size + (fieldVarint fn v).size ≤ endPos) :
    decodeVarintField (pre ++ fieldVarint fn v ++ post) fn .varint
      (pre.size + (encodeTag fn .varint).size) endPos =
      .ok (v, pre.size + (fieldVarint fn v).size) := by
  have hsz : (fieldVarint fn v).size = (encodeTag fn .varint).size + (encodeVarint v).size :=
    ba_size_append _ _
  have heq : pre ++ fieldVarint fn v ++ post =
      (pre ++ encodeTag fn .varint) ++ encodeVarint v ++ post := by
    simp [fieldVarint, ba_append_assoc]
  have hpre : (pre ++ encodeTag fn .varint).size = pre.size + (encodeTag fn .varint).size :=
    ba_size_append _ _
  unfold decodeVarintField
  rw [expectWireType_self]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeVarint_at]
  dsimp only
  simp [hpre, hsz, Nat.add_assoc]
  omega

private theorem decodeUInt32Field_at (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : UInt32)
    (hend : pre.size + (fieldUInt32 fn v).size ≤ endPos) :
    decodeUInt32Field (pre ++ fieldUInt32 fn v ++ post) fn .varint
      (pre.size + (encodeTag fn .varint).size) endPos =
      .ok (v, pre.size + (fieldUInt32 fn v).size) := by
  have hsz : (fieldUInt32 fn v).size = (encodeTag fn .varint).size + (encodeUInt32 v).size :=
    ba_size_append _ _
  have heq : pre ++ fieldUInt32 fn v ++ post =
      (pre ++ encodeTag fn .varint) ++ encodeUInt32 v ++ post := by
    simp [fieldUInt32, fieldVarint, encodeUInt32, ba_append_assoc]
  have hpre : (pre ++ encodeTag fn .varint).size = pre.size + (encodeTag fn .varint).size :=
    ba_size_append _ _
  unfold decodeUInt32Field
  rw [expectWireType_self]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeUInt32_at]
  dsimp only
  simp [hpre, hsz, Nat.add_assoc]
  omega

private theorem decodeInt64Field_at (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : Int64)
    (hend : pre.size + (fieldInt64 fn v).size ≤ endPos) :
    decodeInt64Field (pre ++ fieldInt64 fn v ++ post) fn .varint
      (pre.size + (encodeTag fn .varint).size) endPos =
      .ok (v, pre.size + (fieldInt64 fn v).size) := by
  have hsz : (fieldInt64 fn v).size = (encodeTag fn .varint).size + (encodeInt64 v).size :=
    ba_size_append _ _
  have heq : pre ++ fieldInt64 fn v ++ post =
      (pre ++ encodeTag fn .varint) ++ encodeInt64 v ++ post := by
    simp [fieldInt64, fieldVarint, encodeInt64, ba_append_assoc]
  have hpre : (pre ++ encodeTag fn .varint).size = pre.size + (encodeTag fn .varint).size :=
    ba_size_append _ _
  unfold decodeInt64Field
  rw [expectWireType_self]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeInt64_at]
  dsimp only
  simp [hpre, hsz, Nat.add_assoc]
  omega

private theorem decodeBytesField_at (pre data post : ByteArray) (endPos : Nat)
    (fn : UInt32) (hsz : data.size < UInt64.size)
    (hend : pre.size + (fieldBytes fn data).size ≤ endPos)
    (hebuf : endPos ≤ (pre ++ fieldBytes fn data ++ post).size) :
    decodeBytesField (pre ++ fieldBytes fn data ++ post) fn .lengthDelimited
      (pre.size + (encodeTag fn .lengthDelimited).size) endPos =
      .ok (data, pre.size + (fieldBytes fn data).size) := by
  have hszf : (fieldBytes fn data).size = (encodeTag fn .lengthDelimited).size + (encodeBytes data).size :=
    ba_size_append _ _
  have heq : pre ++ fieldBytes fn data ++ post =
      (pre ++ encodeTag fn .lengthDelimited) ++ encodeBytes data ++ post := by
    simp [fieldBytes, ba_append_assoc]
  have hpre : (pre ++ encodeTag fn .lengthDelimited).size = pre.size + (encodeTag fn .lengthDelimited).size :=
    ba_size_append _ _
  unfold decodeBytesField
  rw [expectWireType_self]
  simp only [Bind.bind, Except.bind]
  rw [heq, ← hpre]
  rw [decodeBytes_at (pre ++ encodeTag fn .lengthDelimited) data post endPos hsz
    (by omega) (by rw [← heq]; exact hebuf)]
  rw [hpre, hszf, Nat.add_assoc]

private theorem decodeSubmessage_at {α : Type} (pre body post : ByteArray) (endPos : Nat)
    (fn : UInt32) (dec : ByteArray → Nat → Nat → Except DecodeError α) (val : α)
    (hsz : body.size < UInt64.size)
    (hend : pre.size + (fieldMessage fn body).size ≤ endPos)
    (_hebuf : endPos ≤ (pre ++ fieldMessage fn body ++ post).size)
    (hdec : dec ((pre ++ encodeTag fn .lengthDelimited ++ encodeVarint body.size.toUInt64) ++ body ++ post)
      (pre ++ encodeTag fn .lengthDelimited ++ encodeVarint body.size.toUInt64).size
      ((pre ++ encodeTag fn .lengthDelimited ++ encodeVarint body.size.toUInt64).size + body.size) = .ok val) :
    decodeSubmessage (pre ++ fieldMessage fn body ++ post) fn .lengthDelimited
      (pre.size + (encodeTag fn .lengthDelimited).size) endPos dec =
      .ok (val, pre.size + (fieldMessage fn body).size) := by
  have hszf : (fieldMessage fn body).size =
      (encodeTag fn .lengthDelimited).size + ((encodeVarint body.size.toUInt64).size + body.size) := by
    simp [fieldMessage, fieldBytes, encodeBytes]
  have heq : pre ++ fieldMessage fn body ++ post =
      (pre ++ encodeTag fn .lengthDelimited) ++ encodeVarint body.size.toUInt64 ++ (body ++ post) := by
    simp [fieldMessage, fieldBytes, encodeBytes, ba_append_assoc]
  have hpre : (pre ++ encodeTag fn .lengthDelimited).size = pre.size + (encodeTag fn .lengthDelimited).size :=
    ba_size_append _ _
  have htoNat : body.size.toUInt64.toNat = body.size := Nat.mod_eq_of_lt hsz
  unfold decodeSubmessage
  rw [expectWireType_self]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeVarint_at]
  dsimp only
  have h1 : (pre ++ encodeTag fn .lengthDelimited).size + (encodeVarint body.size.toUInt64).size ≤ endPos := by
    omega
  have h2 : body.size.toUInt64.toNat ≤
      endPos - ((pre ++ encodeTag fn .lengthDelimited).size + (encodeVarint body.size.toUInt64).size) := by
    omega
  have h3 : (pre ++ encodeTag fn .lengthDelimited).size + (encodeVarint body.size.toUInt64).size +
      body.size.toUInt64.toNat ≤
      ((pre ++ encodeTag fn .lengthDelimited) ++ encodeVarint body.size.toUInt64 ++ (body ++ post)).size := by
    simp only [ba_size_append]; omega
  simp only [h1, h2, h3, decide_true, Bool.and_self, ↓reduceIte]
  rw [htoNat]
  have heq2 : (pre ++ encodeTag fn .lengthDelimited) ++ encodeVarint body.size.toUInt64 ++ (body ++ post) =
      (pre ++ encodeTag fn .lengthDelimited ++ encodeVarint body.size.toUInt64) ++ body ++ post := by
    simp [ba_append_assoc]
  have hpre2 : (pre ++ encodeTag fn .lengthDelimited ++ encodeVarint body.size.toUInt64).size =
      (pre ++ encodeTag fn .lengthDelimited).size + (encodeVarint body.size.toUInt64).size :=
    ba_size_append _ _
  rw [heq2, ← hpre2, hdec]
  dsimp only
  congr 2
  omega

/-! #### `PublicKey` round-trip -/

theorem decodePublicKeySlice_encodePublicKey (depth : Nat) (pre post : ByteArray) (pk : PublicKey)
    (hsz : pk.bytes.size < UInt64.size) :
    decodePublicKeySlice depth (pre ++ encodePublicKey pk ++ post) pre.size
      (pre.size + (encodePublicKey pk).size) = .ok pk := by
  unfold decodePublicKeySlice encodePublicKey
  let f1 := fieldVarint 1 pk.algorithm.toUInt32.toUInt64
  let f2 := fieldBytes 2 pk.bytes
  have hsz12 : (f1 ++ f2).size = f1.size + f2.size := ba_size_append _ _
  have hbuf1 : pre ++ (f1 ++ f2) ++ post = pre ++ f1 ++ (f2 ++ post) := by
    rw [ba_append_assoc, ba_append_assoc, ba_append_assoc]
  have hbuf2 : pre ++ (f1 ++ f2) ++ post = (pre ++ f1) ++ f2 ++ post := by
    simp [ba_append_assoc]
  have hpre1 : (pre ++ f1).size = pre.size + f1.size := ba_size_append _ _
  have hle1 : pre.size + f1.size ≤ pre.size + (f1 ++ f2).size := by rw [hsz12]; omega
  have hend_eq : (pre ++ f1).size + f2.size = pre.size + (f1 ++ f2).size := by rw [hpre1, hsz12]; omega
  rw [hbuf1]
  rw [step_fieldVarint pre (f2 ++ post) (pre.size + (f1 ++ f2).size) 1 pk.algorithm.toUInt32.toUInt64
    (by decide) (by decide) hle1 (none, none) (some pk.algorithm, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeVarintField_at pre (f2 ++ post) (pre.size + (f1 ++ f2).size) 1 _ hle1]
      dsimp only
      simp [algorithm_u64_roundtrip])]
  rw [← hbuf1, hbuf2, ← hpre1]
  rw [step_fieldBytes (pre ++ f1) pk.bytes post (pre.size + (f1 ++ f2).size) 2 (by decide) (by decide)
    (by rw [hend_eq]; exact Nat.le_refl _) (some pk.algorithm, none) (some pk.algorithm, some pk.bytes) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at (pre ++ f1) pk.bytes post (pre.size + (f1 ++ f2).size) 2 hsz
        (by rw [hend_eq]; exact Nat.le_refl _)
        (by simp only [ba_size_append, f2]; omega)])]
  rw [hend_eq, decodeFields_empty]
  rfl

theorem publicKey_roundtrip (pk : PublicKey) (limits : DecodeLimits := {})
    (hsz : pk.bytes.size < UInt64.size)
    (hlim : (encodePublicKey pk).size ≤ limits.maxMessageSize) :
    decodePublicKey (encodePublicKey pk) limits = .ok pk := by
  unfold decodePublicKey decodeTopLevel
  have hng : ¬((encodePublicKey pk).size > limits.maxMessageSize) := by omega
  simp only [hng, ↓reduceIte]
  have h := decodePublicKeySlice_encodePublicKey limits.maxDepth ByteArray.empty ByteArray.empty pk hsz
  simpa [ba_empty_append, ba_append_empty] using h

/-! #### `ExternalSignature` round-trip -/

theorem decodeExternalSignatureSlice_encodeExternalSignature (depth : Nat) (pre post : ByteArray)
    (es : ExternalSignature) (hd : 1 ≤ depth)
    (hsz1 : es.signature.size < UInt64.size)
    (hsz2 : es.publicKey.bytes.size < UInt64.size)
    (hsz3 : (encodePublicKey es.publicKey).size < UInt64.size) :
    decodeExternalSignatureSlice depth (pre ++ encodeExternalSignature es ++ post) pre.size
      (pre.size + (encodeExternalSignature es).size) = .ok es := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0) with ⟨depth', rfl⟩
  unfold decodeExternalSignatureSlice encodeExternalSignature
  dsimp only
  let f1 := fieldBytes 1 es.signature
  let f2 := fieldMessage 2 (encodePublicKey es.publicKey)
  have hsz12 : (f1 ++ f2).size = f1.size + f2.size := ba_size_append _ _
  have hbuf1 : pre ++ (f1 ++ f2) ++ post = pre ++ f1 ++ (f2 ++ post) := by
    rw [ba_append_assoc, ba_append_assoc, ba_append_assoc]
  have hbuf2 : pre ++ (f1 ++ f2) ++ post = (pre ++ f1) ++ f2 ++ post := by
    simp [ba_append_assoc]
  have hpre1 : (pre ++ f1).size = pre.size + f1.size := ba_size_append _ _
  have hle1 : pre.size + f1.size ≤ pre.size + (f1 ++ f2).size := by rw [hsz12]; omega
  have hend_eq : (pre ++ f1).size + f2.size = pre.size + (f1 ++ f2).size := by rw [hpre1, hsz12]; omega
  rw [hbuf1]
  rw [step_fieldBytes pre es.signature (f2 ++ post) (pre.size + (f1 ++ f2).size) 1 (by decide) (by decide) hle1
    (none, none) (some es.signature, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at pre es.signature (f2 ++ post) (pre.size + (f1 ++ f2).size) 1 hsz1 hle1
        (by simp only [ba_size_append, f1]; omega)])]
  rw [← hbuf1, hbuf2, ← hpre1]
  rw [step_fieldMessage (pre ++ f1) (encodePublicKey es.publicKey) post (pre.size + (f1 ++ f2).size) 2
    (by decide) (by decide) (by rw [hend_eq]; exact Nat.le_refl _)
    (some es.signature, none) (some es.signature, some es.publicKey) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at (pre ++ f1) (encodePublicKey es.publicKey) post (pre.size + (f1 ++ f2).size) 2
        (decodePublicKeySlice depth') es.publicKey hsz3
        (by rw [hend_eq]; exact Nat.le_refl _)
        (by simp only [ba_size_append, f2]; omega)
        (decodePublicKeySlice_encodePublicKey depth' _ post es.publicKey hsz2)])]
  rw [hend_eq, decodeFields_empty]
  rfl

/-! #### `Proof` round-trip -/

theorem decodeProofSlice_encodeProof (depth : Nat) (pre post : ByteArray) (pr : Proof)
    (hsz : match pr with | .nextSecret s => s.size < UInt64.size | .finalSignature s => s.size < UInt64.size) :
    decodeProofSlice depth (pre ++ encodeProof pr ++ post) pre.size
      (pre.size + (encodeProof pr).size) = .ok pr := by
  cases pr with
  | nextSecret sk =>
      unfold decodeProofSlice encodeProof
      rw [step_fieldBytes pre sk post (pre.size + (fieldBytes 1 sk).size) 1 (by decide) (by decide)
        (Nat.le_refl _) none (some (.nextSecret sk)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeBytesField_at pre sk post _ 1 hsz (Nat.le_refl _)
            (by rw [ba_size_append, ba_size_append]; omega)])]
      rw [decodeFields_empty]; rfl
  | finalSignature sig =>
      unfold decodeProofSlice encodeProof
      rw [step_fieldBytes pre sig post (pre.size + (fieldBytes 2 sig).size) 2 (by decide) (by decide)
        (Nat.le_refl _) none (some (.finalSignature sig)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeBytesField_at pre sig post _ 2 hsz (Nat.le_refl _)
            (by rw [ba_size_append, ba_size_append]; omega)])]
      rw [decodeFields_empty]; rfl

/-! #### `SignedBlock` round-trip (proving raw `block` bytes are preserved verbatim) -/

/-- Size well-formedness predicate for `SignedBlock` (satisfied on any 64-bit platform). -/
def SignedBlockFits64 (sb : SignedBlock) : Prop :=
  sb.block.size < UInt64.size ∧
  sb.nextKey.bytes.size < UInt64.size ∧
  (encodePublicKey sb.nextKey).size < UInt64.size ∧
  sb.signature.size < UInt64.size ∧
  (∀ es, sb.externalSignature = some es →
    es.signature.size < UInt64.size ∧
    es.publicKey.bytes.size < UInt64.size ∧
    (encodePublicKey es.publicKey).size < UInt64.size ∧
    (encodeExternalSignature es).size < UInt64.size)

private def signedBlockStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option ByteArray × Option PublicKey × Option Signature × Option ExternalSignature × UInt32)
    (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError
      ((Option ByteArray × Option PublicKey × Option Signature × Option ExternalSignature × UInt32) × Nat) :=
  let (b, nk, s, e, v) := st
  match fn with
  | 1 => do
      let (bs, next) ← decodeBytesField buf fn wt cur endPos
      pure ((some bs, nk, s, e, v), next)
  | 2 => do
      let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
      pure ((b, some pk, s, e, v), next)
  | 3 => do
      let (bs, next) ← decodeBytesField buf fn wt cur endPos
      pure ((b, nk, some bs, e, v), next)
  | 4 => do
      let (es, next) ← decodeSubmessage buf fn wt cur endPos (decodeExternalSignatureSlice depth')
      pure ((b, nk, s, some es, v), next)
  | 5 => do
      let (ver', next) ← decodeUInt32Field buf fn wt cur endPos
      pure ((b, nk, s, e, ver'), next)
  | _ => do
      let next ← skipField depth' buf fn wt cur endPos
      pure ((b, nk, s, e, v), next)

theorem decodeSignedBlockSlice_encodeSignedBlock (depth : Nat) (pre post : ByteArray)
    (sb : SignedBlock) (hd : 2 ≤ depth) (hfit : SignedBlockFits64 sb) :
    decodeSignedBlockSlice depth (pre ++ encodeSignedBlock sb ++ post) pre.size
      (pre.size + (encodeSignedBlock sb).size) = .ok sb := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0) with ⟨depth', rfl⟩
  have hd' : 1 ≤ depth' := by omega
  rcases hfit with ⟨hblk, hnk, hnkenc, hsig, hext⟩
  unfold decodeSignedBlockSlice
  dsimp only
  let f1 := fieldBytes 1 sb.block
  let f2 := fieldMessage 2 (encodePublicKey sb.nextKey)
  let f3 := fieldBytes 3 sb.signature
  let f4 := match sb.externalSignature with | none => ByteArray.empty | some es => fieldMessage 4 (encodeExternalSignature es)
  let f5 := if sb.version == 0 then ByteArray.empty else fieldUInt32 5 sb.version
  have henc_eq : encodeSignedBlock sb = f1 ++ f2 ++ f3 ++ f4 ++ f5 := by
    unfold encodeSignedBlock
    cases h : sb.externalSignature <;> cases hv : (sb.version == 0) <;>
      simp [f1, f2, f3, f4, f5, h, hv]
  rw [henc_eq]
  let endPos := pre.size + (f1 ++ f2 ++ f3 ++ f4 ++ f5).size
  change (do
    let (blk?, nk?, sig?, ext?, ver) ←
      decodeFields (pre ++ (f1 ++ f2 ++ f3 ++ f4 ++ f5) ++ post) pre.size endPos
        (none, none, none, none, (0 : UInt32))
        (signedBlockStep depth' (pre ++ (f1 ++ f2 ++ f3 ++ f4 ++ f5) ++ post) endPos)
    let block ← requireField "SignedBlock" "block" blk?
    let nextKey ← requireField "SignedBlock" "nextKey" nk?
    let signature ← requireField "SignedBlock" "signature" sig?
    pure ({ block, nextKey, signature, externalSignature := ext?, version := ver } : SignedBlock)) = .ok sb
  have hsz_all : (f1 ++ f2 ++ f3 ++ f4 ++ f5).size = f1.size + f2.size + f3.size + f4.size + f5.size := by
    simp
  have hb1 : pre ++ (f1 ++ f2 ++ f3 ++ f4 ++ f5) ++ post = pre ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5 ++ post) := by
    simp [ba_append_assoc]
  have hle1 : pre.size + f1.size ≤ endPos := by simp only [endPos, hsz_all]; omega
  rw [hb1]
  rw [step_fieldBytes pre sb.block (f2 ++ f3 ++ f4 ++ f5 ++ post) endPos 1 (by decide) (by decide)
    hle1 (none, none, none, none, 0) (some sb.block, none, none, none, 0) _ (by
      unfold signedBlockStep
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at pre sb.block _ endPos 1 hblk hle1
        (by simp only [endPos, hsz_all, ba_size_append, f1]; omega)])]
  have hb2 : pre ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5 ++ post) = (pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ f5 ++ post) := by
    simp [ba_append_assoc]
  have hp1 : (pre ++ f1).size = pre.size + f1.size := ba_size_append _ _
  have hle2 : (pre ++ f1).size + f2.size ≤ endPos := by simp only [endPos, hsz_all, hp1]; omega
  rw [hb2, ← hp1]
  rw [step_fieldMessage (pre ++ f1) (encodePublicKey sb.nextKey) (f3 ++ f4 ++ f5 ++ post) endPos 2
    (by decide) (by decide) hle2
    (some sb.block, none, none, none, 0) (some sb.block, some sb.nextKey, none, none, 0) _ (by
      unfold signedBlockStep
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at (pre ++ f1) (encodePublicKey sb.nextKey) _ endPos 2
        (decodePublicKeySlice depth') sb.nextKey hnkenc hle2
        (by simp only [endPos, hsz_all, ba_size_append, f2]; omega)
        (decodePublicKeySlice_encodePublicKey depth' _ _ sb.nextKey hnk)])]
  have hb3 : (pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ f5 ++ post) = (pre ++ f1 ++ f2) ++ f3 ++ (f4 ++ f5 ++ post) := by
    simp [ba_append_assoc]
  have hp2 : (pre ++ f1 ++ f2).size = (pre ++ f1).size + f2.size := ba_size_append _ _
  have hle3 : (pre ++ f1 ++ f2).size + f3.size ≤ endPos := by simp only [endPos, hsz_all, hp2, hp1]; omega
  rw [hb3, ← hp2]
  rw [step_fieldBytes (pre ++ f1 ++ f2) sb.signature (f4 ++ f5 ++ post) endPos 3
    (by decide) (by decide) hle3
    (some sb.block, some sb.nextKey, none, none, 0)
    (some sb.block, some sb.nextKey, some sb.signature, none, 0) _ (by
      unfold signedBlockStep
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at (pre ++ f1 ++ f2) sb.signature _ endPos 3 hsig hle3
        (by simp only [endPos, hsz_all, ba_size_append, f3]; omega)])]
  have hb4 : (pre ++ f1 ++ f2) ++ f3 ++ (f4 ++ f5 ++ post) = (pre ++ f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ post) := by
    simp [ba_append_assoc]
  have hp3 : (pre ++ f1 ++ f2 ++ f3).size = (pre ++ f1 ++ f2).size + f3.size := ba_size_append _ _
  rw [hb4, ← hp3]
  have hstep4 :
      decodeFields ((pre ++ f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ post)) (pre ++ f1 ++ f2 ++ f3).size endPos
        (some sb.block, some sb.nextKey, some sb.signature, none, 0)
        (signedBlockStep depth' ((pre ++ f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ post)) endPos) =
      decodeFields ((pre ++ f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ post) (pre ++ f1 ++ f2 ++ f3 ++ f4).size endPos
        (some sb.block, some sb.nextKey, some sb.signature, sb.externalSignature, 0)
        (signedBlockStep depth' ((pre ++ f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ post) endPos) := by
    cases hes : sb.externalSignature with
    | none =>
        have hf4 : f4 = ByteArray.empty := by simp [f4, hes]
        simp [hf4, ba_append_assoc]
    | some es =>
        have hf4 : f4 = fieldMessage 4 (encodeExternalSignature es) := by simp [f4, hes]
        have ⟨hes1, hes2, hes3, hes4⟩ := hext es hes
        have hp4 : (pre ++ f1 ++ f2 ++ f3 ++ f4).size = (pre ++ f1 ++ f2 ++ f3).size + f4.size :=
          ba_size_append _ _
        have hle4 : (pre ++ f1 ++ f2 ++ f3).size + f4.size ≤ endPos := by
          simp only [endPos, hsz_all, hp3, hp2, hp1]; omega
        have heq4 : (pre ++ f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ post) =
            (pre ++ f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ post := by simp [ba_append_assoc]
        rw [hf4]
        rw [step_fieldMessage (pre ++ f1 ++ f2 ++ f3) (encodeExternalSignature es) (f5 ++ post) endPos 4
          (by decide) (by decide) (by rw [← hf4]; exact hle4)
          (some sb.block, some sb.nextKey, some sb.signature, none, 0)
          (some sb.block, some sb.nextKey, some sb.signature, some es, 0) _ (by
            unfold signedBlockStep
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
            rw [decodeSubmessage_at (pre ++ f1 ++ f2 ++ f3) (encodeExternalSignature es) _ endPos 4
              (decodeExternalSignatureSlice depth') es hes4 (by rw [← hf4]; exact hle4)
              (by rw [← hf4]; simp only [endPos, hsz_all, ba_size_append]; omega)
              (decodeExternalSignatureSlice_encodeExternalSignature depth' _ _ es hd' hes1 hes2 hes3)])]
        rw [← hf4, ← hp4, heq4]
  rw [hstep4]
  cases hv : (sb.version == 0) with
  | true =>
      have hv0 : sb.version = 0 := beq_iff_eq.mp hv
      have hf5 : f5 = ByteArray.empty := by simp [f5, hv]
      have hend_eq : (pre ++ f1 ++ f2 ++ f3 ++ f4).size = endPos := by
        have : f5.size = 0 := by rw [hf5]; rfl
        simp [endPos, hsz_all, this]; omega
      rw [hend_eq, decodeFields_empty]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, requireField]
      cases sb
      simp_all
  | false =>
      have hf5 : f5 = fieldUInt32 5 sb.version := by simp [f5, hv]
      have hle5 : (pre ++ f1 ++ f2 ++ f3 ++ f4).size + f5.size ≤ endPos := by
        simp only [endPos, hsz_all, ba_size_append]; omega
      rw [hf5]
      rw [step_fieldUInt32 (pre ++ f1 ++ f2 ++ f3 ++ f4) post endPos 5 sb.version
        (by decide) (by decide) (by rw [← hf5]; exact hle5)
        (some sb.block, some sb.nextKey, some sb.signature, sb.externalSignature, 0)
        (some sb.block, some sb.nextKey, some sb.signature, sb.externalSignature, sb.version) _ (by
          unfold signedBlockStep
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeUInt32Field_at (pre ++ f1 ++ f2 ++ f3 ++ f4) post endPos 5 sb.version
            (by rw [← hf5]; exact hle5)])]
      have hend_eq : (pre ++ f1 ++ f2 ++ f3 ++ f4).size + (fieldUInt32 5 sb.version).size = endPos := by
        rw [← hf5]; simp [endPos, hsz_all]; omega
      rw [hend_eq, decodeFields_empty]
      rfl

/-! #### `RawToken` (`Biscuit`) round-trip -/

def RawTokenFits64 (tok : RawToken) : Prop :=
  SignedBlockFits64 tok.authority ∧
  (encodeSignedBlock tok.authority).size < UInt64.size ∧
  (∀ b ∈ tok.blocks.toList, SignedBlockFits64 b ∧ (encodeSignedBlock b).size < UInt64.size) ∧
  (match tok.proof with | .nextSecret s => s.size < UInt64.size | .finalSignature s => s.size < UInt64.size) ∧
  (encodeProof tok.proof).size < UInt64.size

private def encodeBlocksList : List SignedBlock → ByteArray
  | []      => ByteArray.empty
  | b :: bs => fieldMessage 3 (encodeSignedBlock b) ++ encodeBlocksList bs

private theorem foldl_encodeBlocks_eq (acc : ByteArray) (bs : List SignedBlock) :
    bs.foldl (fun a blk => a ++ fieldMessage 3 (encodeSignedBlock blk)) acc =
      acc ++ encodeBlocksList bs := by
  induction bs generalizing acc with
  | nil => simp [encodeBlocksList]
  | cons b bs ih =>
      simp [encodeBlocksList, ih, ba_append_assoc]

private def rawTokenStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option UInt32 × Option SignedBlock × Array SignedBlock × Option Proof)
    (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError ((Option UInt32 × Option SignedBlock × Array SignedBlock × Option Proof) × Nat) :=
  let (r, a, bs, p) := st
  match fn with
  | 1 => do
      let (id, next) ← decodeUInt32Field buf fn wt cur endPos
      pure ((some id, a, bs, p), next)
  | 2 => do
      let (sb, next) ← decodeSubmessage buf fn wt cur endPos (decodeSignedBlockSlice depth')
      pure ((r, some sb, bs, p), next)
  | 3 => do
      let (sb, next) ← decodeSubmessage buf fn wt cur endPos (decodeSignedBlockSlice depth')
      pure ((r, a, bs.push sb, p), next)
  | 4 => do
      let (pr, next) ← decodeSubmessage buf fn wt cur endPos (decodeProofSlice depth')
      pure ((r, a, bs, some pr), next)
  | _ => do
      let next ← skipField depth' buf fn wt cur endPos
      pure ((r, a, bs, p), next)

private theorem decodeFields_blocks_list (depth' : Nat) (endPos : Nat)
    (r : Option UInt32) (a : Option SignedBlock) (p : Option Proof)
    (hd' : 2 ≤ depth') :
    ∀ (bs : List SignedBlock) (pre post : ByteArray) (acc : Array SignedBlock),
      (∀ b ∈ bs, SignedBlockFits64 b ∧ (encodeSignedBlock b).size < UInt64.size) →
      pre.size + (encodeBlocksList bs).size ≤ endPos →
      endPos ≤ (pre ++ encodeBlocksList bs ++ post).size →
      decodeFields (pre ++ encodeBlocksList bs ++ post) pre.size endPos (r, a, acc, p)
        (rawTokenStep depth' (pre ++ encodeBlocksList bs ++ post) endPos) =
      decodeFields (pre ++ encodeBlocksList bs ++ post) (pre.size + (encodeBlocksList bs).size) endPos
        (r, a, acc ++ bs.toArray, p)
        (rawTokenStep depth' (pre ++ encodeBlocksList bs ++ post) endPos) := by
  intro bs
  induction bs with
  | nil =>
      intro pre post acc _ _ _
      simp [encodeBlocksList]
  | cons b bs ih =>
      intro pre post acc hfit hend hebuf
      have ⟨⟨hbfit, hbsz⟩, hrest⟩ :
          (SignedBlockFits64 b ∧ (encodeSignedBlock b).size < UInt64.size) ∧
          (∀ x ∈ bs, SignedBlockFits64 x ∧ (encodeSignedBlock x).size < UInt64.size) :=
        ⟨hfit b List.mem_cons_self, fun x hx => hfit x (List.mem_cons_of_mem b hx)⟩
      let fb := fieldMessage 3 (encodeSignedBlock b)
      have heq1 : pre ++ encodeBlocksList (b :: bs) ++ post = pre ++ fb ++ (encodeBlocksList bs ++ post) := by
        simp [encodeBlocksList, fb, ba_append_assoc]
      have heq2 : pre ++ fb ++ (encodeBlocksList bs ++ post) = (pre ++ fb) ++ encodeBlocksList bs ++ post := by
        simp [ba_append_assoc]
      have hsz_cons : (encodeBlocksList (b :: bs)).size = fb.size + (encodeBlocksList bs).size := by
        simp [encodeBlocksList, fb]
      have hle_b : pre.size + fb.size ≤ endPos := by rw [hsz_cons] at hend; omega
      rw [heq1]
      rw [step_fieldMessage pre (encodeSignedBlock b) (encodeBlocksList bs ++ post) endPos 3
        (by decide) (by decide) hle_b
        (r, a, acc, p) (r, a, acc.push b, p) _ (by
          unfold rawTokenStep
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeSubmessage_at pre (encodeSignedBlock b) (encodeBlocksList bs ++ post) endPos 3
            (decodeSignedBlockSlice depth') b hbsz hle_b
            (by rw [← heq1]; exact hebuf)
            (decodeSignedBlockSlice_encodeSignedBlock depth' _ _ b hd' hbfit)])]
      rw [heq2]
      have hp : (pre ++ fb).size = pre.size + fb.size := ba_size_append _ _
      rw [← hp]
      have hih := ih (pre ++ fb) post (acc.push b) hrest (by rw [hp]; rw [hsz_cons] at hend; omega) (by rw [← heq2, ← heq1]; exact hebuf)
      rw [hih, ← heq2, ← heq1, hp, hsz_cons, Nat.add_assoc]
      have harr : acc.push b ++ bs.toArray = acc ++ (b :: bs).toArray := by
        apply Array.ext'
        simp
      rw [harr]

theorem decodeRawTokenSlice_encodeRawToken (depth : Nat) (pre post : ByteArray)
    (tok : RawToken) (hd : 3 ≤ depth) (hfit : RawTokenFits64 tok) :
    decodeRawTokenSlice depth (pre ++ encodeRawToken tok ++ post) pre.size
      (pre.size + (encodeRawToken tok).size) = .ok tok := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0) with ⟨depth', rfl⟩
  have hd' : 2 ≤ depth' := by omega
  rcases hfit with ⟨hauthFit, hauthSz, hblksFit, hprFit, hprSz⟩
  unfold decodeRawTokenSlice
  dsimp only
  let f1 := match tok.rootKeyId with | none => ByteArray.empty | some id => fieldUInt32 1 id
  let f2 := fieldMessage 2 (encodeSignedBlock tok.authority)
  let f3 := encodeBlocksList tok.blocks.toList
  let f4 := fieldMessage 4 (encodeProof tok.proof)
  have henc_eq : encodeRawToken tok = f1 ++ f2 ++ f3 ++ f4 := by
    unfold encodeRawToken
    cases hr : tok.rootKeyId <;>
      simp [f1, f2, f3, f4, hr, ← Array.foldl_toList, foldl_encodeBlocks_eq]
  rw [henc_eq]
  let endPos := pre.size + (f1 ++ f2 ++ f3 ++ f4).size
  change (do
    let (rootId?, auth?, blks, proof?) ←
      decodeFields (pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post) pre.size endPos (none, none, #[], none)
        (rawTokenStep depth' (pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post) endPos)
    let authority ← requireField "Biscuit" "authority" auth?
    let proof ← requireField "Biscuit" "proof" proof?
    pure ({ rootKeyId := rootId?, authority, blocks := blks, proof } : RawToken)) = .ok tok
  have hsz_all : (f1 ++ f2 ++ f3 ++ f4).size = f1.size + f2.size + f3.size + f4.size := by
    simp
  have hstep1 :
      decodeFields (pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post) pre.size endPos (none, none, #[], none)
        (rawTokenStep depth' (pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post) endPos) =
      decodeFields ((pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ post)) (pre ++ f1).size endPos
        (tok.rootKeyId, none, #[], none)
        (rawTokenStep depth' ((pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ post)) endPos) := by
    have hb1 : pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post = pre ++ f1 ++ (f2 ++ f3 ++ f4 ++ post) := by
      simp [ba_append_assoc]
    have hb2 : pre ++ f1 ++ (f2 ++ f3 ++ f4 ++ post) = (pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ post) := by
      simp [ba_append_assoc]
    cases hr : tok.rootKeyId with
    | none =>
        have hf1 : f1 = ByteArray.empty := by simp [f1, hr]
        rw [hb1, hb2]
        simp [hf1]
    | some id =>
        have hf1 : f1 = fieldUInt32 1 id := by simp [f1, hr]
        have hp1 : (pre ++ f1).size = pre.size + f1.size := ba_size_append _ _
        have hle1 : pre.size + f1.size ≤ endPos := by simp only [endPos, hsz_all]; omega
        rw [hb1, hf1]
        rw [step_fieldUInt32 pre (f2 ++ f3 ++ f4 ++ post) endPos 1 id (by decide) (by decide)
          (by rw [← hf1]; exact hle1) (none, none, #[], none) (some id, none, #[], none) _ (by
            unfold rawTokenStep
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
            rw [decodeUInt32Field_at pre (f2 ++ f3 ++ f4 ++ post) endPos 1 id (by rw [← hf1]; exact hle1)])]
        rw [← hf1, ← hp1, hb2]
  rw [hstep1]
  have hle2 : (pre ++ f1).size + f2.size ≤ endPos := by simp only [endPos, hsz_all, ba_size_append]; omega
  rw [step_fieldMessage (pre ++ f1) (encodeSignedBlock tok.authority) (f3 ++ f4 ++ post) endPos 2
    (by decide) (by decide) hle2
    (tok.rootKeyId, none, #[], none) (tok.rootKeyId, some tok.authority, #[], none) _ (by
      unfold rawTokenStep
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at (pre ++ f1) (encodeSignedBlock tok.authority) _ endPos 2
        (decodeSignedBlockSlice depth') tok.authority hauthSz hle2
        (by simp only [endPos, hsz_all, ba_size_append, f2]; omega)
        (decodeSignedBlockSlice_encodeSignedBlock depth' _ _ tok.authority hd' hauthFit)])]
  have hb3 : (pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ post) = (pre ++ f1 ++ f2) ++ f3 ++ (f4 ++ post) := by
    simp [ba_append_assoc]
  have hp2 : (pre ++ f1 ++ f2).size = (pre ++ f1).size + f2.size := ba_size_append _ _
  rw [hb3, ← hp2]
  rw [decodeFields_blocks_list depth' endPos tok.rootKeyId (some tok.authority) none hd'
    tok.blocks.toList (pre ++ f1 ++ f2) (f4 ++ post) #[] hblksFit
    (by simp only [endPos, hsz_all, ba_size_append, f3]; omega)
    (by simp only [endPos, hsz_all, ba_size_append, f3]; omega)]
  have hblks_eq : (#[] : Array SignedBlock) ++ tok.blocks.toList.toArray = tok.blocks := by
    simp
  rw [hblks_eq]
  have hb4 : (pre ++ f1 ++ f2) ++ f3 ++ (f4 ++ post) = (pre ++ f1 ++ f2 ++ f3) ++ f4 ++ post := by
    simp [ba_append_assoc]
  have hp3 : (pre ++ f1 ++ f2 ++ f3).size = (pre ++ f1 ++ f2).size + f3.size := ba_size_append _ _
  have hle4 : (pre ++ f1 ++ f2 ++ f3).size + f4.size ≤ endPos := by
    simp only [endPos, hsz_all, ba_size_append]; omega
  rw [hb4, ← hp3]
  rw [step_fieldMessage (pre ++ f1 ++ f2 ++ f3) (encodeProof tok.proof) post endPos 4
    (by decide) (by decide) hle4
    (tok.rootKeyId, some tok.authority, tok.blocks, none)
    (tok.rootKeyId, some tok.authority, tok.blocks, some tok.proof) _ (by
      unfold rawTokenStep
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at (pre ++ f1 ++ f2 ++ f3) (encodeProof tok.proof) post endPos 4
        (decodeProofSlice depth') tok.proof hprSz hle4
        (by simp only [endPos, hsz_all, ba_size_append, f4]; omega)
        (decodeProofSlice_encodeProof depth' _ post tok.proof hprFit)])]
  have hend_eq : (pre ++ f1 ++ f2 ++ f3).size + f4.size = endPos := by
    simp only [endPos, hsz_all, ba_size_append]; omega
  rw [hend_eq, decodeFields_empty]
  rfl

theorem rawToken_roundtrip (tok : RawToken) (limits : DecodeLimits := {})
    (hd : 3 ≤ limits.maxDepth) (hfit : RawTokenFits64 tok)
    (hlim : (encodeRawToken tok).size ≤ limits.maxMessageSize) :
    decodeRawToken (encodeRawToken tok) limits = .ok tok := by
  unfold decodeRawToken decodeTopLevel
  have hng : ¬((encodeRawToken tok).size > limits.maxMessageSize) := by omega
  simp only [hng, ↓reduceIte]
  have h := decodeRawTokenSlice_encodeRawToken limits.maxDepth ByteArray.empty ByteArray.empty tok hd hfit
  simpa [ba_empty_append, ba_append_empty] using h

theorem encodePublicKey_injective (pk1 pk2 : PublicKey)
    (h1 : pk1.bytes.size < UInt64.size) (h2 : pk2.bytes.size < UInt64.size)
    (heq : encodePublicKey pk1 = encodePublicKey pk2) : pk1 = pk2 := by
  have d1 := decodePublicKeySlice_encodePublicKey 1 ByteArray.empty ByteArray.empty pk1 h1
  have d2 := decodePublicKeySlice_encodePublicKey 1 ByteArray.empty ByteArray.empty pk2 h2
  rw [heq] at d1
  exact Except.ok.inj (d1.symm.trans d2)

theorem encodeSignedBlock_injective (b1 b2 : SignedBlock)
    (h1 : SignedBlockFits64 b1) (h2 : SignedBlockFits64 b2)
    (heq : encodeSignedBlock b1 = encodeSignedBlock b2) : b1 = b2 := by
  have d1 := decodeSignedBlockSlice_encodeSignedBlock 2 ByteArray.empty ByteArray.empty b1 (by omega) h1
  have d2 := decodeSignedBlockSlice_encodeSignedBlock 2 ByteArray.empty ByteArray.empty b2 (by omega) h2
  rw [heq] at d1
  exact Except.ok.inj (d1.symm.trans d2)

theorem encodeRawToken_injective (t1 t2 : RawToken)
    (h1 : RawTokenFits64 t1) (h2 : RawTokenFits64 t2)
    (heq : encodeRawToken t1 = encodeRawToken t2) : t1 = t2 := by
  have d1 := decodeRawTokenSlice_encodeRawToken 3 ByteArray.empty ByteArray.empty t1 (by omega) h1
  have d2 := decodeRawTokenSlice_encodeRawToken 3 ByteArray.empty ByteArray.empty t2 (by omega) h2
  rw [heq] at d1
  exact Except.ok.inj (d1.symm.trans d2)

/-! #### Additional Datalog & Exchange Message Round-Trips -/

private theorem ba_empty_size : ByteArray.empty.size = 0 := rfl

theorem scope_roundtrip (s : Scope) (limits : DecodeLimits := {})
    (hlim : (encodeScope s).size ≤ limits.maxMessageSize) :
    decodeScope (encodeScope s) limits = .ok s := by
  unfold decodeScope decodeTopLevel
  have hng : ¬((encodeScope s).size > limits.maxMessageSize) := by omega
  simp only [hng, ↓reduceIte]
  have hw (b : ByteArray) : b = ByteArray.empty ++ b ++ ByteArray.empty := by simp
  cases s with
  | authority =>
      unfold decodeScopeSlice encodeScope
      dsimp only
      rw [hw (fieldVarint 1 0), ← ba_empty_size]
      rw [step_fieldVarint ByteArray.empty ByteArray.empty (ByteArray.empty ++ fieldVarint 1 0 ++ ByteArray.empty).size 1 0
        (by decide) (by decide) (by simp)
        (none : Option Scope) (some Scope.authority) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at ByteArray.empty ByteArray.empty _ 1 0 (by simp)]; rfl)]
      have he : ByteArray.empty.size + (fieldVarint 1 0).size = (ByteArray.empty ++ fieldVarint 1 0 ++ ByteArray.empty).size := by simp
      rw [he, decodeFields_empty]; rfl
  | previous =>
      unfold decodeScopeSlice encodeScope
      dsimp only
      rw [hw (fieldVarint 1 1), ← ba_empty_size]
      rw [step_fieldVarint ByteArray.empty ByteArray.empty (ByteArray.empty ++ fieldVarint 1 1 ++ ByteArray.empty).size 1 1
        (by decide) (by decide) (by simp)
        (none : Option Scope) (some Scope.previous) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at ByteArray.empty ByteArray.empty _ 1 1 (by simp)]; rfl)]
      have he : ByteArray.empty.size + (fieldVarint 1 1).size = (ByteArray.empty ++ fieldVarint 1 1 ++ ByteArray.empty).size := by simp
      rw [he, decodeFields_empty]; rfl
  | publicKey idx =>
      unfold decodeScopeSlice encodeScope
      dsimp only
      rw [hw (fieldInt64 2 idx), ← ba_empty_size]
      rw [step_fieldInt64 ByteArray.empty ByteArray.empty (ByteArray.empty ++ fieldInt64 2 idx ++ ByteArray.empty).size 2 idx
        (by decide) (by decide) (by simp)
        (none : Option Scope) (some (Scope.publicKey idx)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeInt64Field_at ByteArray.empty ByteArray.empty _ 2 idx (by simp)])]
      have he : ByteArray.empty.size + (fieldInt64 2 idx).size = (ByteArray.empty ++ fieldInt64 2 idx ++ ByteArray.empty).size := by simp
      rw [he, decodeFields_empty]; rfl

theorem mapKey_roundtrip (k : MapKey) (limits : DecodeLimits := {})
    (hlim : (encodeMapKey k).size ≤ limits.maxMessageSize) :
    decodeMapKey (encodeMapKey k) limits = .ok k := by
  unfold decodeMapKey decodeTopLevel
  have hng : ¬((encodeMapKey k).size > limits.maxMessageSize) := by omega
  simp only [hng, ↓reduceIte]
  have hw (b : ByteArray) : b = ByteArray.empty ++ b ++ ByteArray.empty := by simp
  cases k with
  | integer v =>
      unfold decodeMapKeySlice encodeMapKey
      dsimp only
      rw [hw (fieldInt64 1 v), ← ba_empty_size]
      rw [step_fieldInt64 ByteArray.empty ByteArray.empty (ByteArray.empty ++ fieldInt64 1 v ++ ByteArray.empty).size 1 v
        (by decide) (by decide) (by simp)
        (none : Option MapKey) (some (MapKey.integer v)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeInt64Field_at ByteArray.empty ByteArray.empty _ 1 v (by simp)])]
      have he : ByteArray.empty.size + (fieldInt64 1 v).size = (ByteArray.empty ++ fieldInt64 1 v ++ ByteArray.empty).size := by simp
      rw [he, decodeFields_empty]; rfl
  | string sym =>
      unfold decodeMapKeySlice encodeMapKey
      dsimp only
      rw [hw (fieldVarint 2 sym), ← ba_empty_size]
      rw [step_fieldVarint ByteArray.empty ByteArray.empty (ByteArray.empty ++ fieldVarint 2 sym ++ ByteArray.empty).size 2 sym
        (by decide) (by decide) (by simp)
        (none : Option MapKey) (some (MapKey.string sym)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at ByteArray.empty ByteArray.empty _ 2 sym (by simp)])]
      have he : ByteArray.empty.size + (fieldVarint 2 sym).size = (ByteArray.empty ++ fieldVarint 2 sym ++ ByteArray.empty).size := by simp
      rw [he, decodeFields_empty]; rfl

private theorem opUnary_nonFfi_roundtrip (depth : Nat) (k : UInt64) (u : OpUnary)
    (hk : encodeOpUnary u = fieldVarint 1 k)
    (hdec : (match k, (none : Option UInt64) with
      | 0, none   => Except.ok OpUnary.negate
      | 1, none   => Except.ok .parens
      | 2, none   => Except.ok .length
      | 3, none   => Except.ok .typeOf
      | 4, some n => Except.ok (.ffi n)
      | 4, none   => Except.error (DecodeError.invalidFfiName "OpUnary")
      | k, some _ => if k ≤ 3 then Except.error (DecodeError.invalidFfiName "OpUnary") else Except.error (DecodeError.invalidEnumValue "OpUnary.Kind" k)
      | k, none   => Except.error (DecodeError.invalidEnumValue "OpUnary.Kind" k)) = .ok u) :
    decodeOpUnarySlice depth (encodeOpUnary u) 0 (encodeOpUnary u).size = .ok u := by
  rw [hk]
  unfold decodeOpUnarySlice
  have hw : fieldVarint 1 k = ByteArray.empty ++ fieldVarint 1 k ++ ByteArray.empty := by simp
  rw [hw, ← ba_empty_size]
  rw [step_fieldVarint ByteArray.empty ByteArray.empty (ByteArray.empty ++ fieldVarint 1 k ++ ByteArray.empty).size 1 k
    (by decide) (by decide) (by simp) (none, none) (some k, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeVarintField_at ByteArray.empty ByteArray.empty _ 1 k (by simp)])]
  have he : ByteArray.empty.size + (fieldVarint 1 k).size = (ByteArray.empty ++ fieldVarint 1 k ++ ByteArray.empty).size := by simp
  rw [he, decodeFields_empty]
  exact hdec

theorem opUnary_roundtrip (u : OpUnary) (limits : DecodeLimits := {})
    (hlim : (encodeOpUnary u).size ≤ limits.maxMessageSize) :
    decodeOpUnary (encodeOpUnary u) limits = .ok u := by
  unfold decodeOpUnary decodeTopLevel
  have hng : ¬((encodeOpUnary u).size > limits.maxMessageSize) := by omega
  simp only [hng, ↓reduceIte]
  cases u with
  | ffi name =>
      unfold decodeOpUnarySlice encodeOpUnary
      simp only [opUnaryKindToUInt64]
      let f1 := fieldVarint 1 4
      let f2 := fieldVarint 2 name
      have hsz : (f1 ++ f2).size = f1.size + f2.size := ba_size_append _ _
      have hw1 : f1 ++ f2 = ByteArray.empty ++ f1 ++ f2 := by simp
      have hw2 : ByteArray.empty ++ f1 ++ f2 = f1 ++ f2 ++ ByteArray.empty := by simp
      have hle1 : ByteArray.empty.size + f1.size ≤ (ByteArray.empty ++ f1 ++ f2).size := by simp [hsz]
      rw [hw1, ← ba_empty_size]
      rw [step_fieldVarint ByteArray.empty f2 (ByteArray.empty ++ f1 ++ f2).size 1 4 (by decide) (by decide)
        hle1 (none, none) (some 4, none) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at ByteArray.empty f2 _ 1 4 hle1])]
      rw [hw2]
      have hpos1 : ByteArray.empty.size + f1.size = f1.size := by rw [ba_empty_size]; omega
      rw [hpos1]
      have hle2 : f1.size + f2.size ≤ (f1 ++ f2 ++ ByteArray.empty).size := by simp [hsz]
      rw [step_fieldVarint f1 ByteArray.empty (f1 ++ f2 ++ ByteArray.empty).size 2 name (by decide) (by decide)
        hle2 (some 4, none) (some 4, some name) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at f1 ByteArray.empty _ 2 name hle2])]
      have he : f1.size + f2.size = (f1 ++ f2 ++ ByteArray.empty).size := by simp [hsz]
      rw [he, decodeFields_empty]; rfl
  | negate => exact opUnary_nonFfi_roundtrip limits.maxDepth 0 .negate rfl rfl
  | parens => exact opUnary_nonFfi_roundtrip limits.maxDepth 1 .parens rfl rfl
  | length => exact opUnary_nonFfi_roundtrip limits.maxDepth 2 .length rfl rfl
  | typeOf => exact opUnary_nonFfi_roundtrip limits.maxDepth 3 .typeOf rfl rfl

private theorem opBinary_nonFfi_roundtrip (depth : Nat) (k : UInt64) (b : OpBinary)
    (hk : encodeOpBinary b = fieldVarint 1 k)
    (hdec : (match k, (none : Option UInt64) with
      | 0, none    => Except.ok OpBinary.lessThan
      | 1, none    => Except.ok .greaterThan
      | 2, none    => Except.ok .lessOrEqual
      | 3, none    => Except.ok .greaterOrEqual
      | 4, none    => Except.ok .equal
      | 5, none    => Except.ok .contains
      | 6, none    => Except.ok .prefixOp
      | 7, none    => Except.ok .suffixOp
      | 8, none    => Except.ok .regex
      | 9, none    => Except.ok .add
      | 10, none   => Except.ok .sub
      | 11, none   => Except.ok .mul
      | 12, none   => Except.ok .div
      | 13, none   => Except.ok .and
      | 14, none   => Except.ok .or
      | 15, none   => Except.ok .intersection
      | 16, none   => Except.ok .union
      | 17, none   => Except.ok .bitwiseAnd
      | 18, none   => Except.ok .bitwiseOr
      | 19, none   => Except.ok .bitwiseXor
      | 20, none   => Except.ok .notEqual
      | 21, none   => Except.ok .heterogeneousEqual
      | 22, none   => Except.ok .heterogeneousNotEqual
      | 23, none   => Except.ok .lazyAnd
      | 24, none   => Except.ok .lazyOr
      | 25, none   => Except.ok .all
      | 26, none   => Except.ok .any
      | 27, none   => Except.ok .get
      | 28, some n => Except.ok (.ffi n)
      | 28, none   => Except.error (DecodeError.invalidFfiName "OpBinary")
      | 29, none   => Except.ok .tryOr
      | k, some _  => if k ≤ 29 then Except.error (DecodeError.invalidFfiName "OpBinary") else Except.error (DecodeError.invalidEnumValue "OpBinary.Kind" k)
      | k, none    => Except.error (DecodeError.invalidEnumValue "OpBinary.Kind" k)) = .ok b) :
    decodeOpBinarySlice depth (encodeOpBinary b) 0 (encodeOpBinary b).size = .ok b := by
  rw [hk]
  unfold decodeOpBinarySlice
  have hw : fieldVarint 1 k = ByteArray.empty ++ fieldVarint 1 k ++ ByteArray.empty := by simp
  rw [hw, ← ba_empty_size]
  rw [step_fieldVarint ByteArray.empty ByteArray.empty (ByteArray.empty ++ fieldVarint 1 k ++ ByteArray.empty).size 1 k
    (by decide) (by decide) (by simp) (none, none) (some k, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeVarintField_at ByteArray.empty ByteArray.empty _ 1 k (by simp)])]
  have he : ByteArray.empty.size + (fieldVarint 1 k).size = (ByteArray.empty ++ fieldVarint 1 k ++ ByteArray.empty).size := by simp
  rw [he, decodeFields_empty]
  exact hdec

theorem opBinary_roundtrip (b : OpBinary) (limits : DecodeLimits := {})
    (hlim : (encodeOpBinary b).size ≤ limits.maxMessageSize) :
    decodeOpBinary (encodeOpBinary b) limits = .ok b := by
  unfold decodeOpBinary decodeTopLevel
  have hng : ¬((encodeOpBinary b).size > limits.maxMessageSize) := by omega
  simp only [hng, ↓reduceIte]
  cases b with
  | ffi name =>
      unfold decodeOpBinarySlice encodeOpBinary
      simp only [opBinaryKindToUInt64]
      let f1 := fieldVarint 1 28
      let f2 := fieldVarint 2 name
      have hsz : (f1 ++ f2).size = f1.size + f2.size := ba_size_append _ _
      have hw1 : f1 ++ f2 = ByteArray.empty ++ f1 ++ f2 := by simp
      have hw2 : ByteArray.empty ++ f1 ++ f2 = f1 ++ f2 ++ ByteArray.empty := by simp
      have hle1 : ByteArray.empty.size + f1.size ≤ (ByteArray.empty ++ f1 ++ f2).size := by simp [hsz]
      rw [hw1, ← ba_empty_size]
      rw [step_fieldVarint ByteArray.empty f2 (ByteArray.empty ++ f1 ++ f2).size 1 28 (by decide) (by decide)
        hle1 (none, none) (some 28, none) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at ByteArray.empty f2 _ 1 28 hle1])]
      rw [hw2]
      have hpos1 : ByteArray.empty.size + f1.size = f1.size := by rw [ba_empty_size]; omega
      rw [hpos1]
      have hle2 : f1.size + f2.size ≤ (f1 ++ f2 ++ ByteArray.empty).size := by simp [hsz]
      rw [step_fieldVarint f1 ByteArray.empty (f1 ++ f2 ++ ByteArray.empty).size 2 name (by decide) (by decide)
        hle2 (some 28, none) (some 28, some name) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at f1 ByteArray.empty _ 2 name hle2])]
      have he : f1.size + f2.size = (f1 ++ f2 ++ ByteArray.empty).size := by simp [hsz]
      rw [he, decodeFields_empty]; rfl
  | _ =>
      exact opBinary_nonFfi_roundtrip limits.maxDepth _ _ rfl rfl

theorem thirdPartyBlockContents_roundtrip (c : ThirdPartyBlockContents) (limits : DecodeLimits := {})
    (hd : 2 ≤ limits.maxDepth)
    (h1 : c.payload.size < UInt64.size)
    (h2 : c.externalSignature.signature.size < UInt64.size)
    (h3 : c.externalSignature.publicKey.bytes.size < UInt64.size)
    (h4 : (encodePublicKey c.externalSignature.publicKey).size < UInt64.size)
    (h5 : (encodeExternalSignature c.externalSignature).size < UInt64.size)
    (hlim : (encodeThirdPartyBlockContents c).size ≤ limits.maxMessageSize) :
    decodeThirdPartyBlockContents (encodeThirdPartyBlockContents c) limits = .ok c := by
  unfold decodeThirdPartyBlockContents decodeTopLevel
  have hng : ¬((encodeThirdPartyBlockContents c).size > limits.maxMessageSize) := by omega
  simp only [hng, ↓reduceIte]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : limits.maxDepth ≠ 0) with ⟨depth', hdeq⟩
  rw [hdeq]
  have hd' : 1 ≤ depth' := by omega
  unfold decodeThirdPartyBlockContentsSlice encodeThirdPartyBlockContents
  dsimp only
  let f1 := fieldBytes 1 c.payload
  let f2 := fieldMessage 2 (encodeExternalSignature c.externalSignature)
  have hsz : (f1 ++ f2).size = f1.size + f2.size := ba_size_append _ _
  have hw1 : f1 ++ f2 = ByteArray.empty ++ f1 ++ f2 := by simp
  have hw2 : ByteArray.empty ++ f1 ++ f2 = f1 ++ f2 ++ ByteArray.empty := by simp
  have hle1 : ByteArray.empty.size + f1.size ≤ (ByteArray.empty ++ f1 ++ f2).size := by simp [hsz]
  rw [hw1, ← ba_empty_size]
  rw [step_fieldBytes ByteArray.empty c.payload f2 (ByteArray.empty ++ f1 ++ f2).size 1 (by decide) (by decide)
    hle1 (none, none) (some c.payload, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at ByteArray.empty c.payload f2 _ 1 h1 hle1 (Nat.le_refl _)])]
  rw [hw2]
  have hpos1 : ByteArray.empty.size + f1.size = f1.size := by rw [ba_empty_size]; omega
  rw [hpos1]
  have hle2 : f1.size + f2.size ≤ (f1 ++ f2 ++ ByteArray.empty).size := by simp [hsz]
  rw [step_fieldMessage f1 (encodeExternalSignature c.externalSignature) ByteArray.empty
    (f1 ++ f2 ++ ByteArray.empty).size 2 (by decide) (by decide) hle2
    (some c.payload, none) (some c.payload, some c.externalSignature) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at f1 (encodeExternalSignature c.externalSignature) ByteArray.empty
        _ 2 (decodeExternalSignatureSlice depth') c.externalSignature h5 hle2 (Nat.le_refl _)
        (decodeExternalSignatureSlice_encodeExternalSignature depth' _ ByteArray.empty
          c.externalSignature hd' h2 h3 h4)])]
  have he : f1.size + f2.size = (f1 ++ f2 ++ ByteArray.empty).size := by simp [hsz]
  rw [he, decodeFields_empty]; rfl

/-! ### 6. SymbolTable Resolution & Third-Party Isolation Proofs -/

theorem defaultSymbols_size : defaultSymbols.size = 28 := rfl

theorem defaultSymbols_lt_offset : defaultSymbols.size < defaultSymbolOffset := by decide

theorem defaultSymbols_nodup :
    ∀ (i j : Fin defaultSymbols.size), defaultSymbols[i] = defaultSymbols[j] → i = j := by
  decide

private theorem findIdx?_some_getElem {α : Type} [BEq α] [LawfulBEq α]
    (arr : Array α) (x : α) (i : Nat) (h : arr.findIdx? (· == x) = some i) :
    ∃ hi : i < arr.size, arr[i]'hi = x := by
  rw [Array.findIdx?_eq_some_iff_getElem] at h
  rcases h with ⟨hi, hpred, _⟩
  exact ⟨hi, beq_iff_eq.mp hpred⟩

theorem resolve_intern_self (st : SymbolTable) (s : String)
    (hdef : st.defaultSymbols.size ≤ defaultSymbolOffset)
    (hbound : defaultSymbolOffset + st.symbols.size < UInt64.size) :
    let (st', idx) := st.intern s
    st'.resolve? idx = some s := by
  have hu64 : UInt64.size = 2 ^ 64 := rfl
  have hoff : defaultSymbolOffset = 1024 := rfl
  unfold SymbolTable.intern SymbolTable.indexOf?
  cases h1 : st.defaultSymbols.findIdx? (· == s) with
  | some i =>
      rcases findIdx?_some_getElem st.defaultSymbols s i h1 with ⟨hi, hget⟩
      have hlt : i < defaultSymbolOffset := Nat.lt_of_lt_of_le hi hdef
      have hmod : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by omega)
      simp [SymbolTable.resolve?, hmod, hlt, hi, hget]
  | none =>
      cases h2 : st.symbols.findIdx? (· == s) with
      | some i =>
          rcases findIdx?_some_getElem st.symbols s i h2 with ⟨hi, hget⟩
          have hmod : (defaultSymbolOffset + i).toUInt64.toNat = defaultSymbolOffset + i :=
            Nat.mod_eq_of_lt (by omega)
          have hge : ¬(defaultSymbolOffset + i < defaultSymbolOffset) := by omega
          dsimp only
          rw [SymbolTable.resolve?, hmod]
          simp [hge, hi, hget]
      | none =>
          have hmod : (defaultSymbolOffset + st.symbols.size).toUInt64.toNat =
              defaultSymbolOffset + st.symbols.size := Nat.mod_eq_of_lt hbound
          have hge : ¬(defaultSymbolOffset + st.symbols.size < defaultSymbolOffset) := by omega
          dsimp only
          rw [SymbolTable.resolve?, hmod]
          simp [hge]

theorem resolve_intern_preserves (st : SymbolTable) (s : String) (idx : UInt64) (existing : String)
    (h : st.resolve? idx = some existing) :
    (st.intern s).1.resolve? idx = some existing := by
  unfold SymbolTable.intern
  cases st.indexOf? s with
  | some _ => exact h
  | none =>
      unfold SymbolTable.resolve? at h ⊢
      dsimp only at h ⊢
      split at h
      · rename_i hlt; simp [hlt, h]
      · rename_i hge
        simp only [hge, ↓reduceIte] at h ⊢
        have hi : idx.toNat - defaultSymbolOffset < st.symbols.size :=
          (Array.getElem?_eq_some_iff.mp h).1
        rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi]
        exact h

private theorem appendBlockSymbols_preserves_aux (syms : List String) :
    ∀ (st st' : SymbolTable),
      syms.foldlM (m := Except SymbolError) (init := st) (fun acc s =>
        if (acc.indexOf? s).isSome then Except.error (.symbolOverlap s)
        else Except.ok { acc with symbols := acc.symbols.push s }) = Except.ok st' →
      st'.defaultSymbols = st.defaultSymbols ∧
      st'.publicKeys = st.publicKeys ∧
      st'.symbols = st.symbols ++ syms.toArray := by
  induction syms with
  | nil =>
      intro st st' h
      simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp
  | cons s ss ih =>
      intro st st' h
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
      by_cases hmem : (st.indexOf? s).isSome
      · simp [hmem] at h
      · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hd, hp, hs⟩ := ih { st with symbols := st.symbols.push s } st' h
        refine ⟨hd, hp, ?_⟩
        rw [hs]
        apply Array.ext'
        simp

private theorem appendBlockPublicKeys_preserves_aux (pks : List PublicKey) :
    ∀ (st st' : SymbolTable),
      pks.foldlM (m := Except SymbolError) (init := st) (fun acc pk =>
        if (acc.indexOfPublicKey? pk).isSome then Except.error .publicKeyOverlap
        else Except.ok { acc with publicKeys := acc.publicKeys.push pk }) = Except.ok st' →
      st'.defaultSymbols = st.defaultSymbols ∧
      st'.symbols = st.symbols ∧
      st'.publicKeys = st.publicKeys ++ pks.toArray := by
  induction pks with
  | nil =>
      intro st st' h
      simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp
  | cons pk rest ih =>
      intro st st' h
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
      by_cases hmem : (st.indexOfPublicKey? pk).isSome
      · simp [hmem] at h
      · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hd, hs, hp⟩ := ih { st with publicKeys := st.publicKeys.push pk } st' h
        refine ⟨hd, hs, ?_⟩
        rw [hp]
        apply Array.ext'
        simp

theorem extendBlock_append_structure (st st' : SymbolTable)
    (syms : Array String) (pks : Array PublicKey)
    (h : st.extendBlock syms pks = .ok st') :
    st'.defaultSymbols = st.defaultSymbols ∧
    st'.symbols = st.symbols ++ syms ∧
    st'.publicKeys = st.publicKeys ++ pks := by
  unfold SymbolTable.extendBlock SymbolTable.appendBlockSymbols SymbolTable.appendBlockPublicKeys at h
  simp only [Bind.bind, Except.bind] at h
  cases h1 : syms.foldlM (m := Except SymbolError) (init := st) (fun acc s =>
      if (acc.indexOf? s).isSome then Except.error (.symbolOverlap s)
      else Except.ok { acc with symbols := acc.symbols.push s }) with
  | error e => rw [h1] at h; cases h
  | ok st1 =>
      rw [h1] at h
      dsimp only at h
      rw [← Array.foldlM_toList] at h1 h
      have ⟨hd1, hp1, hs1⟩ := appendBlockSymbols_preserves_aux syms.toList st st1 h1
      have ⟨hd2, hs2, hp2⟩ := appendBlockPublicKeys_preserves_aux pks.toList st1 st' h
      refine ⟨hd2.trans hd1, ?_, ?_⟩
      · simpa using hs2.trans hs1
      · simpa [hp1] using hp2

theorem resolve_extendBlock_preserves (st st' : SymbolTable)
    (syms : Array String) (pks : Array PublicKey) (idx : UInt64) (existing : String)
    (hext : st.extendBlock syms pks = .ok st')
    (hres : st.resolve? idx = some existing) :
    st'.resolve? idx = some existing := by
  have ⟨hd, hs, _⟩ := extendBlock_append_structure st st' syms pks hext
  unfold SymbolTable.resolve? at hres ⊢
  dsimp only at hres ⊢
  rw [hd, hs]
  split at hres
  · rename_i hlt; simp [hlt, hres]
  · rename_i hge
    simp only [hge, ↓reduceIte] at hres ⊢
    have hi : idx.toNat - defaultSymbolOffset < st.symbols.size :=
      (Array.getElem?_eq_some_iff.mp hres).1
    rw [Array.getElem?_append_left hi]
    exact hres

theorem resolvePublicKey_extendBlock_preserves (st st' : SymbolTable)
    (syms : Array String) (pks : Array PublicKey) (idx : Nat) (existing : PublicKey)
    (hext : st.extendBlock syms pks = .ok st')
    (hres : st.resolvePublicKey? idx = some existing) :
    st'.resolvePublicKey? idx = some existing := by
  have ⟨_, _, hp⟩ := extendBlock_append_structure st st' syms pks hext
  unfold SymbolTable.resolvePublicKey? at hres ⊢
  rw [hp]
  have hi : idx < st.publicKeys.size := (Array.getElem?_eq_some_iff.mp hres).1
  rw [Array.getElem?_append_left hi]
  exact hres

/-- A third-party block NEVER mutates the token-wide symbol or public-key table. -/
theorem thirdParty_token_table_unchanged (tokenSt tokenSt' localSt : SymbolTable)
    (syms : Array String) (pks : Array PublicKey)
    (h : tokenSt.forBlock true syms pks = .ok (tokenSt', localSt)) :
    tokenSt' = tokenSt := by
  unfold SymbolTable.forBlock at h
  simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hiso : SymbolTable.isolated syms pks with
  | error e => rw [hiso] at h; cases h
  | ok st =>
      rw [hiso] at h
      exact (Prod.mk.inj (Except.ok.inj h)).1.symm

/-- A third-party block's effective table is completely independent of the token-wide table. -/
theorem thirdParty_isolated_independent (tokenSt1 tokenSt2 t1' t2' local1 local2 : SymbolTable)
    (syms : Array String) (pks : Array PublicKey)
    (h1 : tokenSt1.forBlock true syms pks = .ok (t1', local1))
    (h2 : tokenSt2.forBlock true syms pks = .ok (t2', local2)) :
    local1 = local2 := by
  unfold SymbolTable.forBlock at h1 h2
  simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h1 h2
  cases hiso : SymbolTable.isolated syms pks with
  | error e => rw [hiso] at h1; cases h1
  | ok st =>
      rw [hiso] at h1 h2
      have e1 := (Prod.mk.inj (Except.ok.inj h1)).2
      have e2 := (Prod.mk.inj (Except.ok.inj h2)).2
      exact e1.symm.trans e2

/-- Every non-default symbol and public key resolved by a third-party block comes solely from its own block lists. -/
theorem thirdParty_local_only (localSt : SymbolTable)
    (syms : Array String) (pks : Array PublicKey)
    (h : SymbolTable.isolated syms pks = .ok localSt) :
    localSt.defaultSymbols = defaultSymbols ∧
    localSt.symbols = syms ∧
    localSt.publicKeys = pks := by
  unfold SymbolTable.isolated at h
  have ⟨hd, hs, hp⟩ := extendBlock_append_structure SymbolTable.empty localSt syms pks h
  simpa [SymbolTable.empty] using And.intro hd (And.intro hs hp)

/-- An empty third-party block resolves zero user symbols (`≥ 1024`) and zero public keys. -/
theorem thirdParty_empty_resolves_no_token_entries (idx : UInt64) (pkIdx : Nat)
    (hidx : defaultSymbolOffset ≤ idx.toNat) :
    SymbolTable.isolated #[] #[] = .ok SymbolTable.empty ∧
    SymbolTable.empty.resolve? idx = none ∧
    SymbolTable.empty.resolvePublicKey? pkIdx = none := by
  refine ⟨rfl, ?_, ?_⟩
  · have hlt : ¬(idx.toNat < defaultSymbolOffset) := by omega
    simp [SymbolTable.resolve?, SymbolTable.empty, hlt]
  · simp [SymbolTable.resolvePublicKey?, SymbolTable.empty]

/-! ### 7. v1 Payload Tag Disjointness & Domain Separation -/

theorem tagBlock_ne_tagExternal :
    Payload.tagBlock ≠ Payload.tagExternal := by
  decide

private def v1Tags : Array ByteArray := #[
  Payload.tagBlock,
  Payload.tagExternal,
  Payload.tagVersion,
  Payload.tagPayload,
  Payload.tagAlgorithm,
  Payload.tagNextKey,
  Payload.tagPrevSig,
  Payload.tagExternalSig
]

theorem v1_tags_pairwise_distinct :
    ∀ (i j : Fin v1Tags.size), v1Tags[i] = v1Tags[j] → i = j := by
  decide

private theorem tagBlock_size_gt1 : 1 < Payload.tagBlock.size := by decide
private theorem tagBlock_get1 : Payload.tagBlock[1]'tagBlock_size_gt1 = 66 := by decide
private theorem tagExternal_size_gt1 : 1 < Payload.tagExternal.size := by decide
private theorem tagExternal_get1 : Payload.tagExternal[1]'tagExternal_size_gt1 = 69 := by decide

/-- No v1 block signature payload can ever collide with any v1 external signature payload
    (byte 1 is `'B'` = 0x42 vs `'E'` = 0x45). -/
theorem blockPayloadV1_ne_externalPayloadV1
    (d1 d2 : ByteArray) (nk : PublicKey)
    (ps1 es1 : Option Signature) (ps2 : Signature) :
    Payload.blockPayloadV1 d1 nk ps1 es1 ≠ Payload.externalPayloadV1 d2 ps2 := by
  intro heq
  have h1sz : 1 < (Payload.blockPayloadV1 d1 nk ps1 es1).size := by
    unfold Payload.blockPayloadV1
    have htb := tagBlock_size_gt1
    cases ps1 <;> cases es1 <;> simp only [ba_size_append] <;> omega
  have h2sz : 1 < (Payload.externalPayloadV1 d2 ps2).size := by
    unfold Payload.externalPayloadV1
    have hte := tagExternal_size_gt1
    simp only [ba_size_append]; omega
  have h1 : (Payload.blockPayloadV1 d1 nk ps1 es1)[1]'h1sz = 66 := by
    unfold Payload.blockPayloadV1
    cases ps1 <;> cases es1 <;>
      simp only [ba_append_assoc] <;>
      rw [ba_get_left Payload.tagBlock _ 1 tagBlock_size_gt1] <;>
      exact tagBlock_get1
  have h2 : (Payload.externalPayloadV1 d2 ps2)[1]'h2sz = 69 := by
    unfold Payload.externalPayloadV1
    simp only [ba_append_assoc]
    rw [ba_get_left Payload.tagExternal _ 1 tagExternal_size_gt1]
    exact tagExternal_get1
  have hcontra : (66 : UInt8) = 69 := by
    rw [← h1]
    simp only [heq]
    exact h2
  exact absurd hcontra (by decide)

end BiscuitProofs.Format
