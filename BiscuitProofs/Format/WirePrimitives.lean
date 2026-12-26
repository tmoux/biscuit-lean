import Biscuit.Format.Protobuf.Wire

/-! Wire-level Protobuf codec proofs: enum round-trips, `ByteArray` slice lemmas,
varint/zigzag/fixed/tag/bytes/string round-trips, and generic `decodeFields` stepping lemmas. -/

namespace BiscuitProofs.Format

open Biscuit.Crypto
open Biscuit.Datalog
open Biscuit.Format.Protobuf

/-! ### 1. Enum Round-Trips -/

theorem algorithm_roundtrip (a : Algorithm) :
    Algorithm.ofUInt32? a.toUInt32 = some a := by cases a <;> rfl

theorem algorithm_u64_roundtrip (a : Algorithm) :
    algorithmOfUInt64? a.toUInt32.toUInt64 = some a := by cases a <;> rfl

theorem wireType_roundtrip (wt : WireType) :
    WireType.ofUInt8? wt.toUInt64.toUInt8 = some wt := by cases wt <;> rfl

theorem checkKind_roundtrip (k : CheckKind) :
    checkKindOfUInt64? (checkKindToUInt64 k) = some k := by cases k <;> rfl

theorem policyKind_roundtrip (k : PolicyKind) :
    policyKindOfUInt64? (policyKindToUInt64 k) = some k := by cases k <;> rfl

theorem expectWireType_self (fn : UInt32) (wt : WireType) :
    expectWireType fn wt wt = .ok () := by cases wt <;> rfl

/-! ### 2. `ByteArray` Slice Lemmas -/

theorem ba_get_mid (pre mid post : ByteArray) (i : Nat) (h : i < mid.size) :
    (pre ++ mid ++ post)[pre.size + i]'(by simp; omega) = mid[i] := by
  rw [ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  simp

theorem ba_extract_mid (pre mid post : ByteArray) :
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size) = mid := by
  apply ByteArray.ext; apply Array.ext
  · simp
  · intro i h1 h2
    have hext : i < ((pre ++ mid ++ post).extract pre.size (pre.size + mid.size)).size := h1
    change ((pre ++ mid ++ post).extract pre.size (pre.size + mid.size))[i]'hext = mid[i]'h2
    rw [ByteArray.getElem_extract (by omega)]
    exact ba_get_mid pre mid post i h2

/-! ### 3. Bit-Arithmetic Helpers -/

private theorem testBit_ge_pow_false {n w i : Nat} (hn : n < 2 ^ w) (hi : w ≤ i) :
    n.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hi))

private theorem testBit_u32_byteSlice (n : UInt32) (k : UInt32) (hk : k.toNat < 32)
    (i : Nat) (hi : i < 32) :
    ((((n >>> k) &&& 0xFF).toUInt8.toUInt32 <<< k).toNat.testBit i) =
      (decide (k.toNat ≤ i ∧ i < k.toNat + 8) && n.toNat.testBit i) := by
  have hkmod : k.toNat % 32 = k.toNat := Nat.mod_eq_of_lt hk
  have h255 : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := rfl
  simp only [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
    UInt32.toNat_and, UInt32.toNat_shiftRight, hkmod, h255,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases h1 : k.toNat ≤ i <;> by_cases h2 : i < k.toNat + 8
  · simp [h1, h2, show i - k.toNat < 8 by omega, show k.toNat + (i - k.toNat) = i by omega]
  · simp [h1, h2, show ¬(i - k.toNat < 8) by omega]
  · simp [h1, h2]
  · simp [h1, h2]

private theorem testBit_u64_byteSlice (n : UInt64) (k : UInt64) (hk : k.toNat < 64)
    (i : Nat) (hi : i < 64) :
    ((((n >>> k) &&& 0xFF).toUInt8.toUInt64 <<< k).toNat.testBit i) =
      (decide (k.toNat ≤ i ∧ i < k.toNat + 8) && n.toNat.testBit i) := by
  have hkmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk
  have h255 : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
  simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
    UInt64.toNat_and, UInt64.toNat_shiftRight, hkmod, h255,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases h1 : k.toNat ≤ i <;> by_cases h2 : i < k.toNat + 8
  · simp [h1, h2, show i - k.toNat < 8 by omega, show k.toNat + (i - k.toNat) = i by omega]
  · simp [h1, h2, show ¬(i - k.toNat < 8) by omega]
  · simp [h1, h2]
  · simp [h1, h2]

/-! ### 4. Wire Primitive Round-Trips -/

private theorem encodeVarintAux_length_pos (fuel : Nat) (v : UInt64) :
    0 < (encodeVarintAux (fuel + 1) v).length := by
  unfold encodeVarintAux; split <;> simp

theorem encodeVarint_size_pos (n : UInt64) : 0 < (encodeVarint n).size := by
  simpa [encodeVarint, ByteArray.size] using encodeVarintAux_length_pos 9 n

private theorem varint_bv_small (v acc s : UInt64) (hv : v < 0x80) :
    (v.toUInt8 &&& 0x80) = 0 ∧
    (acc ||| ((v.toUInt8 &&& 0x7F).toUInt64 <<< s)) = (acc ||| (v <<< s)) := by
  have h : v.toNat < 128 := hv
  constructor
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    simp only [UInt8.toNat_toBitVec, UInt8.toNat_and, UInt64.toNat_toUInt8, Nat.testBit_and,
      Nat.mod_eq_of_lt (show v.toNat < 256 by omega), UInt8.toNat_zero, Nat.zero_testBit]
    by_cases h7 : i = 7
    · subst h7; simp [Nat.testBit_lt_two_pow (show v.toNat < 2 ^ 7 by omega)]
    · have : (128 : Nat).testBit i = false := by
        change (2 ^ 7).testBit i = false; rw [Nat.testBit_two_pow]; simp [Ne.symm h7]
      simp [this]
  · congr 2
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show v.toNat < 256 by omega),
      Nat.and_two_pow_sub_one_eq_mod _ 7, Nat.mod_eq_of_lt h]

private theorem varint_bv_step (v acc s : UInt64) (hs : s ≤ 56) :
    let b := ((v &&& 0x7F) ||| 0x80).toUInt8
    (b &&& 0x80) ≠ 0 ∧
    ((acc ||| ((b &&& 0x7F).toUInt64 <<< s)) ||| ((v >>> 7) <<< (s + 7))) = (acc ||| (v <<< s)) := by
  have hsNat : s.toNat ≤ 56 := hs
  constructor
  · intro heq
    have hbit := congrArg (fun x : UInt8 => x.toNat.testBit 7) heq
    simp [Nat.testBit_and, Nat.testBit_or] at hbit
    exact absurd (by decide : Nat.testBit 128 7 = true) (by simp [hbit (Or.inr (by decide))])
  · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    have hs7 : (s + 7).toNat = s.toNat + 7 := by
      change (s.toNat + 7) % 2 ^ 64 = s.toNat + 7; exact Nat.mod_eq_of_lt (by omega)
    have hm1 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
    have hm2 : (s + 7).toNat % 64 = s.toNat + 7 := by rw [hs7]; exact Nat.mod_eq_of_lt (by omega)
    have h7mod : (7 : UInt64).toNat % 64 = 7 := rfl
    simp only [UInt64.toNat_toBitVec, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt8.toNat_toUInt64, UInt8.toNat_and, UInt64.toNat_toUInt8, UInt64.toNat_and,
      hm1, hm2, h7mod, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : i < 64
    · simp only [hi, decide_true, Bool.true_and,
        show (127 : UInt64).toNat = 2 ^ 7 - 1 from rfl,
        show (127 : UInt8).toNat = 2 ^ 7 - 1 from rfl,
        show (128 : UInt64).toNat = 2 ^ 7 from rfl,
        Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
      by_cases h1 : i < s.toNat
      · simp [show ¬(s.toNat ≤ i) by omega, show ¬(s.toNat + 7 ≤ i) by omega]
      · by_cases h2 : i < s.toNat + 7
        · simp [show s.toNat ≤ i by omega, show ¬(s.toNat + 7 ≤ i) by omega,
            show i - s.toNat < 7 by omega, show i - s.toNat < 8 by omega,
            show 7 ≠ i - s.toNat by omega]
        · simp [show s.toNat ≤ i by omega, show s.toNat + 7 ≤ i by omega,
            show ¬(i - s.toNat < 7) by omega, show 7 + (i - (s.toNat + 7)) = i - s.toNat by omega]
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
      · have henc : encodeVarintAux (fuel' + 1) v = [v.toUInt8] := by simp [encodeVarintAux, hlt]
        rw [henc] at hmatch ⊢
        have ⟨hpos, hb⟩ : ∃ hbuf : pos < buf.size, buf[pos]'hbuf = v.toUInt8 := by
          simpa using hmatch 0 (by simp)
        have ⟨hmsb0, hval⟩ := varint_bv_small v acc (7 * k).toUInt64 hlt
        unfold decodeVarintLoop
        have hcond : (fuel' == 0 && decide (v.toUInt8 > 1)) = false := by
          cases hf : fuel' == 0
          · simp
          · have : fuel' = 0 := beq_iff_eq.mp hf
            have : k = 9 := by omega
            subst this
            have : ¬(v.toUInt8 > 1) := by
              show ¬(v.toNat % 256 > 1); omega
            simp [this]
        simp only [hpos, ↓reduceDIte, hb, hcond, Bool.false_eq_true, ↓reduceIte,
          hmsb0, beq_self_eq_true, List.length_singleton, hval]
      · have hlt9 : k < 9 := match Nat.lt_or_ge k 9 with
          | .inl h => h
          | .inr hge => by
              have : k = 9 := by omega
              subst this
              exact absurd (show v.toNat < 128 by omega) hlt
        obtain ⟨fuel'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel' ≠ 0)
        have henc : encodeVarintAux (fuel'' + 2) v =
            ((v &&& 0x7F) ||| 0x80).toUInt8 :: encodeVarintAux (fuel'' + 1) (v >>> 7) := by
          simp [encodeVarintAux, hlt]
        rw [henc] at hmatch ⊢
        have ⟨hpos, hb⟩ : ∃ hbuf : pos < buf.size, buf[pos]'hbuf = ((v &&& 0x7F) ||| 0x80).toUInt8 := by
          simpa using hmatch 0 (by simp)
        have hrest : ∀ i (hi : i < (encodeVarintAux (fuel'' + 1) (v >>> 7)).length),
            ∃ hbuf : (pos + 1) + i < buf.size,
              buf[(pos + 1) + i]'hbuf = (encodeVarintAux (fuel'' + 1) (v >>> 7))[i]'hi := fun i hi => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmatch (i + 1) (by simp; omega)
        have hs56 : (7 * k).toUInt64 ≤ 56 := by
          show (7 * k) % UInt64.size ≤ 56
          have : UInt64.size = 2 ^ 64 := rfl
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have ⟨hmsb1, hcomb⟩ := varint_bv_step v acc (7 * k).toUInt64 hs56
        have hsh : (7 * k).toUInt64 + 7 = (7 * (k + 1)).toUInt64 := by
          apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
          have : UInt64.size = 2 ^ 64 := rfl
          simp [Nat.mod_eq_of_lt (by omega : 7 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 7 * (k + 1) < 2 ^ 64)]; omega
        have hv' : (v >>> 7).toNat < 2 ^ (64 - 7 * (k + 1)) := by
          rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
          have hpow : 64 - 7 * k = 64 - 7 * (k + 1) + 7 := by omega
          rw [hpow, Nat.pow_add, Nat.mul_comm] at hv
          exact Nat.div_lt_of_lt_mul hv
        have hfne : (fuel'' + 1 == 0) = false := rfl
        unfold decodeVarintLoop
        simp only [hpos, ↓reduceDIte, hb, hfne, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hmsb1, List.length_cons, hsh]
        rw [decodeVarintLoop_aux fuel'' (k + 1) (v >>> 7) _ buf (pos + 1) (by omega) hv' hrest,
          ← hsh, hcomb]
        congr 2; omega

theorem decodeVarint_at (pre post : ByteArray) (n : UInt64) :
    decodeVarint (pre ++ encodeVarint n ++ post) pre.size =
      .ok (n, pre.size + (encodeVarint n).size) := by
  unfold decodeVarint
  have hmatch : ∀ i (hi : i < (encodeVarintAux 10 n).length),
      ∃ hbuf : pre.size + i < (pre ++ encodeVarint n ++ post).size,
        (pre ++ encodeVarint n ++ post)[pre.size + i]'hbuf = (encodeVarintAux 10 n)[i]'hi := by
    intro i hi
    have hmid : i < (encodeVarint n).size := by simpa [encodeVarint, ByteArray.size] using hi
    exact ⟨by simp; omega, by rw [ba_get_mid pre (encodeVarint n) post i hmid]; rfl⟩
  have h := decodeVarintLoop_aux 9 0 n 0 (pre ++ encodeVarint n ++ post) pre.size
    (by omega) (by simpa using n.toBitVec.isLt) hmatch
  have h0 : (0 : UInt64) ||| (n <<< 0) = n := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro i hi; simp
  have hlen : (encodeVarint n).size = (encodeVarintAux 10 n).length := by simp [encodeVarint, ByteArray.size]
  simpa [h0, hlen] using h

theorem decodeVarint_encodeVarint (n : UInt64) (rest : ByteArray) :
    decodeVarint (encodeVarint n ++ rest) 0 = .ok (n, (encodeVarint n).size) := by
  simpa using decodeVarint_at ByteArray.empty rest n

theorem decodeVarint_encodeVarint_exact (n : UInt64) :
    decodeVarint (encodeVarint n) 0 = .ok (n, (encodeVarint n).size) := by
  simpa using decodeVarint_encodeVarint n ByteArray.empty

theorem decodeUInt32_at (pre post : ByteArray) (n : UInt32) :
    decodeUInt32 (pre ++ encodeUInt32 n ++ post) pre.size =
      .ok (n, pre.size + (encodeUInt32 n).size) := by
  unfold decodeUInt32 encodeUInt32
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, decodeVarint_at]
  have hlt : n.toNat < 2 ^ 32 := n.toBitVec.isLt
  have hle : ¬(n.toUInt64 > 0xFFFFFFFF) := by
    show ¬(n.toUInt64.toNat > 0xFFFFFFFF); rw [UInt32.toNat_toUInt64]; omega
  have hrt : n.toUInt64.toUInt32 = n := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp
  simp [hle, hrt]

theorem decodeInt64_at (pre post : ByteArray) (n : Int64) :
    decodeInt64 (pre ++ encodeInt64 n ++ post) pre.size =
      .ok (n, pre.size + (encodeInt64 n).size) := by
  unfold decodeInt64 encodeInt64
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, decodeVarint_at]
  cases n; rfl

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
      by_cases hj : j = 0 <;> simp [hj, BitVec.getLsbD_and, BitVec.getLsbD_one]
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
    · have hi63 : i = 63 := by omega
      subst hi63
      simp [hs]
  · have hlt' : ¬(Int64.ofUInt64 u < 0) := fun h => hs (hmsb ▸ hlt.mp h)
    have hb0 : (u <<< 1 &&& 1 : UInt64) = 0 := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j _
      by_cases hj : j = 0 <;> simp [hj, BitVec.getLsbD_and, BitVec.getLsbD_one]
    have hz : (0 - 0 : UInt64).toBitVec.getLsbD i = false := by simp
    simp only [hlt', ↓reduceIte, hb0]
    change (((u <<< 1) >>> 1) ^^^ (0 - 0)).toBitVec.getLsbD i = u.toBitVec.getLsbD i
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
      BitVec.getLsbD_xor, hz]
    by_cases h63 : i < 63
    · have h1i : 1 + i < 64 := by omega
      simp [h1i, BitVec.getLsbD_eq_getElem hi]
    · have hi63 : i = 63 := by omega
      subst hi63
      rw [BitVec.getLsbD_eq_getElem (by omega)] at hs
      simp [hs]

theorem decodeSint64_at (pre post : ByteArray) (n : Int64) :
    decodeSint64 (pre ++ encodeSint64 n ++ post) pre.size =
      .ok (n, pre.size + (encodeSint64 n).size) := by
  unfold decodeSint64 encodeSint64
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, decodeVarint_at, decodeZigZag64_encodeZigZag64]

theorem decodeBool_at (pre post : ByteArray) (b : Bool) :
    decodeBool (pre ++ encodeBool b ++ post) pre.size =
      .ok (b, pre.size + (encodeBool b).size) := by
  unfold decodeBool encodeBool
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, decodeVarint_at]
  cases b <;> simp

theorem decodeFixed32_at (pre post : ByteArray) (n : UInt32) :
    decodeFixed32 (pre ++ encodeFixed32 n ++ post) pre.size =
      .ok (n, pre.size + 4) := by
  unfold decodeFixed32
  have hsz : (encodeFixed32 n).size = 4 := rfl
  have hlt : pre.size + 4 ≤ (pre ++ encodeFixed32 n ++ post).size := by simp [hsz]
  simp only [hlt, ↓reduceDIte]
  have hb (k : Nat) (hk : k < 4) := ba_get_mid pre (encodeFixed32 n) post k (by omega)
  have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
  rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
  congr 2
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32
  · have hb0' : (n &&& 0xFF).toUInt8.toUInt32 = (((n >>> 0) &&& 0xFF).toUInt8.toUInt32 <<< 0) := by
      apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp
    dsimp only [encodeFixed32]
    change (((n &&& 0xFF).toUInt8.toUInt32 ||| ((n >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8 |||
      ((n >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16 |||
      ((n >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24).toBitVec.toNat.testBit i) = n.toBitVec.toNat.testBit i
    rw [hb0']
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_or, Nat.testBit_or,
      testBit_u32_byteSlice n 0 (by decide) i hi,
      testBit_u32_byteSlice n 8 (by decide) i hi,
      testBit_u32_byteSlice n 16 (by decide) i hi,
      testBit_u32_byteSlice n 24 (by decide) i hi]
    cases n.toNat.testBit i <;> simp <;> omega
  · rw [testBit_ge_pow_false (BitVec.isLt _) (by omega), testBit_ge_pow_false (BitVec.isLt _) (by omega)]

theorem decodeFixed64_at (pre post : ByteArray) (n : UInt64) :
    decodeFixed64 (pre ++ encodeFixed64 n ++ post) pre.size =
      .ok (n, pre.size + 8) := by
  unfold decodeFixed64
  have hsz : (encodeFixed64 n).size = 8 := rfl
  have hlt : pre.size + 8 ≤ (pre ++ encodeFixed64 n ++ post).size := by simp [hsz]
  simp only [hlt, ↓reduceDIte]
  have hb (k : Nat) (hk : k < 8) := ba_get_mid pre (encodeFixed64 n) post k (by omega)
  have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
  rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  congr 2
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 64
  · have hb0' : (n &&& 0xFF).toUInt8.toUInt64 = (((n >>> 0) &&& 0xFF).toUInt8.toUInt64 <<< 0) := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp
    dsimp only [encodeFixed64]
    change (((n &&& 0xFF).toUInt8.toUInt64 ||| ((n >>> 8) &&& 0xFF).toUInt8.toUInt64 <<< 8 |||
      ((n >>> 16) &&& 0xFF).toUInt8.toUInt64 <<< 16 ||| ((n >>> 24) &&& 0xFF).toUInt8.toUInt64 <<< 24 |||
      ((n >>> 32) &&& 0xFF).toUInt8.toUInt64 <<< 32 ||| ((n >>> 40) &&& 0xFF).toUInt8.toUInt64 <<< 40 |||
      ((n >>> 48) &&& 0xFF).toUInt8.toUInt64 <<< 48 |||
      ((n >>> 56) &&& 0xFF).toUInt8.toUInt64 <<< 56).toBitVec.toNat.testBit i) = n.toBitVec.toNat.testBit i
    rw [hb0']
    simp only [UInt64.toNat_toBitVec, UInt64.toNat_or, Nat.testBit_or,
      testBit_u64_byteSlice n 0 (by decide) i hi,
      testBit_u64_byteSlice n 8 (by decide) i hi,
      testBit_u64_byteSlice n 16 (by decide) i hi,
      testBit_u64_byteSlice n 24 (by decide) i hi,
      testBit_u64_byteSlice n 32 (by decide) i hi,
      testBit_u64_byteSlice n 40 (by decide) i hi,
      testBit_u64_byteSlice n 48 (by decide) i hi,
      testBit_u64_byteSlice n 56 (by decide) i hi]
    cases n.toNat.testBit i <;> simp <;> omega
  · rw [testBit_ge_pow_false (BitVec.isLt _) (by omega), testBit_ge_pow_false (BitVec.isLt _) (by omega)]

theorem decodeTag_at (pre post : ByteArray) (fn : UInt32) (wt : WireType)
    (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF) :
    decodeTag (pre ++ encodeTag fn wt ++ post) pre.size =
      .ok (fn, wt, pre.size + (encodeTag fn wt).size) := by
  unfold decodeTag encodeTag
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, decodeVarint_at]
  have hfnNat : fn.toNat ≤ 0x1FFFFFFF := h2
  have hfnPos : 0 < fn.toNat := h1
  have hwtNat : wt.toUInt64.toNat < 8 := by cases wt <;> decide
  have hfn_eq : (((fn.toUInt64 <<< 3) ||| wt.toUInt64) >>> 3) = fn.toUInt64 := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    have h3 : (3 : UInt64).toNat % 64 = 3 := rfl
    simp only [UInt64.toNat_toBitVec, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
      h3, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have hwt0 : wt.toUInt64.toNat.testBit (3 + i) = false := testBit_ge_pow_false (w := 3) hwtNat (by omega)
    by_cases h61 : 3 + i < 64
    · simp [h61, show 3 ≤ 3 + i by omega, hwt0, Nat.add_sub_cancel_left]
    · have hfn0 : fn.toNat.testBit i = false :=
        testBit_ge_pow_false (n := fn.toNat) (w := 29) (by omega) (by omega)
      simp [h61, hwt0, hfn0]
  have hwt_eq : (((fn.toUInt64 <<< 3) ||| wt.toUInt64) &&& 7).toUInt8 = wt.toUInt64.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq; intro i
    have h3 : (3 : UInt64).toNat % 64 = 3 := rfl
    simp only [UInt8.toNat_toBitVec, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, h3, Nat.testBit_mod_two_pow, Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_shiftLeft, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    by_cases h3i : i < 3
    · simp [h3i, show i < 8 by omega, show ¬(3 ≤ i) by omega]
    · have hwt0 : wt.toUInt64.toNat.testBit i = false :=
        testBit_ge_pow_false (n := wt.toUInt64.toNat) (w := 3) hwtNat (by omega)
      simp [h3i, hwt0]
  have hnz : (fn.toUInt64 == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
    have := congrArg UInt64.toNat h; rw [UInt32.toNat_toUInt64] at this; change _ = 0 at this; omega
  have hle : ¬(fn.toUInt64 > 0x1FFFFFFF) := by
    show ¬(fn.toUInt64.toNat > 0x1FFFFFFF); rw [UInt32.toNat_toUInt64]; omega
  have hcast : fn.toUInt64.toUInt32 = fn := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp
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
      pre ++ encodeVarint data.size.toUInt64 ++ (data ++ post) := by simp [ByteArray.append_assoc]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, decodeVarint_at]
  dsimp only
  have htoNat : data.size.toUInt64.toNat = data.size := Nat.mod_eq_of_lt hsz
  rw [htoNat]
  simp only [ByteArray.size_append] at hend ⊢
  simp only [show pre.size + (encodeVarint data.size.toUInt64).size ≤ endPos by omega,
    show data.size ≤ endPos - (pre.size + (encodeVarint data.size.toUInt64).size) by omega,
    show pre.size + (encodeVarint data.size.toUInt64).size + data.size ≤
      pre.size + (encodeVarint data.size.toUInt64).size + (data.size + post.size) by omega,
    decide_true, Bool.and_self, ↓reduceIte]
  have heq2 : pre ++ encodeVarint data.size.toUInt64 ++ (data ++ post) =
      (pre ++ encodeVarint data.size.toUInt64) ++ data ++ post := by simp [ByteArray.append_assoc]
  have hszpre : (pre ++ encodeVarint data.size.toUInt64).size =
      pre.size + (encodeVarint data.size.toUInt64).size := ByteArray.size_append
  rw [heq2, ← hszpre, ba_extract_mid, hszpre, Nat.add_assoc]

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
  simp [String.fromUTF8?, s.isValidUTF8]

/-! ### 5. Generic `decodeFields` Stepping Framework -/

private theorem decodeFieldsLoop_fuel_irrel {α : Type} (buf : ByteArray) (endPos : Nat)
    (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat)) :
    ∀ (f1 f2 cur : Nat) (st : α),
      endPos - cur ≤ f1 → endPos - cur ≤ f2 →
      decodeFieldsLoop buf endPos step f1 cur st = decodeFieldsLoop buf endPos step f2 cur st
  | f1, f2, cur, st, hf1, hf2 => by
      by_cases hge : cur ≥ endPos
      · unfold decodeFieldsLoop; simp [hge]
      · cases f1 with
        | zero => omega
        | succ f1' =>
            cases f2 with
            | zero => omega
            | succ f2' =>
                unfold decodeFieldsLoop
                simp only [hge, ↓reduceIte]
                cases decodeTag buf cur with
                | error _ => rfl
                | ok res =>
                    rcases res with ⟨fn, wt, afterTag⟩
                    by_cases ha : afterTag > endPos
                    · simp [ha]
                    · simp only [ha, ↓reduceIte]
                      cases step st fn wt afterTag with
                      | error _ => rfl
                      | ok res2 =>
                          rcases res2 with ⟨st', nextPos⟩
                          by_cases hbad : nextPos ≤ cur || nextPos > endPos
                          · simp [hbad]
                          · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                            have hlt : cur < nextPos := by
                              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
                            exact decodeFieldsLoop_fuel_irrel buf endPos step f1' f2' nextPos st'
                              (by omega) (by omega)

theorem decodeFields_empty {α : Type} (buf : ByteArray) (pos : Nat) (init : α)
    (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat)) :
    decodeFields buf pos pos init step = .ok init := by
  simp [decodeFields, decodeFieldsLoop]

theorem decodeFields_step {α : Type} (buf : ByteArray) (pos endPos : Nat)
    (init st' : α) (fn : UInt32) (wt : WireType) (afterTag nextPos : Nat)
    (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hlt : pos < endPos)
    (htag : decodeTag buf pos = .ok (fn, wt, afterTag))
    (ha : afterTag ≤ endPos)
    (hstep : step init fn wt afterTag = .ok (st', nextPos))
    (hprog : pos < nextPos)
    (hnext : nextPos ≤ endPos) :
    decodeFields buf pos endPos init step = decodeFields buf nextPos endPos st' step := by
  obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : endPos - pos ≠ 0)
  have hnbad : (nextPos ≤ pos || nextPos > endPos) = false := by
    simp [Nat.not_le.mpr hprog, Nat.not_lt.mpr hnext]
  conv =>
    lhs
    unfold decodeFields
    rw [hf']
    unfold decodeFieldsLoop
    simp only [show ¬(pos ≥ endPos) by omega, ↓reduceIte, htag,
      show ¬(afterTag > endPos) by omega, hstep, hnbad, Bool.false_eq_true]
  exact decodeFieldsLoop_fuel_irrel buf endPos step f' (endPos - nextPos) nextPos st'
    (by omega) (by omega)

/-- Generic tagged-field stepping lemma: advances `decodeFields` past any `encodeTag fn wt ++ payload` field. -/
theorem step_tagged_field {α : Type} (pre payload post : ByteArray) (endPos : Nat)
    (fn : UInt32) (wt : WireType) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (encodeTag fn wt ++ payload).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn wt (pre.size + (encodeTag fn wt).size) =
      .ok (st', pre.size + (encodeTag fn wt ++ payload).size)) :
    decodeFields (pre ++ (encodeTag fn wt ++ payload) ++ post) pre.size endPos init step =
      decodeFields (pre ++ (encodeTag fn wt ++ payload) ++ post)
        (pre.size + (encodeTag fn wt ++ payload).size) endPos st' step := by
  have hpos_tag : 0 < (encodeTag fn wt).size := encodeVarint_size_pos _
  have hsz : (encodeTag fn wt ++ payload).size = (encodeTag fn wt).size + payload.size := ByteArray.size_append
  have htag : decodeTag (pre ++ (encodeTag fn wt ++ payload) ++ post) pre.size =
      .ok (fn, wt, pre.size + (encodeTag fn wt).size) := by
    rw [show pre ++ (encodeTag fn wt ++ payload) ++ post = pre ++ encodeTag fn wt ++ (payload ++ post) by
      simp [ByteArray.append_assoc]]
    exact decodeTag_at pre (payload ++ post) fn wt h1 h2
  exact decodeFields_step _ _ _ _ _ _ _ _ _ _ (by omega) htag (by omega) hstep (by omega) hend

theorem step_fieldVarint {α : Type} (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : UInt64) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldVarint fn v).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .varint (pre.size + (encodeTag fn .varint).size) =
      .ok (st', pre.size + (fieldVarint fn v).size)) :
    decodeFields (pre ++ fieldVarint fn v ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldVarint fn v ++ post) (pre.size + (fieldVarint fn v).size) endPos st' step :=
  step_tagged_field pre (encodeVarint v) post endPos fn .varint h1 h2 hend init st' step hstep

theorem step_fieldBytes {α : Type} (pre data post : ByteArray) (endPos : Nat)
    (fn : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldBytes fn data).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .lengthDelimited (pre.size + (encodeTag fn .lengthDelimited).size) =
      .ok (st', pre.size + (fieldBytes fn data).size)) :
    decodeFields (pre ++ fieldBytes fn data ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldBytes fn data ++ post) (pre.size + (fieldBytes fn data).size) endPos st' step :=
  step_tagged_field pre (encodeBytes data) post endPos fn .lengthDelimited h1 h2 hend init st' step hstep

theorem step_fieldUInt32 {α : Type} (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldUInt32 fn v).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .varint (pre.size + (encodeTag fn .varint).size) =
      .ok (st', pre.size + (fieldUInt32 fn v).size)) :
    decodeFields (pre ++ fieldUInt32 fn v ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldUInt32 fn v ++ post) (pre.size + (fieldUInt32 fn v).size) endPos st' step :=
  step_fieldVarint pre post endPos fn v.toUInt64 h1 h2 hend init st' step hstep

theorem step_fieldInt64 {α : Type} (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (v : Int64) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldInt64 fn v).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .varint (pre.size + (encodeTag fn .varint).size) =
      .ok (st', pre.size + (fieldInt64 fn v).size)) :
    decodeFields (pre ++ fieldInt64 fn v ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldInt64 fn v ++ post) (pre.size + (fieldInt64 fn v).size) endPos st' step :=
  step_fieldVarint pre post endPos fn v.toUInt64 h1 h2 hend init st' step hstep

theorem step_fieldMessage {α : Type} (pre body post : ByteArray) (endPos : Nat)
    (fn : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldMessage fn body).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .lengthDelimited (pre.size + (encodeTag fn .lengthDelimited).size) =
      .ok (st', pre.size + (fieldMessage fn body).size)) :
    decodeFields (pre ++ fieldMessage fn body ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldMessage fn body ++ post) (pre.size + (fieldMessage fn body).size) endPos st' step :=
  step_fieldBytes pre body post endPos fn h1 h2 hend init st' step hstep

theorem decodeVarintField_at (pre post : ByteArray) (endPos : Nat) (fn : UInt32) (v : UInt64)
    (hend : pre.size + (fieldVarint fn v).size ≤ endPos) :
    decodeVarintField (pre ++ fieldVarint fn v ++ post) fn .varint
      (pre.size + (encodeTag fn .varint).size) endPos =
      .ok (v, pre.size + (fieldVarint fn v).size) := by
  have hsz : (fieldVarint fn v).size = (encodeTag fn .varint).size + (encodeVarint v).size := ByteArray.size_append
  have heq : pre ++ fieldVarint fn v ++ post = (pre ++ encodeTag fn .varint) ++ encodeVarint v ++ post := by
    simp [fieldVarint, ByteArray.append_assoc]
  have hpre : (pre ++ encodeTag fn .varint).size = pre.size + (encodeTag fn .varint).size := ByteArray.size_append
  unfold decodeVarintField
  rw [expectWireType_self]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeVarint_at]; dsimp only
  simp [hpre, hsz, Nat.add_assoc]; omega

theorem decodeUInt32Field_at (pre post : ByteArray) (endPos : Nat) (fn : UInt32) (v : UInt32)
    (hend : pre.size + (fieldUInt32 fn v).size ≤ endPos) :
    decodeUInt32Field (pre ++ fieldUInt32 fn v ++ post) fn .varint
      (pre.size + (encodeTag fn .varint).size) endPos =
      .ok (v, pre.size + (fieldUInt32 fn v).size) := by
  have hsz : (fieldUInt32 fn v).size = (encodeTag fn .varint).size + (encodeUInt32 v).size := ByteArray.size_append
  have heq : pre ++ fieldUInt32 fn v ++ post = (pre ++ encodeTag fn .varint) ++ encodeUInt32 v ++ post := by
    simp [fieldUInt32, fieldVarint, encodeUInt32, ByteArray.append_assoc]
  have hpre : (pre ++ encodeTag fn .varint).size = pre.size + (encodeTag fn .varint).size := ByteArray.size_append
  unfold decodeUInt32Field
  rw [expectWireType_self]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeUInt32_at]; dsimp only
  simp [hpre, hsz, Nat.add_assoc]; omega

theorem decodeInt64Field_at (pre post : ByteArray) (endPos : Nat) (fn : UInt32) (v : Int64)
    (hend : pre.size + (fieldInt64 fn v).size ≤ endPos) :
    decodeInt64Field (pre ++ fieldInt64 fn v ++ post) fn .varint
      (pre.size + (encodeTag fn .varint).size) endPos =
      .ok (v, pre.size + (fieldInt64 fn v).size) := by
  have hsz : (fieldInt64 fn v).size = (encodeTag fn .varint).size + (encodeInt64 v).size := ByteArray.size_append
  have heq : pre ++ fieldInt64 fn v ++ post = (pre ++ encodeTag fn .varint) ++ encodeInt64 v ++ post := by
    simp [fieldInt64, fieldVarint, encodeInt64, ByteArray.append_assoc]
  have hpre : (pre ++ encodeTag fn .varint).size = pre.size + (encodeTag fn .varint).size := ByteArray.size_append
  unfold decodeInt64Field
  rw [expectWireType_self]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeInt64_at]; dsimp only
  simp [hpre, hsz, Nat.add_assoc]; omega

theorem decodeBytesField_at (pre data post : ByteArray) (endPos : Nat)
    (fn : UInt32) (hsz : data.size < UInt64.size)
    (hend : pre.size + (fieldBytes fn data).size ≤ endPos)
    (hebuf : endPos ≤ (pre ++ fieldBytes fn data ++ post).size) :
    decodeBytesField (pre ++ fieldBytes fn data ++ post) fn .lengthDelimited
      (pre.size + (encodeTag fn .lengthDelimited).size) endPos =
      .ok (data, pre.size + (fieldBytes fn data).size) := by
  have hszf : (fieldBytes fn data).size = (encodeTag fn .lengthDelimited).size + (encodeBytes data).size :=
    ByteArray.size_append
  have heq : pre ++ fieldBytes fn data ++ post =
      (pre ++ encodeTag fn .lengthDelimited) ++ encodeBytes data ++ post := by
    simp [fieldBytes, ByteArray.append_assoc]
  have hpre : (pre ++ encodeTag fn .lengthDelimited).size = pre.size + (encodeTag fn .lengthDelimited).size :=
    ByteArray.size_append
  unfold decodeBytesField
  rw [expectWireType_self]; simp only [Bind.bind, Except.bind]
  rw [heq, ← hpre, decodeBytes_at _ data post endPos hsz (by omega) (by rw [← heq]; exact hebuf),
    hpre, hszf, Nat.add_assoc]

theorem decodeSubmessage_at {α : Type} (pre body post : ByteArray) (endPos : Nat)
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
    simp [fieldMessage, fieldBytes, encodeBytes, ByteArray.append_assoc]
  have hpre : (pre ++ encodeTag fn .lengthDelimited).size = pre.size + (encodeTag fn .lengthDelimited).size :=
    ByteArray.size_append
  have htoNat : body.size.toUInt64.toNat = body.size := Nat.mod_eq_of_lt hsz
  unfold decodeSubmessage
  rw [expectWireType_self]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeVarint_at]; dsimp only
  rw [htoNat]
  simp only [show (pre ++ encodeTag fn .lengthDelimited).size + (encodeVarint body.size.toUInt64).size ≤ endPos by omega,
    show body.size ≤ endPos - ((pre ++ encodeTag fn .lengthDelimited).size + (encodeVarint body.size.toUInt64).size) by omega,
    show (pre ++ encodeTag fn .lengthDelimited).size + (encodeVarint body.size.toUInt64).size + body.size ≤
      ((pre ++ encodeTag fn .lengthDelimited) ++ encodeVarint body.size.toUInt64 ++ (body ++ post)).size by simp,
    decide_true, Bool.and_self, ↓reduceIte]
  have heq2 : (pre ++ encodeTag fn .lengthDelimited) ++ encodeVarint body.size.toUInt64 ++ (body ++ post) =
      (pre ++ encodeTag fn .lengthDelimited ++ encodeVarint body.size.toUInt64) ++ body ++ post := by
    simp [ByteArray.append_assoc]
  have hpre2 : (pre ++ encodeTag fn .lengthDelimited ++ encodeVarint body.size.toUInt64).size =
      (pre ++ encodeTag fn .lengthDelimited).size + (encodeVarint body.size.toUInt64).size := ByteArray.size_append
  rw [heq2, ← hpre2, hdec]; dsimp only; congr 2; omega

theorem decodeBoolField_at (pre post : ByteArray) (endPos : Nat) (fn : UInt32) (b : Bool)
    (hend : pre.size + (fieldBool fn b).size ≤ endPos) :
    decodeBoolField (pre ++ fieldBool fn b ++ post) fn .varint
      (pre.size + (encodeTag fn .varint).size) endPos =
      .ok (b, pre.size + (fieldBool fn b).size) := by
  have hsz : (fieldBool fn b).size = (encodeTag fn .varint).size + (encodeBool b).size := by
    cases b <;> simp [fieldBool, fieldVarint, encodeBool]
  have heq : pre ++ fieldBool fn b ++ post = (pre ++ encodeTag fn .varint) ++ encodeBool b ++ post := by
    cases b <;> simp [fieldBool, fieldVarint, encodeBool, ByteArray.append_assoc]
  have hpre : (pre ++ encodeTag fn .varint).size = pre.size + (encodeTag fn .varint).size := ByteArray.size_append
  unfold decodeBoolField
  rw [expectWireType_self]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [heq, ← hpre, decodeBool_at]; dsimp only
  simp [hpre, hsz, Nat.add_assoc]; omega

theorem decodeStringField_at (pre post : ByteArray) (endPos : Nat) (fn : UInt32) (s : String)
    (hsz : s.toUTF8.size < UInt64.size)
    (hend : pre.size + (fieldString fn s).size ≤ endPos)
    (hebuf : endPos ≤ (pre ++ fieldString fn s ++ post).size) :
    decodeStringField (pre ++ fieldString fn s ++ post) fn .lengthDelimited
      (pre.size + (encodeTag fn .lengthDelimited).size) endPos =
      .ok (s, pre.size + (fieldString fn s).size) := by
  have hszf : (fieldString fn s).size = (encodeTag fn .lengthDelimited).size + (encodeString s).size :=
    ByteArray.size_append
  have heq : pre ++ fieldString fn s ++ post =
      (pre ++ encodeTag fn .lengthDelimited) ++ encodeString s ++ post := by
    simp [fieldString, fieldBytes, encodeString, ByteArray.append_assoc]
  have hpre : (pre ++ encodeTag fn .lengthDelimited).size = pre.size + (encodeTag fn .lengthDelimited).size :=
    ByteArray.size_append
  unfold decodeStringField
  rw [expectWireType_self]; simp only [Bind.bind, Except.bind]
  rw [heq, ← hpre, decodeString_at _ post s endPos hsz (by omega) (by rw [← heq]; exact hebuf),
    hpre, hszf, Nat.add_assoc]

theorem step_fieldBool {α : Type} (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (b : Bool) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldBool fn b).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .varint (pre.size + (encodeTag fn .varint).size) =
      .ok (st', pre.size + (fieldBool fn b).size)) :
    decodeFields (pre ++ fieldBool fn b ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldBool fn b ++ post) (pre.size + (fieldBool fn b).size) endPos st' step :=
  step_fieldVarint pre post endPos fn (if b then 1 else 0) h1 h2 hend init st' step hstep

theorem step_fieldString {α : Type} (pre post : ByteArray) (endPos : Nat)
    (fn : UInt32) (s : String) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hend : pre.size + (fieldString fn s).size ≤ endPos)
    (init st' : α) (step : α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (hstep : step init fn .lengthDelimited (pre.size + (encodeTag fn .lengthDelimited).size) =
      .ok (st', pre.size + (fieldString fn s).size)) :
    decodeFields (pre ++ fieldString fn s ++ post) pre.size endPos init step =
      decodeFields (pre ++ fieldString fn s ++ post) (pre.size + (fieldString fn s).size) endPos st' step :=
  step_fieldBytes pre s.toUTF8 post endPos fn h1 h2 hend init st' step hstep

/-! ### 6. Wire Size Bounds & Generic `decodeFields` Combinators -/

private theorem encodeVarintAux_length_le (fuel : Nat) (v : UInt64) :
    (encodeVarintAux fuel v).length ≤ fuel := by
  induction fuel generalizing v with
  | zero => simp [encodeVarintAux]
  | succ fuel' ih =>
      unfold encodeVarintAux
      split
      · simp
      · simp [Nat.succ_le_succ (ih _)]

theorem encodeVarint_size_le (n : UInt64) : (encodeVarint n).size ≤ 10 := by
  simpa [encodeVarint, ByteArray.size] using encodeVarintAux_length_le 10 n

theorem encodeTag_size_le (fn : UInt32) (wt : WireType) : (encodeTag fn wt).size ≤ 10 :=
  encodeVarint_size_le _

theorem fieldVarint_size_le (fn : UInt32) (v : UInt64) : (fieldVarint fn v).size ≤ 20 := by
  have h1 := encodeTag_size_le fn .varint
  have h2 := encodeVarint_size_le v
  simp only [fieldVarint, ByteArray.size_append]; omega

theorem fieldInt64_size_le (fn : UInt32) (v : Int64) : (fieldInt64 fn v).size ≤ 20 :=
  fieldVarint_size_le fn v.toUInt64

theorem fieldUInt32_size_le (fn : UInt32) (v : UInt32) : (fieldUInt32 fn v).size ≤ 20 :=
  fieldVarint_size_le fn v.toUInt64

theorem size_le_fieldBytes (fn : UInt32) (b : ByteArray) : b.size ≤ (fieldBytes fn b).size := by
  simp [fieldBytes, encodeBytes]; omega

theorem size_le_fieldString (fn : UInt32) (s : String) : s.toUTF8.size ≤ (fieldString fn s).size :=
  size_le_fieldBytes fn s.toUTF8

theorem size_le_fieldMessage (fn : UInt32) (b : ByteArray) : b.size ≤ (fieldMessage fn b).size :=
  size_le_fieldBytes fn b

theorem foldl_append_shift {β : Type} (f : β → ByteArray) (base : ByteArray) (xs : List β) :
    xs.foldl (fun acc x => acc ++ f x) base =
      base ++ xs.foldl (fun acc x => acc ++ f x) ByteArray.empty := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ByteArray.empty_append]
      rw [ih (base ++ f x), ih (f x), ByteArray.append_assoc]

theorem foldl_append_base_size_le {β : Type} (f : β → ByteArray) (base : ByteArray) (xs : List β) :
    base.size ≤ (xs.foldl (fun acc x => acc ++ f x) base).size := by
  rw [foldl_append_shift]; simp

theorem foldl_append_mem_size_le {β : Type} (f : β → ByteArray) (base : ByteArray) (xs : List β)
    {x : β} (hx : x ∈ xs) :
    (f x).size ≤ (xs.foldl (fun acc y => acc ++ f y) base).size := by
  induction xs generalizing base with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hle := foldl_append_base_size_le f (base ++ f x) ys
        simp only [ByteArray.size_append] at hle; omega
      · exact ih (base ++ f y) hmem

theorem foldl_push_toArray {β : Type} (acc : Array β) (xs : List β) :
    xs.foldl Array.push acc = acc ++ xs.toArray := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ih]
      exact Array.ext' (by simp)

/-- Composable predicate expressing that `decodeFields` advances across `seg` from state `st₁` to `st₂`. -/
abbrev Advances {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (seg : ByteArray) (st₁ st₂ : α) : Prop :=
  ∀ (pre post : ByteArray) (endPos : Nat),
    pre.size + seg.size ≤ endPos →
    endPos ≤ (pre ++ seg ++ post).size →
    decodeFields (pre ++ seg ++ post) pre.size endPos st₁ (step (pre ++ seg ++ post) endPos) =
      decodeFields (pre ++ seg ++ post) (pre.size + seg.size) endPos st₂ (step (pre ++ seg ++ post) endPos)

theorem Advances.refl {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (st : α) : Advances step ByteArray.empty st st := by
  intro pre post endPos _ _; simp

theorem Advances.trans {α : Type}
    {step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat)}
    {s₁ s₂ : ByteArray} {st₁ st₂ st₃ : α}
    (h₁ : Advances step s₁ st₁ st₂) (h₂ : Advances step s₂ st₂ st₃) :
    Advances step (s₁ ++ s₂) st₁ st₃ := by
  intro pre post endPos hend hebuf
  have ha1 : pre ++ (s₁ ++ s₂) ++ post = pre ++ s₁ ++ (s₂ ++ post) := by simp [ByteArray.append_assoc]
  have ha2 : pre ++ s₁ ++ (s₂ ++ post) = (pre ++ s₁) ++ s₂ ++ post := by simp [ByteArray.append_assoc]
  have hsz : (s₁ ++ s₂).size = s₁.size + s₂.size := ByteArray.size_append
  rw [ha1, h₁ pre (s₂ ++ post) endPos (by omega) (by rw [← ha1]; exact hebuf)]
  rw [ha2, show pre.size + s₁.size = (pre ++ s₁).size by simp]
  rw [h₂ (pre ++ s₁) post endPos (by simp; omega) (by rw [← ha2, ← ha1]; exact hebuf)]
  rw [← ha2, ← ha1]; simp [hsz, Nat.add_assoc]

theorem Advances.run {α : Type}
    {step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat)}
    {seg : ByteArray} {st₁ st₂ : α}
    (h : Advances step seg st₁ st₂) (pre post : ByteArray) :
    decodeFields (pre ++ seg ++ post) pre.size (pre.size + seg.size) st₁
      (step (pre ++ seg ++ post) (pre.size + seg.size)) = .ok st₂ := by
  rw [h pre post (pre.size + seg.size) (Nat.le_refl _) (by simp), decodeFields_empty]

theorem Advances.fieldVarint {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (v : UInt64) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (st st' : α) (upd : α → UInt64 → α) (hup : upd st v = st')
    (hmatch : ∀ buf endPos a cur,
      step buf endPos a fn .varint cur = do
        let (x, next) ← decodeVarintField buf fn .varint cur endPos
        pure (upd a x, next)) :
    Advances step (fieldVarint fn v) st st' := by
  intro pre post endPos hend _
  exact step_fieldVarint pre post endPos fn v h1 h2 hend st st' _ (by
    rw [hmatch]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [decodeVarintField_at pre post endPos fn v hend]; dsimp only; rw [hup])

theorem Advances.fieldUInt32 {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (v : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (st st' : α) (upd : α → UInt32 → α) (hup : upd st v = st')
    (hmatch : ∀ buf endPos a cur,
      step buf endPos a fn .varint cur = do
        let (x, next) ← decodeUInt32Field buf fn .varint cur endPos
        pure (upd a x, next)) :
    Advances step (fieldUInt32 fn v) st st' := by
  intro pre post endPos hend _
  exact step_fieldUInt32 pre post endPos fn v h1 h2 hend st st' _ (by
    rw [hmatch]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [decodeUInt32Field_at pre post endPos fn v hend]; dsimp only; rw [hup])

theorem Advances.fieldInt64 {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (v : Int64) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (st st' : α) (upd : α → Int64 → α) (hup : upd st v = st')
    (hmatch : ∀ buf endPos a cur,
      step buf endPos a fn .varint cur = do
        let (x, next) ← decodeInt64Field buf fn .varint cur endPos
        pure (upd a x, next)) :
    Advances step (fieldInt64 fn v) st st' := by
  intro pre post endPos hend _
  exact step_fieldInt64 pre post endPos fn v h1 h2 hend st st' _ (by
    rw [hmatch]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [decodeInt64Field_at pre post endPos fn v hend]; dsimp only; rw [hup])

theorem Advances.fieldBool {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (b : Bool) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (st st' : α) (upd : α → Bool → α) (hup : upd st b = st')
    (hmatch : ∀ buf endPos a cur,
      step buf endPos a fn .varint cur = do
        let (x, next) ← decodeBoolField buf fn .varint cur endPos
        pure (upd a x, next)) :
    Advances step (fieldBool fn b) st st' := by
  intro pre post endPos hend _
  exact step_fieldBool pre post endPos fn b h1 h2 hend st st' _ (by
    rw [hmatch]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [decodeBoolField_at pre post endPos fn b hend]; dsimp only; rw [hup])

theorem Advances.fieldBytes {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (data : ByteArray) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hsz : data.size < UInt64.size)
    (st st' : α) (upd : α → ByteArray → α) (hup : upd st data = st')
    (hmatch : ∀ buf endPos a cur,
      step buf endPos a fn .lengthDelimited cur = do
        let (x, next) ← decodeBytesField buf fn .lengthDelimited cur endPos
        pure (upd a x, next)) :
    Advances step (fieldBytes fn data) st st' := by
  intro pre post endPos hend hebuf
  exact step_fieldBytes pre data post endPos fn h1 h2 hend st st' _ (by
    rw [hmatch]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [decodeBytesField_at pre data post endPos fn hsz hend hebuf]; dsimp only; rw [hup])

theorem Advances.fieldString {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (s : String) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (hsz : s.toUTF8.size < UInt64.size)
    (st st' : α) (upd : α → String → α) (hup : upd st s = st')
    (hmatch : ∀ buf endPos a cur,
      step buf endPos a fn .lengthDelimited cur = do
        let (x, next) ← decodeStringField buf fn .lengthDelimited cur endPos
        pure (upd a x, next)) :
    Advances step (fieldString fn s) st st' := by
  intro pre post endPos hend hebuf
  exact step_fieldString pre post endPos fn s h1 h2 hend st st' _ (by
    rw [hmatch]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [decodeStringField_at pre post endPos fn s hsz hend hebuf]; dsimp only; rw [hup])

theorem Advances.fieldMessage {α β : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (body : ByteArray) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (dec : ByteArray → Nat → Nat → Except DecodeError β) (val : β)
    (hsz : body.size < UInt64.size)
    (hdec : ∀ pre' post', dec (pre' ++ body ++ post') pre'.size (pre'.size + body.size) = .ok val)
    (st st' : α) (upd : α → β → α) (hup : upd st val = st')
    (hmatch : ∀ buf endPos a cur,
      step buf endPos a fn .lengthDelimited cur = do
        let (x, next) ← decodeSubmessage buf fn .lengthDelimited cur endPos dec
        pure (upd a x, next)) :
    Advances step (fieldMessage fn body) st st' := by
  intro pre post endPos hend hebuf
  exact step_fieldMessage pre body post endPos fn h1 h2 hend st st' _ (by
    rw [hmatch]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [decodeSubmessage_at pre body post endPos fn dec val hsz hend hebuf (hdec _ post)]; dsimp only; rw [hup])

/-- Generic `decodeFields` combinator for optional fields appended to `base`. -/
theorem decodeFields_opt {α β : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (base : ByteArray) (encField : β → ByteArray) (opt : Option β)
    (st₀ st₁ : α) (upd : α → Option β → α)
    (hbase : Advances step base st₀ st₁)
    (hnone : upd st₁ none = st₁)
    (hsome : ∀ x, opt = some x → Advances step (encField x) st₁ (upd st₁ (some x))) :
    Advances step (Option.casesOn (motive := fun _ => ByteArray) opt base (fun x => base ++ encField x))
      st₀ (upd st₁ opt) := by
  cases opt with
  | none => simpa [hnone] using hbase
  | some x => exact hbase.trans (hsome x rfl)

/-- Generic `decodeFields` combinator for repeated submessage fields (`xs.foldl ... base`). -/
theorem decodeFields_repeatedSubmessage {α β : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (enc : β → ByteArray) (dec : ByteArray → Nat → Nat → Except DecodeError β)
    (push : α → β → α)
    (hmatch : ∀ buf endPos st cur,
      step buf endPos st fn .lengthDelimited cur = do
        let (x, next) ← decodeSubmessage buf fn .lengthDelimited cur endPos dec
        pure (push st x, next))
    (P : β → Prop)
    (hdec : ∀ x pre' post', P x →
      (enc x).size < UInt64.size ∧
      dec (pre' ++ enc x ++ post') pre'.size (pre'.size + (enc x).size) = .ok x)
    (xs : List β) (hxs : ∀ x ∈ xs, P x)
    (base : ByteArray) (st₀ st₁ : α) (hbase : Advances step base st₀ st₁) :
    Advances step (xs.foldl (fun acc x => acc ++ fieldMessage fn (enc x)) base) st₀ (xs.foldl push st₁) := by
  induction xs generalizing base st₁ hbase with
  | nil => simpa using hbase
  | cons x xs ih =>
      have hx := hxs x List.mem_cons_self
      have hstep : Advances step (fieldMessage fn (enc x)) st₁ (push st₁ x) :=
        Advances.fieldMessage step fn (enc x) h1 h2 dec x
          (hdec x ByteArray.empty ByteArray.empty hx).1
          (fun pre' post' => (hdec x pre' post' hx).2)
          st₁ (push st₁ x) push rfl hmatch
      exact ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) (base ++ fieldMessage fn (enc x)) (push st₁ x)
        (hbase.trans hstep)

/-- Generic `decodeFields` combinator for repeated string fields (`xs.foldl ... base`). -/
theorem decodeFields_repeatedString {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (push : α → String → α)
    (hmatch : ∀ buf endPos st cur,
      step buf endPos st fn .lengthDelimited cur = do
        let (s, next) ← decodeStringField buf fn .lengthDelimited cur endPos
        pure (push st s, next))
    (xs : List String) (hxs : ∀ s ∈ xs, s.toUTF8.size < UInt64.size)
    (base : ByteArray) (st₀ st₁ : α) (hbase : Advances step base st₀ st₁) :
    Advances step (xs.foldl (fun acc s => acc ++ fieldString fn s) base) st₀ (xs.foldl push st₁) := by
  induction xs generalizing base st₁ hbase with
  | nil => simpa using hbase
  | cons s xs ih =>
      have hs := hxs s List.mem_cons_self
      have hstep : Advances step (fieldString fn s) st₁ (push st₁ s) :=
        Advances.fieldString step fn s h1 h2 hs st₁ (push st₁ s) push rfl hmatch
      exact ih (fun y hy => hxs y (List.mem_cons_of_mem s hy)) (base ++ fieldString fn s) (push st₁ s)
        (hbase.trans hstep)

/-- Generic `decodeFields` combinator for repeated unpacked `UInt32` varint fields (`Op.closure` `params`). -/
theorem decodeFields_repeatedUInt32 {α : Type}
    (step : ByteArray → Nat → α → UInt32 → WireType → Nat → Except DecodeError (α × Nat))
    (fn : UInt32) (h1 : 0 < fn) (h2 : fn ≤ 0x1FFFFFFF)
    (push : α → UInt32 → α)
    (hmatch : ∀ buf endPos st cur (p : UInt32),
      decodeUInt32 buf cur = .ok (p, cur + (encodeUInt32 p).size) →
      cur + (encodeUInt32 p).size ≤ endPos →
      step buf endPos st fn .varint cur = .ok (push st p, cur + (encodeUInt32 p).size))
    (xs : List UInt32)
    (base : ByteArray) (st₀ st₁ : α) (hbase : Advances step base st₀ st₁) :
    Advances step (xs.foldl (fun acc p => acc ++ fieldUInt32 fn p) base) st₀ (xs.foldl push st₁) := by
  induction xs generalizing base st₁ hbase with
  | nil => simpa using hbase
  | cons p xs ih =>
      have hstep : Advances step (fieldUInt32 fn p) st₁ (push st₁ p) := by
        intro pre post endPos hend _
        exact step_fieldUInt32 pre post endPos fn p h1 h2 hend st₁ (push st₁ p) _ (by
          have hsz : (fieldUInt32 fn p).size = (encodeTag fn .varint).size + (encodeUInt32 p).size :=
            ByteArray.size_append
          have heq : pre ++ fieldUInt32 fn p ++ post =
              (pre ++ encodeTag fn .varint) ++ encodeUInt32 p ++ post := by
            simp [fieldUInt32, fieldVarint, encodeUInt32, ByteArray.append_assoc]
          have hpre : (pre ++ encodeTag fn .varint).size = pre.size + (encodeTag fn .varint).size :=
            ByteArray.size_append
          have hdec : decodeUInt32 (pre ++ fieldUInt32 fn p ++ post)
              (pre.size + (encodeTag fn .varint).size) =
              .ok (p, pre.size + (encodeTag fn .varint).size + (encodeUInt32 p).size) := by
            rw [heq, ← hpre, decodeUInt32_at, hpre]
          rw [show pre.size + (fieldUInt32 fn p).size =
              pre.size + (encodeTag fn .varint).size + (encodeUInt32 p).size by omega]
          exact hmatch _ endPos st₁ _ p hdec (by omega))
      exact ih (base ++ fieldUInt32 fn p) (push st₁ p) (hbase.trans hstep)

/-- Top-level `decodeTopLevel` round-trip reduction from a slice-level round-trip theorem. -/
theorem decodeTopLevel_of_slice {α : Type} (limits : DecodeLimits) (buf : ByteArray)
    (decSlice : Nat → ByteArray → Nat → Nat → Except DecodeError α) (val : α)
    (hlim : buf.size ≤ limits.maxMessageSize)
    (hslice : decSlice limits.maxDepth (ByteArray.empty ++ buf ++ ByteArray.empty)
      ByteArray.empty.size (ByteArray.empty.size + buf.size) = .ok val) :
    decodeTopLevel limits buf decSlice = .ok val := by
  unfold decodeTopLevel
  simp only [show ¬(buf.size > limits.maxMessageSize) by omega, ↓reduceIte]
  simpa using hslice

/-- Injectivity of any encoder that admits a left-inverse slice decoder. -/
theorem injective_of_slice_roundtrip {α : Type} {enc : α → ByteArray}
    {decSlice : Nat → ByteArray → Nat → Nat → Except DecodeError α}
    {d : Nat} {a b : α}
    (h1 : decSlice d (ByteArray.empty ++ enc a ++ ByteArray.empty)
      ByteArray.empty.size (ByteArray.empty.size + (enc a).size) = .ok a)
    (h2 : decSlice d (ByteArray.empty ++ enc b ++ ByteArray.empty)
      ByteArray.empty.size (ByteArray.empty.size + (enc b).size) = .ok b)
    (heq : enc a = enc b) : a = b := by
  rw [heq] at h1
  exact Except.ok.inj (h1.symm.trans h2)

end BiscuitProofs.Format
