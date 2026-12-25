import Biscuit.Crypto.Payload

/-! Domain-separation and injectivity theorems for Eclipse Biscuit v1 signed payloads
and sealing payloads. -/

namespace BiscuitProofs.Crypto

open Biscuit.Crypto Biscuit.Crypto.Payload

/-- `needle` does not occur as a contiguous sublist of `haystack`. -/
def NoSublist {α : Type} (needle haystack : List α) : Prop :=
  ∀ p s, p ++ needle ++ s ≠ haystack

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b :=
  ByteArray.ext (Array.ext' h)

private theorem tagBlock_toList :
    tagBlock.data.toList = [0, 0x42, 0x4C, 0x4F, 0x43, 0x4B, 0] := by decide

private theorem tagExternal_toList :
    tagExternal.data.toList = [0, 0x45, 0x58, 0x54, 0x45, 0x52, 0x4E, 0x41, 0x4C, 0] := by decide

private theorem unique_zero_delim_split_le {mid x₁ y₁ x₂ y₂ : List UInt8}
    (hmid : ∀ c ∈ mid, c ≠ 0)
    (hx₂ : NoSublist (0 :: mid) x₂)
    (h : x₁ ++ (0 :: mid ++ [0]) ++ y₁ = x₂ ++ (0 :: mid ++ [0]) ++ y₂)
    (hlen : x₁.length ≤ x₂.length) :
    x₁ = x₂ := by
  by_cases heq_x : x₁ = x₂
  · exact heq_x
  · exfalso
    have htake := congrArg (List.take x₁.length) (by simpa [List.append_assoc] using h)
    rw [List.take_left, List.take_append_of_le_length hlen] at htake
    have hr : x₁ ++ x₂.drop x₁.length = x₂ := by
      calc x₁ ++ x₂.drop x₁.length
        _ = x₂.take x₁.length ++ x₂.drop x₁.length := congrArg (· ++ _) htake
        _ = x₂ := List.take_append_drop _ _
    let r := x₂.drop x₁.length
    have hrem : (0 :: mid ++ [0]) ++ y₁ = r ++ (0 :: mid ++ [0]) ++ y₂ := by
      rw [← hr] at h
      simpa [r, List.append_assoc] using h
    by_cases hrcmp : (0 :: mid).length ≤ r.length
    · have htake' := congrArg (List.take (0 :: mid).length) hrem
      have hl : ((0 :: mid ++ [0]) ++ y₁).take (0 :: mid).length = 0 :: mid := by
        have : (0 :: mid ++ [0]) ++ y₁ = (0 :: mid) ++ ([0] ++ y₁) := by simp [List.append_assoc]
        rw [this, List.take_left]
      rw [hl, List.append_assoc, List.take_append_of_le_length hrcmp] at htake'
      exact hx₂ x₁ (r.drop (0 :: mid).length) (by
        calc x₁ ++ (0 :: mid) ++ r.drop (0 :: mid).length
          _ = x₁ ++ ((0 :: mid) ++ r.drop (0 :: mid).length) := List.append_assoc _ _ _
          _ = x₁ ++ (r.take (0 :: mid).length ++ r.drop (0 :: mid).length) :=
                congrArg (fun l => x₁ ++ (l ++ r.drop (0 :: mid).length)) htake'
          _ = x₁ ++ r := by rw [List.take_append_drop]
          _ = x₂ := hr)
    · cases hr_eq : r with
      | nil =>
          have hr' : x₁ ++ r = x₂ := hr
          exact heq_x (by simpa [hr_eq] using hr')
      | cons r₀ rs =>
        have hidx : rs.length < mid.length := by simp [hr_eq] at hrcmp; omega
        have hget := congrArg (·[(r₀ :: rs).length]?) (hr_eq ▸ hrem)
        have hget_r : ((r₀ :: rs) ++ (0 :: mid ++ [0]) ++ y₂)[(r₀ :: rs).length]? = some 0 := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        have hget_l : ((0 :: mid ++ [0]) ++ y₁)[(r₀ :: rs).length]? = some mid[rs.length] := by
          rw [show (0 :: mid ++ [0]) ++ y₁ = (0 :: mid) ++ ([0] ++ y₁) by simp [List.append_assoc],
            List.getElem?_append_left (by simp; omega)]
          simp [List.getElem?_eq_getElem hidx]
        rw [hget_l, hget_r] at hget
        exact hmid _ (List.getElem_mem hidx) (Option.some.inj hget)

private theorem unique_zero_delim_split {mid a₁ b₁ a₂ b₂ : List UInt8}
    (hmid : ∀ c ∈ mid, c ≠ 0)
    (h₁ : NoSublist (0 :: mid) a₁) (h₂ : NoSublist (0 :: mid) a₂)
    (heq : a₁ ++ (0 :: mid ++ [0]) ++ b₁ = a₂ ++ (0 :: mid ++ [0]) ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_cases hlen : a₁.length ≤ a₂.length
    · exact unique_zero_delim_split_le hmid h₂ heq hlen
    · exact (unique_zero_delim_split_le hmid h₁ heq.symm (Nat.le_of_not_ge hlen)).symm
  subst ha
  exact ⟨rfl, List.append_cancel_left heq⟩

/-- `Algorithm.toLeBytes` is injective. -/
theorem algorithm_toLeBytes_injective {a b : Algorithm}
    (h : a.toLeBytes = b.toLeBytes) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

/-- `Algorithm.toLeBytes` always has length 4. -/
theorem algorithm_toLeBytes_size (a : Algorithm) : a.toLeBytes.size = 4 := by
  cases a <;> rfl

/-- Unconditional domain separation: no v1 block payload can ever equal a v1 external payload. -/
theorem blockPayloadV1_ne_externalPayloadV1 (d₁ d₂ : ByteArray) (pk : PublicKey)
    (ps₁ es : Option Signature) (ps₂ : Signature) :
    blockPayloadV1 d₁ pk ps₁ es ≠ externalPayloadV1 d₂ ps₂ := by
  intro h
  have h1 := congrArg (fun b => b.data.toList[1]?) h
  have hb : (blockPayloadV1 d₁ pk ps₁ es).data.toList[1]? = some 0x42 := by
    unfold blockPayloadV1; cases ps₁ <;> cases es <;> simp [tagBlock_toList]
  have he : (externalPayloadV1 d₂ ps₂).data.toList[1]? = some 0x45 := by
    unfold externalPayloadV1; simp [tagExternal_toList]
  rw [hb, he] at h1
  contradiction

private theorem data_alg_tail_ne_zero_tag {d : ByteArray} {pk : PublicKey} {tail target : ByteArray}
    {b1 : UInt8} (hb1 : b1 ≠ 0)
    (ht0 : target.data.toList[0]? = some 0) (ht1 : target.data.toList[1]? = some b1)
    (hproto : d.size = 0 ∨ d.get! 0 ≠ 0) :
    d ++ pk.algorithm.toLeBytes ++ tail ≠ target := by
  intro h
  cases hproto with
  | inl hempty =>
      have hd : d.data.toList = [] := List.eq_nil_of_length_eq_zero hempty
      have hs1 : (d ++ pk.algorithm.toLeBytes ++ tail).data.toList[1]? = some 0 := by
        cases pk.algorithm <;> simp [Algorithm.toLeBytes, Algorithm.toUInt32, hd]
      have h1 := congrArg (fun b => b.data.toList[1]?) h
      rw [hs1, ht1] at h1
      exact hb1 (Option.some.inj h1).symm
  | inr hnz =>
      have hpos : 0 < d.data.toList.length := by
        by_cases h0 : d.data.toList.length = 0
        · have : d.size = 0 := h0
          simp [ByteArray.get!, this] at hnz
          exact absurd rfl hnz
        · omega
      have hget0 : d.data.toList[0]'hpos = d.get! 0 :=
        (getElem!_pos d.data 0 hpos).symm
      have hs0 : (d ++ pk.algorithm.toLeBytes ++ tail).data.toList[0]? = some (d.get! 0) := by
        simp [List.getElem?_append_left hpos, List.getElem?_eq_getElem hpos, hget0]
      have h0 := congrArg (fun b => b.data.toList[0]?) h
      rw [hs0, ht0] at h0
      exact hnz (Option.some.inj h0)

/-- Any valid Protobuf block (empty or with non-zero first wire tag byte) produces a
    sealing payload disjoint from all v1 block payloads. -/
theorem sealPayload_ne_blockPayloadV1 (d₁ d₂ : ByteArray) (pk₁ pk₂ : PublicKey)
    (sig : Signature) (ps es : Option Signature)
    (hproto : d₁.size = 0 ∨ d₁.get! 0 ≠ 0) :
    sealPayload d₁ pk₁ sig ≠ blockPayloadV1 d₂ pk₂ ps es := by
  have heq : sealPayload d₁ pk₁ sig = d₁ ++ pk₁.algorithm.toLeBytes ++ (pk₁.bytes ++ sig) := by
    unfold sealPayload; exact byteArray_ext_toList (by simp)
  rw [heq]
  refine data_alg_tail_ne_zero_tag (b1 := 0x42) (by decide) ?_ ?_ hproto
  · unfold blockPayloadV1; cases ps <;> cases es <;> simp [tagBlock_toList]
  · unfold blockPayloadV1; cases ps <;> cases es <;> simp [tagBlock_toList]

/-- Any valid Protobuf block produces a sealing payload disjoint from all v1 external payloads. -/
theorem sealPayload_ne_externalPayloadV1 (d₁ d₂ : ByteArray) (pk₁ : PublicKey)
    (sig ps : Signature) (hproto : d₁.size = 0 ∨ d₁.get! 0 ≠ 0) :
    sealPayload d₁ pk₁ sig ≠ externalPayloadV1 d₂ ps := by
  have heq : sealPayload d₁ pk₁ sig = d₁ ++ pk₁.algorithm.toLeBytes ++ (pk₁.bytes ++ sig) := by
    unfold sealPayload; exact byteArray_ext_toList (by simp)
  rw [heq]
  refine data_alg_tail_ne_zero_tag (b1 := 0x45) (by decide) ?_ ?_ hproto
  · unfold externalPayloadV1; simp [tagExternal_toList]
  · unfold externalPayloadV1; simp [tagExternal_toList]

/-- Any valid Protobuf block produces a v0 block payload (without external signature) disjoint
    from all v1 block payloads. -/
theorem blockPayloadV0_ne_blockPayloadV1 (d₁ d₂ : ByteArray) (pk₁ pk₂ : PublicKey)
    (ps es : Option Signature)
    (hproto : d₁.size = 0 ∨ d₁.get! 0 ≠ 0) :
    blockPayloadV0 d₁ pk₁ none ≠ blockPayloadV1 d₂ pk₂ ps es := by
  unfold blockPayloadV0
  refine data_alg_tail_ne_zero_tag (b1 := 0x42) (by decide) ?_ ?_ hproto
  · unfold blockPayloadV1; cases ps <;> cases es <;> simp [tagBlock_toList]
  · unfold blockPayloadV1; cases ps <;> cases es <;> simp [tagBlock_toList]

/-- ASCII tag prefix `\0NAME` (used for boundary-safe delimiter-freeness). -/
def tagPrefixList (name : String) : List UInt8 :=
  0 :: name.toUTF8.data.toList

/-- Unconditional injectivity of `externalPayloadV1` in `prevSig` for fixed `blockData`. -/
theorem externalPayloadV1_injective_prevSig {d : ByteArray} {ps₁ ps₂ : Signature}
    (h : externalPayloadV1 d ps₁ = externalPayloadV1 d ps₂) : ps₁ = ps₂ := by
  have hl := congrArg (fun b => b.data.toList) h
  unfold externalPayloadV1 at hl
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc,
    List.append_cancel_left_eq] at hl
  exact byteArray_ext_toList hl

/-- Full injectivity of `externalPayloadV1` on `(blockData, prevSig)` when `blockData` does not
    contain the `\0PREVSIG` prefix. -/
theorem externalPayloadV1_injective {d₁ d₂ : ByteArray} {ps₁ ps₂ : Signature}
    (hd₁ : NoSublist (tagPrefixList "PREVSIG") d₁.data.toList)
    (hd₂ : NoSublist (tagPrefixList "PREVSIG") d₂.data.toList)
    (h : externalPayloadV1 d₁ ps₁ = externalPayloadV1 d₂ ps₂) :
    d₁ = d₂ ∧ ps₁ = ps₂ := by
  have hl := congrArg (fun b => b.data.toList) h
  unfold externalPayloadV1 at hl
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc,
    List.append_cancel_left_eq] at hl
  have htag : tagPrevSig.data.toList = 0 :: "PREVSIG".toUTF8.data.toList ++ [0] := by decide
  have hmid : ∀ c ∈ "PREVSIG".toUTF8.data.toList, c ≠ 0 := by decide
  have hsplit : d₁.data.toList ++ (0 :: "PREVSIG".toUTF8.data.toList ++ [0]) ++ ps₁.data.toList =
      d₂.data.toList ++ (0 :: "PREVSIG".toUTF8.data.toList ++ [0]) ++ ps₂.data.toList := by
    simpa [List.append_assoc, htag] using hl
  obtain ⟨hd, hps⟩ := unique_zero_delim_split hmid hd₁ hd₂ hsplit
  exact ⟨byteArray_ext_toList hd, byteArray_ext_toList hps⟩

private def optTag (tag : ByteArray) : Option Signature → List UInt8
  | none   => []
  | some s => tag.data.toList ++ s.data.toList

private def tailOf (ps es : Option Signature) : List UInt8 :=
  optTag tagPrevSig ps ++ optTag tagExternalSig es

private theorem tailOf_none_ne_some {es₁ es₂ : Option Signature} {s₂ : Signature} :
    tailOf none es₁ ≠ tailOf (some s₂) es₂ := by
  intro h
  have hprev_ne : tagPrevSig.data ≠ #[] := by decide
  cases es₁ with
  | none =>
      simp [tailOf, optTag] at h
      exact hprev_ne h.1
  | some e₁ =>
      have hidx := congrArg (·[1]?) h
      have hext1 : tagExternalSig.data.toList[1]? = some 0x45 := by decide
      have hprev1 : tagPrevSig.data.toList[1]? = some 0x50 := by decide
      have hl : (tailOf none (some e₁))[1]? = some 0x45 := by
        simp only [tailOf, optTag, List.nil_append]
        rw [List.getElem?_append_left (by decide), hext1]
      have hr : (tailOf (some s₂) es₂)[1]? = some 0x50 := by
        simp only [tailOf, optTag, List.append_assoc]
        rw [List.getElem?_append_left (by decide), hprev1]
      rw [hl, hr] at hidx
      contradiction

private theorem optExt_not_in_sig {s₁ s₂ e : Signature}
    (hs : NoSublist (tagPrefixList "EXTERNALSIG") s₁.data.toList)
    (heq : s₁.data.toList = s₂.data.toList ++ tagExternalSig.data.toList ++ e.data.toList) : False := by
  have htag : tagExternalSig.data.toList = tagPrefixList "EXTERNALSIG" ++ [0] := by decide
  exact hs s₂.data.toList ([0] ++ e.data.toList) (by rw [heq, htag]; simp [List.append_assoc])

private theorem tailOf_injective {ps₁ ps₂ es₁ es₂ : Option Signature}
    (hps₁ : ∀ s, ps₁ = some s → NoSublist (tagPrefixList "EXTERNALSIG") s.data.toList)
    (hps₂ : ∀ s, ps₂ = some s → NoSublist (tagPrefixList "EXTERNALSIG") s.data.toList)
    (htail : tailOf ps₁ es₁ = tailOf ps₂ es₂) :
    ps₁ = ps₂ ∧ es₁ = es₂ := by
  have hext_ne : tagExternalSig.data ≠ #[] := by decide
  have htagE : tagExternalSig.data.toList = 0 :: "EXTERNALSIG".toUTF8.data.toList ++ [0] := by decide
  have hmidE : ∀ c ∈ "EXTERNALSIG".toUTF8.data.toList, c ≠ 0 := by decide
  cases ps₁ with
  | none =>
    cases ps₂ with
    | some _ => exact absurd htail tailOf_none_ne_some
    | none =>
      cases es₁ <;> cases es₂ <;> simp [tailOf, optTag] at htail
      · exact ⟨rfl, rfl⟩
      · exact absurd htail.1 hext_ne
      · exact absurd htail.1 hext_ne
      · exact ⟨rfl, congrArg some (ByteArray.ext htail)⟩
  | some s₁ =>
    cases ps₂ with
    | none => exact absurd htail.symm tailOf_none_ne_some
    | some s₂ =>
      simp only [tailOf, optTag, List.append_assoc, List.append_cancel_left_eq] at htail
      cases es₁ with
      | none =>
        cases es₂ with
        | none =>
          simp at htail
          exact ⟨congrArg some (ByteArray.ext htail), rfl⟩
        | some e₂ =>
          exact (optExt_not_in_sig (hps₁ s₁ rfl) (by simpa [optTag, List.append_assoc] using htail)).elim
      | some e₁ =>
        cases es₂ with
        | none =>
          exact (optExt_not_in_sig (hps₂ s₂ rfl) (by simpa [optTag, List.append_assoc] using htail.symm)).elim
        | some e₂ =>
          have hsplit : s₁.data.toList ++ (0 :: "EXTERNALSIG".toUTF8.data.toList ++ [0]) ++ e₁.data.toList =
              s₂.data.toList ++ (0 :: "EXTERNALSIG".toUTF8.data.toList ++ [0]) ++ e₂.data.toList := by
            simpa [optTag, List.append_assoc, htagE] using htail
          obtain ⟨hs, he⟩ := unique_zero_delim_split hmidE (hps₁ s₁ rfl) (hps₂ s₂ rfl) hsplit
          exact ⟨congrArg some (byteArray_ext_toList hs), congrArg some (byteArray_ext_toList he)⟩

/-- One-sided block-data injectivity of `blockPayloadV1`: requires delimiter-freeness only on `d₂`
    and that `d₁` does not extend `d₂` by a leading `0` byte (e.g. both are valid Protobuf `Block`s). -/
theorem blockPayloadV1_injective_blockData {d₁ d₂ : ByteArray} {pk₁ pk₂ : PublicKey}
    {ps₁ ps₂ es₁ es₂ : Option Signature}
    (hd₂ : NoSublist (tagPrefixList "ALGORITHM") d₂.data.toList)
    (hnoZeroExt : ∀ rest, d₁.data.toList ≠ d₂.data.toList ++ 0 :: rest)
    (h : blockPayloadV1 d₁ pk₁ ps₁ es₁ = blockPayloadV1 d₂ pk₂ ps₂ es₂) :
    d₁ = d₂ := by
  have hdecomp : ∀ d pk ps es, (blockPayloadV1 d pk ps es).data.toList =
      tagBlock.data.toList ++ tagVersion.data.toList ++ (u32ToLeBytes 1).data.toList ++
      tagPayload.data.toList ++ d.data.toList ++ tagAlgorithm.data.toList ++
      pk.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++
      pk.bytes.data.toList ++ tailOf ps es := by
    intro d pk ps es
    unfold blockPayloadV1
    cases ps <;> cases es <;> simp [tailOf, optTag, List.append_assoc]
  have hl := congrArg (fun b => b.data.toList) h
  rw [hdecomp, hdecomp] at hl
  simp only [List.append_assoc, List.append_cancel_left_eq] at hl
  have htagA : tagAlgorithm.data.toList = 0 :: "ALGORITHM".toUTF8.data.toList ++ [0] := by decide
  have hmidA : ∀ c ∈ "ALGORITHM".toUTF8.data.toList, c ≠ 0 := by decide
  have hsplit :
      d₁.data.toList ++ (0 :: "ALGORITHM".toUTF8.data.toList ++ [0]) ++
        (pk₁.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++ pk₁.bytes.data.toList ++ tailOf ps₁ es₁) =
      d₂.data.toList ++ (0 :: "ALGORITHM".toUTF8.data.toList ++ [0]) ++
        (pk₂.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++ pk₂.bytes.data.toList ++ tailOf ps₂ es₂) := by
    simpa [List.append_assoc, htagA] using hl
  by_cases hlen : d₁.data.toList.length ≤ d₂.data.toList.length
  · exact byteArray_ext_toList (unique_zero_delim_split_le hmidA hd₂ hsplit hlen)
  · exfalso
    have hgt : d₂.data.toList.length + 1 ≤ d₁.data.toList.length := by omega
    have htake := congrArg (List.take (d₂.data.toList.length + 1))
      (by simpa [List.append_assoc] using hsplit)
    rw [List.take_append_of_le_length hgt, List.take_append] at htake
    simp only [List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left,
      List.take_succ_cons, List.take_zero] at htake
    exact hnoZeroExt (d₁.data.toList.drop (d₂.data.toList.length + 1)) (by
      calc d₁.data.toList
        _ = d₁.data.toList.take (d₂.data.toList.length + 1) ++
              d₁.data.toList.drop (d₂.data.toList.length + 1) := (List.take_append_drop _ _).symm
        _ = (d₂.data.toList ++ [0]) ++ d₁.data.toList.drop (d₂.data.toList.length + 1) := by
              rw [htake]
        _ = d₂.data.toList ++ 0 :: d₁.data.toList.drop (d₂.data.toList.length + 1) := by
              simp [List.append_assoc])

private theorem authSuf_reverse_getElem? (pk : PublicKey) {k : Nat}
    (hpk : pk.bytes.size = pk.algorithm.publicKeySize)
    (hge : pk.algorithm.publicKeySize ≤ k) :
    (tagAlgorithm.data.toList ++ pk.algorithm.toLeBytes.data.toList ++
      tagNextKey.data.toList ++ pk.bytes.data.toList).reverse[k]? =
    (tagAlgorithm.data.toList ++ pk.algorithm.toLeBytes.data.toList ++
      tagNextKey.data.toList).reverse[k - pk.algorithm.publicKeySize]? := by
  rw [List.reverse_append]
  have hlen : pk.bytes.data.toList.reverse.length = pk.algorithm.publicKeySize := by
    rw [List.length_reverse]; exact hpk
  rw [List.getElem?_append_right (by omega), hlen]

/-- Unconditional injectivity of block-0 (authority) v1 payloads for valid-length public keys,
    requiring no delimiter-freeness hypothesis on `blockData`. -/
theorem blockPayloadV1_auth_injective {d₁ d₂ : ByteArray} {pk₁ pk₂ : PublicKey}
    (hpk₁ : pk₁.bytes.size = pk₁.algorithm.publicKeySize)
    (hpk₂ : pk₂.bytes.size = pk₂.algorithm.publicKeySize)
    (h : blockPayloadV1 d₁ pk₁ none none = blockPayloadV1 d₂ pk₂ none none) :
    d₁ = d₂ ∧ pk₁ = pk₂ := by
  let pfx : Algorithm → List UInt8 := fun a =>
    tagAlgorithm.data.toList ++ a.toLeBytes.data.toList ++ tagNextKey.data.toList
  let suf : PublicKey → List UInt8 := fun pk => pfx pk.algorithm ++ pk.bytes.data.toList
  have hpfx_len : ∀ a : Algorithm, (pfx a).length = 24 := by
    intro a; cases a <;> decide
  have hsuf_len : ∀ pk : PublicKey, pk.bytes.size = pk.algorithm.publicKeySize →
      (suf pk).length = 24 + pk.algorithm.publicKeySize := by
    intro pk hp
    show (pfx pk.algorithm ++ pk.bytes.data.toList).length = _
    rw [List.length_append, hpfx_len]
    exact congrArg (24 + ·) hp
  have hdecomp : ∀ d pk, (blockPayloadV1 d pk none none).data.toList =
      tagBlock.data.toList ++ tagVersion.data.toList ++ (u32ToLeBytes 1).data.toList ++
      tagPayload.data.toList ++ (d.data.toList ++ suf pk) := by
    intro d pk; unfold blockPayloadV1; simp [suf, pfx, List.append_assoc]
  have hl := congrArg (fun b => b.data.toList) h
  rw [hdecomp, hdecomp] at hl
  simp only [List.append_assoc, List.append_cancel_left_eq] at hl
  have hrev : (suf pk₁).reverse ++ d₁.data.toList.reverse =
      (suf pk₂).reverse ++ d₂.data.toList.reverse := by
    simpa only [List.reverse_append] using congrArg List.reverse
      (by simpa [List.append_assoc] using hl : d₁.data.toList ++ suf pk₁ = d₂.data.toList ++ suf pk₂)
  have hidx : ∀ k, pk₁.algorithm.publicKeySize ≤ k → k < 24 + pk₁.algorithm.publicKeySize →
      pk₂.algorithm.publicKeySize ≤ k → k < 24 + pk₂.algorithm.publicKeySize →
      (pfx pk₁.algorithm).reverse[k - pk₁.algorithm.publicKeySize]? =
      (pfx pk₂.algorithm).reverse[k - pk₂.algorithm.publicKeySize]? := by
    intro k hge₁ hlt₁ hge₂ hlt₂
    have hk := congrArg (·[k]?) hrev
    have h1 := List.getElem?_append_left (l₁ := (suf pk₁).reverse) (l₂ := d₁.data.toList.reverse)
      (by rw [List.length_reverse, hsuf_len pk₁ hpk₁]; exact hlt₁)
    have h2 := List.getElem?_append_left (l₁ := (suf pk₂).reverse) (l₂ := d₂.data.toList.reverse)
      (by rw [List.length_reverse, hsuf_len pk₂ hpk₂]; exact hlt₂)
    rw [h1, h2] at hk
    dsimp only [suf, pfx] at hk ⊢
    rw [authSuf_reverse_getElem? pk₁ hpk₁ hge₁, authSuf_reverse_getElem? pk₂ hpk₂ hge₂] at hk
    exact hk
  have halg : pk₁.algorithm = pk₂.algorithm := by
    cases ha₁ : pk₁.algorithm <;> cases ha₂ : pk₂.algorithm
    · rfl
    · have hm := hidx 40 (by simp [ha₁, Algorithm.publicKeySize]) (by simp [ha₁, Algorithm.publicKeySize])
        (by simp [ha₂, Algorithm.publicKeySize]) (by simp [ha₂, Algorithm.publicKeySize])
      rw [ha₁, ha₂] at hm; exact absurd hm (by decide)
    · have hm := hidx 55 (by simp [ha₁, Algorithm.publicKeySize]) (by simp [ha₁, Algorithm.publicKeySize])
        (by simp [ha₂, Algorithm.publicKeySize]) (by simp [ha₂, Algorithm.publicKeySize])
      rw [ha₁, ha₂] at hm; exact absurd hm (by decide)
    · have hm := hidx 40 (by simp [ha₁, Algorithm.publicKeySize]) (by simp [ha₁, Algorithm.publicKeySize])
        (by simp [ha₂, Algorithm.publicKeySize]) (by simp [ha₂, Algorithm.publicKeySize])
      rw [ha₁, ha₂] at hm; exact absurd hm (by decide)
    · rfl
    · have hm := hidx 56 (by simp [ha₁, Algorithm.publicKeySize]) (by simp [ha₁, Algorithm.publicKeySize])
        (by simp [ha₂, Algorithm.publicKeySize]) (by simp [ha₂, Algorithm.publicKeySize])
      rw [ha₁, ha₂] at hm; exact absurd hm (by decide)
    · have hm := hidx 55 (by simp [ha₁, Algorithm.publicKeySize]) (by simp [ha₁, Algorithm.publicKeySize])
        (by simp [ha₂, Algorithm.publicKeySize]) (by simp [ha₂, Algorithm.publicKeySize])
      rw [ha₁, ha₂] at hm; exact absurd hm (by decide)
    · have hm := hidx 56 (by simp [ha₁, Algorithm.publicKeySize]) (by simp [ha₁, Algorithm.publicKeySize])
        (by simp [ha₂, Algorithm.publicKeySize]) (by simp [ha₂, Algorithm.publicKeySize])
      rw [ha₁, ha₂] at hm; exact absurd hm (by decide)
    · rfl
  have hlenEq : (suf pk₁).reverse.length = (suf pk₂).reverse.length := by
    rw [List.length_reverse, List.length_reverse, hsuf_len pk₁ hpk₁, hsuf_len pk₂ hpk₂, halg]
  obtain ⟨hsufRev, hdRev⟩ := List.append_inj hrev hlenEq
  have hd : d₁.data.toList = d₂.data.toList := by
    simpa only [List.reverse_reverse] using congrArg List.reverse hdRev
  have hsuf : pfx pk₁.algorithm ++ pk₁.bytes.data.toList = pfx pk₂.algorithm ++ pk₂.bytes.data.toList := by
    simpa only [List.reverse_reverse] using congrArg List.reverse hsufRev
  rw [halg] at hsuf
  have hpkBytes : pk₁.bytes.data.toList = pk₂.bytes.data.toList := List.append_cancel_left hsuf
  refine ⟨byteArray_ext_toList hd, ?_⟩
  cases pk₁; cases pk₂; simp only at halg hpkBytes; subst halg
  exact congrArg _ (byteArray_ext_toList hpkBytes)

/-- Full injectivity and 3-way disjointness (authority vs attenuation vs external-sig) of
    `blockPayloadV1` for valid-length public keys and delimiter-free block data / prev-sigs. -/
theorem blockPayloadV1_injective {d₁ d₂ : ByteArray} {pk₁ pk₂ : PublicKey}
    {ps₁ ps₂ es₁ es₂ : Option Signature}
    (hd₁ : NoSublist (tagPrefixList "ALGORITHM") d₁.data.toList)
    (hd₂ : NoSublist (tagPrefixList "ALGORITHM") d₂.data.toList)
    (hpk₁ : pk₁.bytes.size = pk₁.algorithm.publicKeySize)
    (hpk₂ : pk₂.bytes.size = pk₂.algorithm.publicKeySize)
    (hps₁ : ∀ s, ps₁ = some s → NoSublist (tagPrefixList "EXTERNALSIG") s.data.toList)
    (hps₂ : ∀ s, ps₂ = some s → NoSublist (tagPrefixList "EXTERNALSIG") s.data.toList)
    (h : blockPayloadV1 d₁ pk₁ ps₁ es₁ = blockPayloadV1 d₂ pk₂ ps₂ es₂) :
    d₁ = d₂ ∧ pk₁ = pk₂ ∧ ps₁ = ps₂ ∧ es₁ = es₂ := by
  have hdecomp : ∀ d pk ps es, (blockPayloadV1 d pk ps es).data.toList =
      tagBlock.data.toList ++ tagVersion.data.toList ++ (u32ToLeBytes 1).data.toList ++
      tagPayload.data.toList ++ d.data.toList ++ tagAlgorithm.data.toList ++
      pk.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++
      pk.bytes.data.toList ++ tailOf ps es := by
    intro d pk ps es
    unfold blockPayloadV1
    cases ps <;> cases es <;> simp [tailOf, optTag, List.append_assoc]
  have hl := congrArg (fun b => b.data.toList) h
  rw [hdecomp, hdecomp] at hl
  simp only [List.append_assoc, List.append_cancel_left_eq] at hl
  have htagA : tagAlgorithm.data.toList = 0 :: "ALGORITHM".toUTF8.data.toList ++ [0] := by decide
  have hmidA : ∀ c ∈ "ALGORITHM".toUTF8.data.toList, c ≠ 0 := by decide
  have hsplit :
      d₁.data.toList ++ (0 :: "ALGORITHM".toUTF8.data.toList ++ [0]) ++
        (pk₁.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++ pk₁.bytes.data.toList ++ tailOf ps₁ es₁) =
      d₂.data.toList ++ (0 :: "ALGORITHM".toUTF8.data.toList ++ [0]) ++
        (pk₂.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++ pk₂.bytes.data.toList ++ tailOf ps₂ es₂) := by
    simpa [List.append_assoc, htagA] using hl
  obtain ⟨hd, hrest⟩ := unique_zero_delim_split hmidA hd₁ hd₂ hsplit
  have hlenA : pk₁.algorithm.toLeBytes.data.toList.length = pk₂.algorithm.toLeBytes.data.toList.length := by
    show pk₁.algorithm.toLeBytes.size = pk₂.algorithm.toLeBytes.size
    rw [algorithm_toLeBytes_size, algorithm_toLeBytes_size]
  obtain ⟨halgL, hrest2⟩ := List.append_inj (by simpa [List.append_assoc] using hrest) hlenA
  have halg : pk₁.algorithm = pk₂.algorithm := algorithm_toLeBytes_injective (byteArray_ext_toList halgL)
  have hrest3 : pk₁.bytes.data.toList ++ tailOf ps₁ es₁ = pk₂.bytes.data.toList ++ tailOf ps₂ es₂ := by
    simpa [List.append_assoc] using hrest2
  have hlenPk : pk₁.bytes.data.toList.length = pk₂.bytes.data.toList.length := by
    show pk₁.bytes.size = pk₂.bytes.size; rw [hpk₁, hpk₂, halg]
  obtain ⟨hpkL, htail⟩ := List.append_inj hrest3 hlenPk
  have hpk : pk₁ = pk₂ := by
    cases pk₁; cases pk₂; simp only at halg hpkL; subst halg
    exact congrArg _ (byteArray_ext_toList hpkL)
  obtain ⟨hps, hes⟩ := tailOf_injective hps₁ hps₂ htail
  exact ⟨byteArray_ext_toList hd, hpk, hps, hes⟩

/-- Authority v1 block payloads and attenuation v1 block payloads are mutually disjoint. -/
theorem blockPayloadV1_auth_ne_att {d₁ d₂ : ByteArray} {pk₁ pk₂ : PublicKey}
    {ps : Signature} {es : Option Signature}
    (hd₁ : NoSublist (tagPrefixList "ALGORITHM") d₁.data.toList)
    (hd₂ : NoSublist (tagPrefixList "ALGORITHM") d₂.data.toList)
    (hpk₁ : pk₁.bytes.size = pk₁.algorithm.publicKeySize)
    (hpk₂ : pk₂.bytes.size = pk₂.algorithm.publicKeySize)
    (hps : NoSublist (tagPrefixList "EXTERNALSIG") ps.data.toList) :
    blockPayloadV1 d₁ pk₁ none none ≠ blockPayloadV1 d₂ pk₂ (some ps) es := by
  intro h
  have hinj := blockPayloadV1_injective hd₁ hd₂ hpk₁ hpk₂
    (fun _ hc => by cases hc) (fun _ hc => by cases hc; exact hps) h
  cases hinj.2.2.1

/-- Attenuation v1 block payloads without vs with an external signature are mutually disjoint. -/
theorem blockPayloadV1_att_ne_ext {d₁ d₂ : ByteArray} {pk₁ pk₂ : PublicKey}
    {ps₁ ps₂ es : Signature}
    (hd₁ : NoSublist (tagPrefixList "ALGORITHM") d₁.data.toList)
    (hd₂ : NoSublist (tagPrefixList "ALGORITHM") d₂.data.toList)
    (hpk₁ : pk₁.bytes.size = pk₁.algorithm.publicKeySize)
    (hpk₂ : pk₂.bytes.size = pk₂.algorithm.publicKeySize)
    (hps₁ : NoSublist (tagPrefixList "EXTERNALSIG") ps₁.data.toList)
    (hps₂ : NoSublist (tagPrefixList "EXTERNALSIG") ps₂.data.toList) :
    blockPayloadV1 d₁ pk₁ (some ps₁) none ≠ blockPayloadV1 d₂ pk₂ (some ps₂) (some es) := by
  intro h
  have hinj := blockPayloadV1_injective hd₁ hd₂ hpk₁ hpk₂
    (fun _ hc => by cases hc; exact hps₁) (fun _ hc => by cases hc; exact hps₂) h
  cases hinj.2.2.2

end BiscuitProofs.Crypto
