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

private def parseDerLengthCopy (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  if pos ≥ bs.size then failure
  let b0 := bs.get! pos
  if b0 < 0x80 then
    return (b0.toNat, pos + 1)
  else
    let numBytes := (b0 &&& 0x7F).toNat
    if numBytes == 0 || numBytes > 4 || pos + 1 + numBytes > bs.size then
      failure
    if bs.get! (pos + 1) == 0 then
      failure
    let len := beBytesToNatRange bs (pos + 1) (pos + 1 + numBytes)
    if len < 0x80 then failure
    return (len, pos + 1 + numBytes)

private theorem byteArray_get!_eq_of_prefix {s₁ s₂ : ByteArray} {rest : List UInt8}
    (hpref : s₁.data.toList ++ rest = s₂.data.toList) {i : Nat} (hi : i < s₁.size) :
    s₁.get! i = s₂.get! i := by
  have hle : s₁.size ≤ s₂.size := by
    have := congrArg List.length hpref
    simp only [List.length_append, Array.length_toList] at this
    change s₁.data.size ≤ s₂.data.size
    omega
  have hi2 : i < s₂.size := Nat.lt_of_lt_of_le hi hle
  have h1 : s₁.get! i = s₁.data.toList[i]'hi := by
    change s₁.data[i]! = _
    rw [getElem!_pos s₁.data i hi]
    rfl
  have h2 : s₂.get! i = s₂.data.toList[i]'hi2 := by
    change s₂.data[i]! = _
    rw [getElem!_pos s₂.data i hi2]
    rfl
  rw [h1, h2]
  have hidx := congrArg (·[i]?) hpref
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] at hidx
  exact Option.some.inj hidx

private theorem beBytesToNatRange_congr {s₁ s₂ : ByteArray} {start stop : Nat}
    (hget : ∀ i, start ≤ i → i < stop → s₁.get! i = s₂.get! i) :
    beBytesToNatRange s₁ start stop = beBytesToNatRange s₂ start stop := by
  unfold beBytesToNatRange
  have hloop : ∀ (l : List Nat) (acc : Nat),
      (∀ i ∈ l, start ≤ i ∧ i < stop) →
      (forIn l acc (fun i r =>
        pure (ForInStep.yield ((r <<< 8) ||| (s₁.get! i).toNat)) : Nat → Nat → Id (ForInStep Nat))) =
      (forIn l acc (fun i r =>
        pure (ForInStep.yield ((r <<< 8) ||| (s₂.get! i).toNat)) : Nat → Nat → Id (ForInStep Nat))) := by
    intro l acc hl
    induction l generalizing acc with
    | nil => rfl
    | cons x xs ih =>
        have ⟨hx1, hx2⟩ := hl x (by simp)
        simp only [List.forIn_cons, pure, bind]
        rw [hget x hx1 hx2]
        exact ih _ (fun i hi => hl i (List.mem_cons_of_mem x hi))
  change Id.run (forIn [start : stop] 0 _) = Id.run (forIn [start : stop] 0 _)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact hloop _ 0 (fun i hi => by
    rw [List.mem_range'] at hi
    rcases hi with ⟨k, hk, rfl⟩
    simp only [Std.Legacy.Range.size] at hk ⊢
    omega)

private theorem parseDerLengthCopy_prefix {s₁ s₂ : ByteArray} {pos len nextPos : Nat}
    {rest : List UInt8} (hpref : s₁.data.toList ++ rest = s₂.data.toList)
    (h : parseDerLengthCopy s₁ pos = some (len, nextPos)) :
    parseDerLengthCopy s₂ pos = some (len, nextPos) := by
  have hle : s₁.size ≤ s₂.size := by
    have := congrArg List.length hpref
    simp only [List.length_append, Array.length_toList] at this
    change s₁.data.size ≤ s₂.data.size
    omega
  unfold parseDerLengthCopy at h ⊢
  simp only [bind, Option.bind, pure, failure, Alternative.failure] at h ⊢
  split at h
  · cases h
  · rename_i hpos
    have hpos1 : pos < s₁.size := by omega
    have hpos2 : ¬ (pos ≥ s₂.size) := by omega
    simp only [hpos2, ↓reduceIte]
    rw [← byteArray_get!_eq_of_prefix hpref hpos1]
    split at h
    · rename_i hb0
      simp only [hb0, ↓reduceIte]
      exact h
    · rename_i hb0
      simp only [hb0, ↓reduceIte]
      split at h
      · cases h
      · rename_i hbounds
        have hb : (s₁.get! pos &&& 0x7F).toNat ≠ 0 ∧
            (s₁.get! pos &&& 0x7F).toNat ≤ 4 ∧
            pos + 1 + (s₁.get! pos &&& 0x7F).toNat ≤ s₁.size := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbounds
          exact ⟨hbounds.1.1, Nat.le_of_not_gt hbounds.1.2, Nat.le_of_not_gt hbounds.2⟩
        have hnumPos : 0 < (s₁.get! pos &&& 0x7F).toNat := Nat.pos_of_ne_zero hb.1
        have hbounds2 : ¬ (((s₁.get! pos &&& 0x7F).toNat == 0 ||
            decide ((s₁.get! pos &&& 0x7F).toNat > 4) ||
            decide (pos + 1 + (s₁.get! pos &&& 0x7F).toNat > s₂.size)) = true) := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
          exact ⟨⟨hb.1, by omega⟩, by omega⟩
        rw [show (if (((s₁.get! pos &&& 0x7F).toNat == 0 ||
            decide ((s₁.get! pos &&& 0x7F).toNat > 4) ||
            decide (pos + 1 + (s₁.get! pos &&& 0x7F).toNat > s₂.size)) = true) then none
            else _) = _ from by split; exact absurd ‹_› hbounds2; rfl]
        have hget1 : s₂.get! (pos + 1) = s₁.get! (pos + 1) :=
          (byteArray_get!_eq_of_prefix hpref (by omega)).symm
        have hrange : beBytesToNatRange s₂ (pos + 1) (pos + 1 + (s₁.get! pos &&& 0x7F).toNat) =
            beBytesToNatRange s₁ (pos + 1) (pos + 1 + (s₁.get! pos &&& 0x7F).toNat) :=
          beBytesToNatRange_congr (fun i _ hi2 => (byteArray_get!_eq_of_prefix hpref (by omega)).symm)
        rw [hget1, hrange]
        exact h

private theorem extract_der_len {alg : Algorithm} {n : Nat} {s : Signature} {rs : Nat × Nat}
    (hn : alg.ecdsaOrder? = some n)
    (h : decodeDerEcdsaSig alg s = .ok rs) :
    s.size ≥ 8 ∧ ∃ seqLen pos1, parseDerLengthCopy s 1 = some (seqLen, pos1) ∧ pos1 + seqLen = s.size := by
  unfold decodeDerEcdsaSig at h
  rw [hn] at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i hsz
    have hs8 : s.size ≥ 8 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hsz
      omega
    split at h
    · rename_i seqLen pos1 hlen
      split at h
      · cases h
      · rename_i hpos
        exact ⟨hs8, seqLen, pos1, hlen, by simpa [bne_iff_ne] using hpos⟩
    · cases h

/-- Validated signatures are prefix-free: no valid signature is a proper prefix of another
    valid signature for the same algorithm. -/
theorem validateSignature_no_proper_prefix (alg : Algorithm) (s₁ s₂ : Signature)
    (h₁ : validateSignature alg s₁ = .ok ())
    (h₂ : validateSignature alg s₂ = .ok ())
    {rest : List UInt8} (hpref : s₁.data.toList ++ rest = s₂.data.toList) :
    rest = [] := by
  have hlen : s₁.size + rest.length = s₂.size := by
    have := congrArg List.length hpref
    simpa [List.length_append] using this
  have hsz_eq : s₁.size = s₂.size := by
    cases alg with
    | ed25519 =>
        dsimp only [validateSignature] at h₁ h₂
        have hs1 : s₁.size = 64 := by
          split at h₁
          · exact beq_iff_eq.mp ‹_›
          · cases h₁
        have hs2 : s₂.size = 64 := by
          split at h₂
          · exact beq_iff_eq.mp ‹_›
          · cases h₂
        omega
    | secp256r1 =>
        unfold validateSignature at h₁ h₂
        simp only [bind, Except.bind, pure, Except.pure] at h₁ h₂
        cases hd₁ : decodeDerEcdsaSig .secp256r1 s₁ with
        | error _ => simp [hd₁] at h₁
        | ok rs₁ =>
          cases hd₂ : decodeDerEcdsaSig .secp256r1 s₂ with
          | error _ => simp [hd₂] at h₂
          | ok rs₂ =>
            obtain ⟨_, seqLen₁, pos₁, hp₁, he₁⟩ := extract_der_len (n := Algorithm.secp256r1Order) rfl hd₁
            obtain ⟨_, seqLen₂, pos₂, hp₂, he₂⟩ := extract_der_len (n := Algorithm.secp256r1Order) rfl hd₂
            have hp₁' := parseDerLengthCopy_prefix hpref hp₁
            rw [hp₁'] at hp₂
            cases hp₂
            omega
    | secp384r1 =>
        unfold validateSignature at h₁ h₂
        simp only [bind, Except.bind, pure, Except.pure] at h₁ h₂
        cases hd₁ : decodeDerEcdsaSig .secp384r1 s₁ with
        | error _ => simp [hd₁] at h₁
        | ok rs₁ =>
          cases hd₂ : decodeDerEcdsaSig .secp384r1 s₂ with
          | error _ => simp [hd₂] at h₂
          | ok rs₂ =>
            obtain ⟨_, seqLen₁, pos₁, hp₁, he₁⟩ := extract_der_len (n := Algorithm.secp384r1Order) rfl hd₁
            obtain ⟨_, seqLen₂, pos₂, hp₂, he₂⟩ := extract_der_len (n := Algorithm.secp384r1Order) rfl hd₂
            have hp₁' := parseDerLengthCopy_prefix hpref hp₁
            rw [hp₁'] at hp₂
            cases hp₂
            omega
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- One-sided injectivity of attenuation `blockPayloadV1` against a plain (no external signature)
    honest attenuation payload, using signature prefix-freeness instead of `NoSublist` on signatures. -/
theorem blockPayloadV1_injective_att_noExt (alg : Algorithm)
    {d₁ d₂ : ByteArray} {pk₁ pk₂ : PublicKey}
    {ps₁ ps₂ : Signature} {es₁ : Option Signature}
    (hd₂ : NoSublist (tagPrefixList "ALGORITHM") d₂.data.toList)
    (hnoZeroExt : ∀ rest, d₁.data.toList ≠ d₂.data.toList ++ 0 :: rest)
    (hpk₁ : pk₁.bytes.size = pk₁.algorithm.publicKeySize)
    (hpk₂ : pk₂.bytes.size = pk₂.algorithm.publicKeySize)
    (hsig₁ : validateSignature alg ps₁ = .ok ())
    (hsig₂ : validateSignature alg ps₂ = .ok ())
    (h : blockPayloadV1 d₁ pk₁ (some ps₁) es₁ = blockPayloadV1 d₂ pk₂ (some ps₂) none) :
    d₁ = d₂ ∧ pk₁ = pk₂ ∧ ps₁ = ps₂ ∧ es₁ = none := by
  have hd : d₁ = d₂ := blockPayloadV1_injective_blockData hd₂ hnoZeroExt h
  subst hd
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
  have hlenA : pk₁.algorithm.toLeBytes.data.toList.length = pk₂.algorithm.toLeBytes.data.toList.length := by
    show pk₁.algorithm.toLeBytes.size = pk₂.algorithm.toLeBytes.size
    rw [algorithm_toLeBytes_size, algorithm_toLeBytes_size]
  obtain ⟨halgL, hrest2⟩ := List.append_inj (by simpa [List.append_assoc] using hl) hlenA
  have halg : pk₁.algorithm = pk₂.algorithm := algorithm_toLeBytes_injective (byteArray_ext_toList halgL)
  have hrest3 : pk₁.bytes.data.toList ++ tailOf (some ps₁) es₁ =
      pk₂.bytes.data.toList ++ tailOf (some ps₂) none := by
    simpa [List.append_assoc] using hrest2
  have hlenPk : pk₁.bytes.data.toList.length = pk₂.bytes.data.toList.length := by
    show pk₁.bytes.size = pk₂.bytes.size; rw [hpk₁, hpk₂, halg]
  obtain ⟨hpkL, htail⟩ := List.append_inj hrest3 hlenPk
  have hpk : pk₁ = pk₂ := by
    cases pk₁; cases pk₂; simp only at halg hpkL; subst halg
    exact congrArg _ (byteArray_ext_toList hpkL)
  simp only [tailOf, optTag, List.append_assoc, List.append_nil, List.append_cancel_left_eq] at htail
  have hrestNil : optTag tagExternalSig es₁ = [] :=
    validateSignature_no_proper_prefix alg ps₁ ps₂ hsig₁ hsig₂ htail
  have hes : es₁ = none := by
    cases es₁ with
    | none => rfl
    | some e =>
        have hne : tagExternalSig.data.toList ≠ [] := by decide
        simp [optTag, List.append_eq_nil_iff, hne] at hrestNil
  subst hes
  simp only [List.append_nil] at htail
  exact ⟨rfl, hpk, byteArray_ext_toList htail, rfl⟩

/-- One-sided injectivity of `externalPayloadV1`: requires `\0PREVSIG` delimiter-freeness only on
    `d₂` and that `d₁` does not extend `d₂` by a leading `0` byte. -/
theorem externalPayloadV1_injective_one_sided {d₁ d₂ : ByteArray} {ps₁ ps₂ : Signature}
    (hd₂ : NoSublist (tagPrefixList "PREVSIG") d₂.data.toList)
    (hnoZeroExt : ∀ rest, d₁.data.toList ≠ d₂.data.toList ++ 0 :: rest)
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
  have hd : d₁ = d₂ := by
    by_cases hlen : d₁.data.toList.length ≤ d₂.data.toList.length
    · exact byteArray_ext_toList (unique_zero_delim_split_le hmid hd₂ hsplit hlen)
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
  subst hd
  exact ⟨rfl, externalPayloadV1_injective_prevSig h⟩

/-- Computable contiguous-sublist test on byte lists. -/
def hasSublistBool (needle haystack : List UInt8) : Bool :=
  needle.isPrefixOf haystack ||
    match haystack with
    | [] => false
    | _ :: t => hasSublistBool needle t

private theorem isPrefixOf_eq_false_iff {needle haystack : List UInt8} :
    needle.isPrefixOf haystack = false ↔ ∀ s, needle ++ s ≠ haystack := by
  induction needle generalizing haystack with
  | nil => simp
  | cons a as ih =>
      cases haystack with
      | nil => simp
      | cons b bs =>
          simp only [List.isPrefixOf_cons_cons, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          constructor
          · intro h s heq
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases h with hab | hpref
            · exact hab heq.1
            · exact (ih.mp hpref) s heq.2
          · intro h
            by_cases hab : a = b
            · right
              refine ih.mpr fun s heq => h s ?_
              simp [hab, heq]
            · left; exact hab

/-- `hasSublistBool needle haystack = false` holds iff `NoSublist needle haystack`. -/
theorem hasSublistBool_eq_false_iff (needle haystack : List UInt8) :
    hasSublistBool needle haystack = false ↔ NoSublist needle haystack := by
  induction haystack with
  | nil =>
      simp only [hasSublistBool, Bool.or_false, isPrefixOf_eq_false_iff, NoSublist]
      constructor
      · intro h p s heq
        cases p with
        | nil => exact h s (by simpa using heq)
        | cons _ _ => simp at heq
      · intro h s heq
        exact h [] s (by simpa using heq)
  | cons x xs ih =>
      simp only [hasSublistBool, Bool.or_eq_false_iff, isPrefixOf_eq_false_iff, ih, NoSublist]
      constructor
      · rintro ⟨hhead, htail⟩ p s heq
        cases p with
        | nil => exact hhead s (by simpa using heq)
        | cons p₀ ps =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact htail ps s heq.2
      · intro h
        refine ⟨fun s heq => h [] s (by simpa using heq), fun p s heq => ?_⟩
        exact h (x :: p) s (by simp [heq])

/-! ## Two-Sided No-Leading-Zero-Extension Injectivity and Raw-Byte Ambiguity -/

private theorem no_lt_of_zero_delim_eq {a b sa sb : List UInt8}
    (h : ∀ rest, b ≠ a ++ 0 :: rest)
    (heq : a ++ (0 :: sa) = b ++ (0 :: sb))
    (hlt : a.length < b.length) : False := by
  have hgt : a.length + 1 ≤ b.length := by omega
  have htake := congrArg (List.take (a.length + 1)) heq.symm
  rw [List.take_append_of_le_length hgt, List.take_append] at htake
  simp only [List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left,
    List.take_succ_cons, List.take_zero] at htake
  exact h (b.drop (a.length + 1)) (by
    calc b
      _ = b.take (a.length + 1) ++ b.drop (a.length + 1) := (List.take_append_drop _ _).symm
      _ = (a ++ [0]) ++ b.drop (a.length + 1) := by rw [htake]
      _ = a ++ 0 :: b.drop (a.length + 1) := by simp [List.append_assoc])

/-- Two-sided zero-delimiter injectivity: if neither `d₁` nor `d₂` extends the other with a
    leading `0` byte, then `d₁ ++ (0 :: s₁) = d₂ ++ (0 :: s₂)` forces `d₁ = d₂ ∧ s₁ = s₂`
    with no `NoSublist` hypothesis. -/
theorem two_sided_zero_delim_eq {d₁ d₂ : ByteArray} {s₁ s₂ : List UInt8}
    (h₁₂ : ∀ rest, d₁.data.toList ≠ d₂.data.toList ++ 0 :: rest)
    (h₂₁ : ∀ rest, d₂.data.toList ≠ d₁.data.toList ++ 0 :: rest)
    (heq : d₁.data.toList ++ (0 :: s₁) = d₂.data.toList ++ (0 :: s₂)) :
    d₁ = d₂ ∧ s₁ = s₂ := by
  have hlen : d₁.data.toList.length = d₂.data.toList.length := by
    rcases Nat.lt_trichotomy d₁.data.toList.length d₂.data.toList.length with hlt | he | hgt
    · exact (no_lt_of_zero_delim_eq h₂₁ heq hlt).elim
    · exact he
    · exact (no_lt_of_zero_delim_eq h₁₂ heq.symm hgt).elim
  obtain ⟨hd, hs⟩ := List.append_inj heq hlen
  exact ⟨byteArray_ext_toList hd, (List.cons.inj hs).2⟩

/-- `NoSublist`-free injectivity of attenuation `blockPayloadV1` against a plain (no external
    signature) attenuation payload, using two-sided no-leading-zero extension on block bytes
    and `validateSignature_no_proper_prefix` on previous signatures. -/
theorem blockPayloadV1_injective_noZeroExt_att_noExt (alg : Algorithm)
    {d₁ d₂ : ByteArray} {pk₁ pk₂ : PublicKey}
    {ps₁ ps₂ : Signature} {es₁ : Option Signature}
    (h₁₂ : ∀ rest, d₁.data.toList ≠ d₂.data.toList ++ 0 :: rest)
    (h₂₁ : ∀ rest, d₂.data.toList ≠ d₁.data.toList ++ 0 :: rest)
    (hpk₁ : pk₁.bytes.size = pk₁.algorithm.publicKeySize)
    (hpk₂ : pk₂.bytes.size = pk₂.algorithm.publicKeySize)
    (hsig₁ : validateSignature alg ps₁ = .ok ())
    (hsig₂ : validateSignature alg ps₂ = .ok ())
    (h : blockPayloadV1 d₁ pk₁ (some ps₁) es₁ = blockPayloadV1 d₂ pk₂ (some ps₂) none) :
    d₁ = d₂ ∧ pk₁ = pk₂ ∧ ps₁ = ps₂ ∧ es₁ = none := by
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
  have hsplit :
      d₁.data.toList ++ (0 :: ("ALGORITHM".toUTF8.data.toList ++ [0] ++
        pk₁.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++
        pk₁.bytes.data.toList ++ tailOf (some ps₁) es₁)) =
      d₂.data.toList ++ (0 :: ("ALGORITHM".toUTF8.data.toList ++ [0] ++
        pk₂.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++
        pk₂.bytes.data.toList ++ tailOf (some ps₂) none)) := by
    simpa [List.append_assoc, htagA] using hl
  obtain ⟨hd, hrest⟩ := two_sided_zero_delim_eq h₁₂ h₂₁ hsplit
  simp only [List.append_assoc, List.append_cancel_left_eq] at hrest
  have hlenA : pk₁.algorithm.toLeBytes.data.toList.length = pk₂.algorithm.toLeBytes.data.toList.length := by
    show pk₁.algorithm.toLeBytes.size = pk₂.algorithm.toLeBytes.size
    rw [algorithm_toLeBytes_size, algorithm_toLeBytes_size]
  obtain ⟨halgL, hrest2⟩ := List.append_inj (by simpa [List.append_assoc] using hrest) hlenA
  have halg : pk₁.algorithm = pk₂.algorithm := algorithm_toLeBytes_injective (byteArray_ext_toList halgL)
  have hrest3 : pk₁.bytes.data.toList ++ tailOf (some ps₁) es₁ =
      pk₂.bytes.data.toList ++ tailOf (some ps₂) none := by
    simpa [List.append_assoc] using hrest2
  have hlenPk : pk₁.bytes.data.toList.length = pk₂.bytes.data.toList.length := by
    show pk₁.bytes.size = pk₂.bytes.size; rw [hpk₁, hpk₂, halg]
  obtain ⟨hpkL, htail⟩ := List.append_inj hrest3 hlenPk
  have hpk : pk₁ = pk₂ := by
    cases pk₁; cases pk₂; simp only at halg hpkL; subst halg
    exact congrArg _ (byteArray_ext_toList hpkL)
  simp only [tailOf, optTag, List.append_assoc, List.append_nil, List.append_cancel_left_eq] at htail
  have hrestNil : optTag tagExternalSig es₁ = [] :=
    validateSignature_no_proper_prefix alg ps₁ ps₂ hsig₁ hsig₂ htail
  have hes : es₁ = none := by
    cases es₁ with
    | none => rfl
    | some e =>
        have hne : tagExternalSig.data.toList ≠ [] := by decide
        simp [optTag, List.append_eq_nil_iff, hne] at hrestNil
  subst hes
  simp only [List.append_nil] at htail
  exact ⟨hd, hpk, byteArray_ext_toList htail, rfl⟩

/-- `NoSublist`-free injectivity of `externalPayloadV1` under two-sided no-leading-zero
    extension on block bytes. -/
theorem externalPayloadV1_injective_noZeroExt {d₁ d₂ : ByteArray} {ps₁ ps₂ : Signature}
    (h₁₂ : ∀ rest, d₁.data.toList ≠ d₂.data.toList ++ 0 :: rest)
    (h₂₁ : ∀ rest, d₂.data.toList ≠ d₁.data.toList ++ 0 :: rest)
    (h : externalPayloadV1 d₁ ps₁ = externalPayloadV1 d₂ ps₂) :
    d₁ = d₂ ∧ ps₁ = ps₂ := by
  have hl := congrArg (fun b => b.data.toList) h
  unfold externalPayloadV1 at hl
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc,
    List.append_cancel_left_eq] at hl
  have htag : tagPrevSig.data.toList = 0 :: "PREVSIG".toUTF8.data.toList ++ [0] := by decide
  have hsplit :
      d₁.data.toList ++ (0 :: ("PREVSIG".toUTF8.data.toList ++ [0] ++ ps₁.data.toList)) =
      d₂.data.toList ++ (0 :: ("PREVSIG".toUTF8.data.toList ++ [0] ++ ps₂.data.toList)) := by
    simpa [List.append_assoc, htag] using hl
  obtain ⟨hd, hps⟩ := two_sided_zero_delim_eq h₁₂ h₂₁ hsplit
  simp only [List.append_assoc, List.append_cancel_left_eq] at hps
  exact ⟨hd, byteArray_ext_toList hps⟩

/-- Raw-byte tightness counterexample: without Protobuf framing / no-leading-zero extension,
    `externalPayloadV1` admits distinct `(d₁, ps₁) ≠ (d₂, ps₂)` with identical byte encodings. -/
theorem externalPayloadV1_raw_ambiguous :
    ∃ d₁ d₂ ps₁ ps₂, d₁ ≠ d₂ ∧ ps₁ ≠ ps₂ ∧
      externalPayloadV1 d₁ ps₁ = externalPayloadV1 d₂ ps₂ := by
  refine ⟨ByteArray.empty, tagPrevSig, tagPrevSig, ByteArray.empty, ?_, ?_, ?_⟩
  · intro h
    have hsz := congrArg ByteArray.size h
    have htag : tagPrevSig.size = 9 := by decide
    simp [htag] at hsz
  · intro h
    have hsz := congrArg ByteArray.size h
    have htag : tagPrevSig.size = 9 := by decide
    simp [htag] at hsz
  · apply byteArray_ext_toList
    simp [externalPayloadV1]

/-- Raw-byte tightness counterexample: without Protobuf framing / no-leading-zero extension,
    `blockPayloadV1` confuses an externally-signed block with a plain attenuation block even
    when the public key has valid Ed25519 length and both `ps₁`, `ps₂` pass `validateSignature .ed25519`. -/
theorem blockPayloadV1_raw_ambiguous :
    ∃ (d₁ d₂ : ByteArray) (pk : PublicKey) (ps₁ ps₂ e₁ : Signature),
      d₁ ≠ d₂ ∧
      pk.bytes.size = pk.algorithm.publicKeySize ∧
      validateSignature .ed25519 ps₁ = .ok () ∧
      validateSignature .ed25519 ps₂ = .ok () ∧
      blockPayloadV1 d₁ pk (some ps₁) (some e₁) = blockPayloadV1 d₂ pk (some ps₂) none := by
  let pk : PublicKey := ⟨.ed25519, ByteArray.mk (Array.replicate 32 0)⟩
  let ps₁ : Signature := ByteArray.mk (Array.replicate 64 1)
  let ps₂ : Signature := ByteArray.mk (Array.replicate 64 2)
  let mid : ByteArray :=
    tagAlgorithm ++ pk.algorithm.toLeBytes ++ tagNextKey ++ pk.bytes ++ tagPrevSig
  let d₁ : ByteArray := ByteArray.empty
  let d₂ : ByteArray := mid ++ ps₁ ++ tagExternalSig
  let e₁ : Signature := mid ++ ps₂
  refine ⟨d₁, d₂, pk, ps₁, ps₂, e₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hsz := congrArg ByteArray.size h
    have hpos : 0 < d₂.size := by
      dsimp only [d₂, mid, ps₁]
      rw [ByteArray.size_append, ByteArray.size_append]
      have hps : (ByteArray.mk (Array.replicate 64 1)).size = 64 := by simp [ByteArray.size]
      omega
    simp [d₁] at hsz
    omega
  · simp [pk, Algorithm.publicKeySize, ByteArray.size]
  · simp [validateSignature, ps₁, ByteArray.size]
  · simp [validateSignature, ps₂, ByteArray.size]
  · apply byteArray_ext_toList
    simp [blockPayloadV1, d₁, d₂, e₁, mid]

end BiscuitProofs.Crypto
