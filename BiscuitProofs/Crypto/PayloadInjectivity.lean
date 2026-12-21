import Biscuit.Crypto.Payload

/-! Domain-separation and injectivity theorems for Eclipse Biscuit v1 signed payloads
and sealing payloads. -/

namespace BiscuitProofs.Crypto

open Biscuit.Crypto Biscuit.Crypto.Payload

/-- `needle` does not occur as a contiguous sublist of `haystack`. -/
def NoSublist {α : Type} (needle haystack : List α) : Prop :=
  ∀ p s, p ++ needle ++ s ≠ haystack

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b := by
  cases a; cases b
  congr
  exact Array.ext' h

private theorem tagBlock_toList :
    tagBlock.data.toList = [0, 0x42, 0x4C, 0x4F, 0x43, 0x4B, 0] := by decide

private theorem tagExternal_toList :
    tagExternal.data.toList = [0, 0x45, 0x58, 0x54, 0x45, 0x52, 0x4E, 0x41, 0x4C, 0] := by decide

private theorem unique_zero_delim_split {mid a₁ b₁ a₂ b₂ : List UInt8}
    (hmid : ∀ c ∈ mid, c ≠ 0)
    (h₁ : NoSublist (0 :: mid) a₁) (h₂ : NoSublist (0 :: mid) a₂)
    (heq : a₁ ++ (0 :: mid ++ [0]) ++ b₁ = a₂ ++ (0 :: mid ++ [0]) ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hle : ∀ {x₁ y₁ x₂ y₂ : List UInt8},
      NoSublist (0 :: mid) x₂ →
      x₁ ++ (0 :: mid ++ [0]) ++ y₁ = x₂ ++ (0 :: mid ++ [0]) ++ y₂ →
      x₁.length ≤ x₂.length → x₁ = x₂ := by
    intro x₁ y₁ x₂ y₂ hx₂ h hlen
    by_cases heq_x : x₁ = x₂
    · exact heq_x
    · exfalso
      have hprefix : x₁ <+: x₂ := by
        have h' : x₁ ++ ((0 :: mid ++ [0]) ++ y₁) = x₂ ++ ((0 :: mid ++ [0]) ++ y₂) := by
          simpa [List.append_assoc] using h
        have htake := congrArg (List.take x₁.length) h'
        rw [List.take_left, List.take_append_of_le_length hlen] at htake
        exact ⟨x₂.drop x₁.length, by
          calc x₁ ++ x₂.drop x₁.length
            _ = x₂.take x₁.length ++ x₂.drop x₁.length := congrArg (· ++ _) htake
            _ = x₂ := List.take_append_drop _ _⟩
      obtain ⟨r, hr⟩ := hprefix
      have hr_pos : 0 < r.length := by
        by_cases h0 : r.length = 0
        · have hrnil : r = [] := List.eq_nil_of_length_eq_zero h0
          rw [hrnil, List.append_nil] at hr
          exact absurd hr heq_x
        · omega
      have hrem : (0 :: mid ++ [0]) ++ y₁ = r ++ (0 :: mid ++ [0]) ++ y₂ := by
        have h' : x₁ ++ ((0 :: mid ++ [0]) ++ y₁) = x₁ ++ (r ++ (0 :: mid ++ [0]) ++ y₂) := by
          simpa [← hr, List.append_assoc] using h
        exact List.append_cancel_left h'
      by_cases hrcmp : (0 :: mid).length ≤ r.length
      · have htake := congrArg (List.take (0 :: mid).length) hrem
        have hl : ((0 :: mid ++ [0]) ++ y₁).take (0 :: mid).length = 0 :: mid := by
          have : (0 :: mid ++ [0]) ++ y₁ = (0 :: mid) ++ ([0] ++ y₁) := by simp [List.append_assoc]
          rw [this, List.take_left]
        have hr' : (r ++ (0 :: mid ++ [0]) ++ y₂).take (0 :: mid).length = r.take (0 :: mid).length := by
          rw [List.append_assoc, List.take_append_of_le_length hrcmp]
        rw [hl, hr'] at htake
        have : x₁ ++ (0 :: mid) ++ r.drop (0 :: mid).length = x₂ := by
          calc x₁ ++ (0 :: mid) ++ r.drop (0 :: mid).length
            _ = x₁ ++ ((0 :: mid) ++ r.drop (0 :: mid).length) := List.append_assoc _ _ _
            _ = x₁ ++ (r.take (0 :: mid).length ++ r.drop (0 :: mid).length) :=
                  congrArg (fun l => x₁ ++ (l ++ r.drop (0 :: mid).length)) htake
            _ = x₁ ++ r := by rw [List.take_append_drop]
            _ = x₂ := hr
        exact hx₂ x₁ (r.drop (0 :: mid).length) this
      · have hrlt : r.length < (0 :: mid).length := Nat.lt_of_not_ge hrcmp
        have hget := congrArg (fun l => l[r.length]?) hrem
        have hget_r : (r ++ (0 :: mid ++ [0]) ++ y₂)[r.length]? = some (0 : UInt8) := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
          simp
        cases hr_eq : r with
        | nil => simp [hr_eq] at hr_pos
        | cons r₀ rs =>
          have hidx : rs.length < mid.length := by
            simp [hr_eq] at hrlt; omega
          have hget_l : ((0 :: mid ++ [0]) ++ y₁)[(r₀ :: rs).length]? = some (mid[rs.length]'hidx) := by
            have h2 : (0 :: mid ++ [0]) ++ y₁ = (0 :: mid) ++ ([0] ++ y₁) := by simp [List.append_assoc]
            rw [h2, List.getElem?_append_left (by simp; omega)]
            simp [List.getElem?_eq_getElem hidx]
          rw [hr_eq] at hget hget_r
          rw [hget_l, hget_r] at hget
          exact hmid _ (List.getElem_mem hidx) (Option.some.inj hget)
  have ha : a₁ = a₂ := by
    by_cases hlen : a₁.length ≤ a₂.length
    · exact hle h₂ heq hlen
    · exact (hle h₁ heq.symm (Nat.le_of_not_ge hlen)).symm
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
    unfold blockPayloadV1
    cases ps₁ <;> cases es <;> simp [tagBlock_toList]
  have he : (externalPayloadV1 d₂ ps₂).data.toList[1]? = some 0x45 := by
    unfold externalPayloadV1
    simp [tagExternal_toList]
  rw [hb, he] at h1
  contradiction

private theorem sealPayload_ne_zero_tag {d : ByteArray} {pk : PublicKey} {sig target : ByteArray}
    {b1 : UInt8} (hb1 : b1 ≠ 0)
    (ht0 : target.data.toList[0]? = some 0) (ht1 : target.data.toList[1]? = some b1)
    (hproto : d.size = 0 ∨ d.get! 0 ≠ 0) :
    sealPayload d pk sig ≠ target := by
  intro h
  cases hproto with
  | inl hempty =>
      have hd : d.data.toList = [] := List.eq_nil_of_length_eq_zero hempty
      have hs1 : (sealPayload d pk sig).data.toList[1]? = some 0 := by
        unfold sealPayload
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
      have hget0 : d.data.toList[0]'hpos = d.get! 0 := by
        have hsz : 0 < d.data.size := hpos
        change d.data[0]'hsz = d.data[0]!
        exact (getElem!_pos d.data 0 hsz).symm
      have hs0 : (sealPayload d pk sig).data.toList[0]? = some (d.get! 0) := by
        unfold sealPayload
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
  refine sealPayload_ne_zero_tag (b1 := 0x42) (by decide) ?_ ?_ hproto
  · unfold blockPayloadV1; cases ps <;> cases es <;> simp [tagBlock_toList]
  · unfold blockPayloadV1; cases ps <;> cases es <;> simp [tagBlock_toList]

/-- Any valid Protobuf block produces a sealing payload disjoint from all v1 external payloads. -/
theorem sealPayload_ne_externalPayloadV1 (d₁ d₂ : ByteArray) (pk₁ : PublicKey)
    (sig ps : Signature) (hproto : d₁.size = 0 ∨ d₁.get! 0 ≠ 0) :
    sealPayload d₁ pk₁ sig ≠ externalPayloadV1 d₂ ps := by
  refine sealPayload_ne_zero_tag (b1 := 0x45) (by decide) ?_ ?_ hproto
  · unfold externalPayloadV1; simp [tagExternal_toList]
  · unfold externalPayloadV1; simp [tagExternal_toList]

/-- ASCII tag prefix `\0NAME` (used for boundary-safe delimiter-freeness). -/
def tagPrefixList (name : String) : List UInt8 :=
  0 :: name.toUTF8.data.toList

/-- Unconditional injectivity of `externalPayloadV1` in `prevSig` for fixed `blockData`. -/
theorem externalPayloadV1_injective_prevSig {d : ByteArray} {ps₁ ps₂ : Signature}
    (h : externalPayloadV1 d ps₁ = externalPayloadV1 d ps₂) : ps₁ = ps₂ := by
  have hl := congrArg (fun b => b.data.toList) h
  unfold externalPayloadV1 at hl
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left hl
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h4 := List.append_cancel_left h3
  have h5 := List.append_cancel_left h4
  have h6 := List.append_cancel_left h5
  exact byteArray_ext_toList h6

/-- Full injectivity of `externalPayloadV1` on `(blockData, prevSig)` when `blockData` does not
    contain the `\0PREVSIG` prefix. -/
theorem externalPayloadV1_injective {d₁ d₂ : ByteArray} {ps₁ ps₂ : Signature}
    (hd₁ : NoSublist (tagPrefixList "PREVSIG") d₁.data.toList)
    (hd₂ : NoSublist (tagPrefixList "PREVSIG") d₂.data.toList)
    (h : externalPayloadV1 d₁ ps₁ = externalPayloadV1 d₂ ps₂) :
    d₁ = d₂ ∧ ps₁ = ps₂ := by
  have hl := congrArg (fun b => b.data.toList) h
  unfold externalPayloadV1 at hl
  simp only [ByteArray.data_append, Array.toList_append, List.append_assoc] at hl
  have h1 := List.append_cancel_left hl
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h4 := List.append_cancel_left h3
  have h5 : d₁.data.toList ++ tagPrevSig.data.toList ++ ps₁.data.toList =
            d₂.data.toList ++ tagPrevSig.data.toList ++ ps₂.data.toList := by
    simpa [List.append_assoc] using h4
  have htag : tagPrevSig.data.toList = 0 :: "PREVSIG".toUTF8.data.toList ++ [0] := by decide
  have hmid : ∀ c ∈ "PREVSIG".toUTF8.data.toList, c ≠ 0 := by decide
  rw [htag] at h5
  obtain ⟨hd, hps⟩ := unique_zero_delim_split hmid hd₁ hd₂ h5
  exact ⟨byteArray_ext_toList hd, byteArray_ext_toList hps⟩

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
  let tailOf : Option Signature → Option Signature → List UInt8
    | none,    none    => []
    | none,    some es => tagExternalSig.data.toList ++ es.data.toList
    | some ps, none    => tagPrevSig.data.toList ++ ps.data.toList
    | some ps, some es => tagPrevSig.data.toList ++ ps.data.toList ++
                          tagExternalSig.data.toList ++ es.data.toList
  have hdecomp : ∀ d pk ps es, (blockPayloadV1 d pk ps es).data.toList =
      tagBlock.data.toList ++ (tagVersion.data.toList ++ ((u32ToLeBytes 1).data.toList ++
      (tagPayload.data.toList ++
      (d.data.toList ++ tagAlgorithm.data.toList ++
        (pk.algorithm.toLeBytes.data.toList ++ tagNextKey.data.toList ++
          pk.bytes.data.toList ++ tailOf ps es))))) := by
    intro d pk ps es
    unfold blockPayloadV1
    cases ps <;> cases es <;> simp [tailOf, List.append_assoc]
  have hl := congrArg (fun b => b.data.toList) h
  rw [hdecomp, hdecomp] at hl
  have h1 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left hl)))
  have htagA : tagAlgorithm.data.toList = 0 :: "ALGORITHM".toUTF8.data.toList ++ [0] := by decide
  have hmidA : ∀ c ∈ "ALGORITHM".toUTF8.data.toList, c ≠ 0 := by decide
  rw [htagA] at h1
  obtain ⟨hd, hrest⟩ := unique_zero_delim_split hmidA hd₁ hd₂ h1
  have hlenA : pk₁.algorithm.toLeBytes.data.toList.length = pk₂.algorithm.toLeBytes.data.toList.length := by
    show pk₁.algorithm.toLeBytes.size = pk₂.algorithm.toLeBytes.size
    rw [algorithm_toLeBytes_size, algorithm_toLeBytes_size]
  have hrest' : pk₁.algorithm.toLeBytes.data.toList ++ (tagNextKey.data.toList ++ pk₁.bytes.data.toList ++ tailOf ps₁ es₁) =
                pk₂.algorithm.toLeBytes.data.toList ++ (tagNextKey.data.toList ++ pk₂.bytes.data.toList ++ tailOf ps₂ es₂) := by
    simpa [List.append_assoc] using hrest
  obtain ⟨halgL, hrest2⟩ := List.append_inj hrest' hlenA
  have halg : pk₁.algorithm = pk₂.algorithm := algorithm_toLeBytes_injective (byteArray_ext_toList halgL)
  have hrest3 : pk₁.bytes.data.toList ++ tailOf ps₁ es₁ = pk₂.bytes.data.toList ++ tailOf ps₂ es₂ := by
    have h' : tagNextKey.data.toList ++ (pk₁.bytes.data.toList ++ tailOf ps₁ es₁) =
              tagNextKey.data.toList ++ (pk₂.bytes.data.toList ++ tailOf ps₂ es₂) := by
      simpa [List.append_assoc] using hrest2
    exact List.append_cancel_left h'
  have hlenPk : pk₁.bytes.data.toList.length = pk₂.bytes.data.toList.length := by
    show pk₁.bytes.size = pk₂.bytes.size
    rw [hpk₁, hpk₂, halg]
  obtain ⟨hpkL, htail⟩ := List.append_inj hrest3 hlenPk
  have hpk : pk₁ = pk₂ := by
    cases pk₁; cases pk₂
    simp only at halg hpkL
    subst halg
    congr
    exact byteArray_ext_toList hpkL
  have hps_es : ps₁ = ps₂ ∧ es₁ = es₂ := by
    have hprev_ne : tagPrevSig.data ≠ #[] := by decide
    have hext_ne : tagExternalSig.data ≠ #[] := by decide
    have hprev1 : tagPrevSig.data.toList[1]? = some 0x50 := by decide
    have hext1 : tagExternalSig.data.toList[1]? = some 0x45 := by decide
    have htagE : tagExternalSig.data.toList = 0 :: "EXTERNALSIG".toUTF8.data.toList ++ [0] := by decide
    have hmidE : ∀ c ∈ "EXTERNALSIG".toUTF8.data.toList, c ≠ 0 := by decide
    cases ps₁ with
    | none =>
      cases ps₂ with
      | none =>
        cases es₁ <;> cases es₂ <;> simp [tailOf] at htail
        · exact ⟨rfl, rfl⟩
        · exact absurd htail.1 hext_ne
        · exact absurd htail.1 hext_ne
        · exact ⟨rfl, congrArg some (by cases ‹Signature›; cases ‹Signature›; simp at htail; subst htail; rfl)⟩
      | some s₂ =>
        cases es₁ with
        | none =>
          cases es₂ <;> simp [tailOf] at htail
          · exact absurd htail.1 hprev_ne
          · exact absurd htail.1 hprev_ne
        | some e₁ =>
          exfalso
          have hidx := congrArg (fun l => l[1]?) htail
          cases es₂ <;> simp [tailOf, List.append_assoc] at hidx
          all_goals
            rw [List.getElem?_append_left (by decide), List.getElem?_append_left (by decide),
                hext1, hprev1] at hidx
            contradiction
    | some s₁ =>
      cases ps₂ with
      | none =>
        cases es₂ with
        | none =>
          cases es₁ <;> simp [tailOf] at htail
          · exact absurd htail.1 hprev_ne
          · exact absurd htail.1 hprev_ne
        | some e₂ =>
          exfalso
          have hidx := congrArg (fun l => l[1]?) htail
          cases es₁ <;> simp [tailOf, List.append_assoc] at hidx
          all_goals
            rw [List.getElem?_append_left (by decide), List.getElem?_append_left (by decide),
                hprev1, hext1] at hidx
            contradiction
      | some s₂ =>
        have htail' :
            s₁.data.toList ++ (match es₁ with | none => [] | some e => tagExternalSig.data.toList ++ e.data.toList) =
            s₂.data.toList ++ (match es₂ with | none => [] | some e => tagExternalSig.data.toList ++ e.data.toList) := by
          cases es₁ <;> cases es₂ <;> simp [tailOf, List.append_assoc] at htail ⊢
          all_goals exact htail
        cases es₁ with
        | none =>
          cases es₂ with
          | none =>
            simp at htail'
            cases s₁; cases s₂
            simp at htail'
            subst htail'
            exact ⟨rfl, rfl⟩
          | some e₂ =>
            exfalso
            simp at htail'
            have : s₂.data.toList ++ tagPrefixList "EXTERNALSIG" ++ ([0] ++ e₂.data.toList) = s₁.data.toList := by
              rw [htail']
              have : tagExternalSig.data.toList = tagPrefixList "EXTERNALSIG" ++ [0] := by decide
              simp [this, List.append_assoc]
            exact hps₁ s₁ rfl s₂.data.toList ([0] ++ e₂.data.toList) this
        | some e₁ =>
          cases es₂ with
          | none =>
            exfalso
            simp at htail'
            have : s₁.data.toList ++ tagPrefixList "EXTERNALSIG" ++ ([0] ++ e₁.data.toList) = s₂.data.toList := by
              rw [← htail']
              have : tagExternalSig.data.toList = tagPrefixList "EXTERNALSIG" ++ [0] := by decide
              simp [this, List.append_assoc]
            exact hps₂ s₂ rfl s₁.data.toList ([0] ++ e₁.data.toList) this
          | some e₂ =>
            have htail'' :
                s₁.data.toList ++ (0 :: "EXTERNALSIG".toUTF8.data.toList ++ [0]) ++ e₁.data.toList =
                s₂.data.toList ++ (0 :: "EXTERNALSIG".toUTF8.data.toList ++ [0]) ++ e₂.data.toList := by
              simpa [List.append_assoc, htagE] using htail'
            obtain ⟨hs, he⟩ := unique_zero_delim_split hmidE (hps₁ s₁ rfl) (hps₂ s₂ rfl) htail''
            exact ⟨congrArg some (byteArray_ext_toList hs), congrArg some (byteArray_ext_toList he)⟩
  exact ⟨byteArray_ext_toList hd, hpk, hps_es.1, hps_es.2⟩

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
