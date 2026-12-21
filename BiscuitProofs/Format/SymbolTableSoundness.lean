import Biscuit.Crypto.Payload
import Biscuit.Format.SymbolTable

/-! Symbol-table resolution, monotonicity, third-party isolation, and v1 tag distinctness proofs. -/

namespace BiscuitProofs.Format

open Biscuit.Crypto
open Biscuit.Format

/-! ### 1. Default Symbol Table Properties -/

theorem defaultSymbols_size : defaultSymbols.size = 28 := rfl

theorem defaultSymbols_lt_offset : defaultSymbols.size < defaultSymbolOffset := by decide

theorem defaultSymbols_nodup :
    ∀ (i j : Fin defaultSymbols.size), defaultSymbols[i] = defaultSymbols[j] → i = j := by
  decide

/-! ### 2. Interning & Block-Extension Preservation -/

private theorem findIdx?_some_getElem {α : Type} [BEq α] [LawfulBEq α]
    (arr : Array α) (x : α) (i : Nat) (h : arr.findIdx? (· == x) = some i) :
    ∃ hi : i < arr.size, arr[i]'hi = x := by
  rw [Array.findIdx?_eq_some_iff_getElem] at h
  exact ⟨h.1, beq_iff_eq.mp h.2.1⟩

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
      obtain ⟨hi, hget⟩ := findIdx?_some_getElem st.defaultSymbols s i h1
      have hlt : i < defaultSymbolOffset := Nat.lt_of_lt_of_le hi hdef
      have hmod : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by omega)
      simp [SymbolTable.resolve?, hmod, hlt, hi, hget]
  | none =>
      cases h2 : st.symbols.findIdx? (· == s) with
      | some i =>
          obtain ⟨hi, hget⟩ := findIdx?_some_getElem st.symbols s i h2
          have hmod : (defaultSymbolOffset + i).toUInt64.toNat = defaultSymbolOffset + i :=
            Nat.mod_eq_of_lt (by omega)
          dsimp only; rw [SymbolTable.resolve?, hmod]
          simp [show ¬(defaultSymbolOffset + i < defaultSymbolOffset) by omega, hi, hget]
      | none =>
          have hmod : (defaultSymbolOffset + st.symbols.size).toUInt64.toNat =
              defaultSymbolOffset + st.symbols.size := Nat.mod_eq_of_lt hbound
          dsimp only; rw [SymbolTable.resolve?, hmod]
          simp [show ¬(defaultSymbolOffset + st.symbols.size < defaultSymbolOffset) by omega]

theorem resolve_intern_preserves (st : SymbolTable) (s : String) (idx : UInt64) (existing : String)
    (h : st.resolve? idx = some existing) :
    (st.intern s).1.resolve? idx = some existing := by
  unfold SymbolTable.intern
  cases st.indexOf? s with
  | some _ => exact h
  | none =>
      unfold SymbolTable.resolve? at h ⊢; dsimp only at h ⊢
      split at h
      · rename_i hlt; simp [hlt, h]
      · rename_i hge
        simp only [hge, ↓reduceIte] at h ⊢
        have hi := (Array.getElem?_eq_some_iff.mp h).1
        rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi]; exact h

/-- Generic `foldlM` invariant for appending distinct entries into an array field of a state. -/
private theorem foldlM_push_distinct {α β ε : Type}
    (proj : α → Array β) (inv : α → α → Prop)
    (hrefl : ∀ a, inv a a) (htrans : ∀ a b c, inv a b → inv b c → inv a c)
    (dup : α → β → Bool) (err : β → ε) (push : α → β → α)
    (hproj : ∀ a x, proj (push a x) = (proj a).push x)
    (hinv : ∀ a x, inv a (push a x))
    (xs : List β) :
    ∀ (st st' : α),
      xs.foldlM (m := Except ε) (init := st) (fun acc x =>
        if dup acc x then Except.error (err x) else Except.ok (push acc x)) = .ok st' →
      inv st st' ∧ proj st' = proj st ++ xs.toArray := by
  induction xs with
  | nil =>
      intro st st' h
      simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨hrefl st, by simp⟩
  | cons x rest ih =>
      intro st st' h
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
      by_cases hd : dup st x
      · simp [hd] at h
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hi, hp⟩ := ih (push st x) st' h
        exact ⟨htrans _ _ _ (hinv st x) hi, by rw [hp, hproj]; exact Array.ext' (by simp)⟩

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
  | error _ => rw [h1] at h; cases h
  | ok st1 =>
      rw [h1] at h; dsimp only at h
      rw [← Array.foldlM_toList] at h1 h
      have ⟨⟨hd1, hp1⟩, hs1⟩ := foldlM_push_distinct
        (proj := SymbolTable.symbols)
        (inv := fun a b => b.defaultSymbols = a.defaultSymbols ∧ b.publicKeys = a.publicKeys)
        (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩)
        (fun a s => (a.indexOf? s).isSome) SymbolError.symbolOverlap
        (fun a s => { a with symbols := a.symbols.push s })
        (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) syms.toList st st1 h1
      have ⟨⟨hd2, hs2⟩, hp2⟩ := foldlM_push_distinct
        (proj := SymbolTable.publicKeys)
        (inv := fun a b => b.defaultSymbols = a.defaultSymbols ∧ b.symbols = a.symbols)
        (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩)
        (fun a pk => (a.indexOfPublicKey? pk).isSome) (fun _ => SymbolError.publicKeyOverlap)
        (fun a pk => { a with publicKeys := a.publicKeys.push pk })
        (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) pks.toList st1 st' h
      exact ⟨hd2.trans hd1, by simpa using hs2.trans hs1, by simpa [hp1] using hp2⟩

theorem resolve_extendBlock_preserves (st st' : SymbolTable)
    (syms : Array String) (pks : Array PublicKey) (idx : UInt64) (existing : String)
    (hext : st.extendBlock syms pks = .ok st')
    (hres : st.resolve? idx = some existing) :
    st'.resolve? idx = some existing := by
  obtain ⟨hd, hs, _⟩ := extendBlock_append_structure st st' syms pks hext
  unfold SymbolTable.resolve? at hres ⊢; dsimp only at hres ⊢
  rw [hd, hs]
  split at hres
  · rename_i hlt; simp [hlt, hres]
  · rename_i hge
    simp only [hge, ↓reduceIte] at hres ⊢
    rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hres).1]; exact hres

theorem resolvePublicKey_extendBlock_preserves (st st' : SymbolTable)
    (syms : Array String) (pks : Array PublicKey) (idx : Nat) (existing : PublicKey)
    (hext : st.extendBlock syms pks = .ok st')
    (hres : st.resolvePublicKey? idx = some existing) :
    st'.resolvePublicKey? idx = some existing := by
  obtain ⟨_, _, hp⟩ := extendBlock_append_structure st st' syms pks hext
  unfold SymbolTable.resolvePublicKey? at hres ⊢
  rw [hp, Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hres).1]; exact hres

/-! ### 3. Third-Party Block Isolation -/

/-- A third-party block never mutates the token-wide symbol or public-key table. -/
theorem thirdParty_token_table_unchanged (tokenSt tokenSt' localSt : SymbolTable)
    (syms : Array String) (pks : Array PublicKey)
    (h : tokenSt.forBlock true syms pks = .ok (tokenSt', localSt)) :
    tokenSt' = tokenSt := by
  unfold SymbolTable.forBlock at h
  simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hiso : SymbolTable.isolated syms pks with
  | error _ => rw [hiso] at h; cases h
  | ok _ => rw [hiso] at h; exact (Prod.mk.inj (Except.ok.inj h)).1.symm

/-- A third-party block's effective table is completely independent of the token-wide table. -/
theorem thirdParty_isolated_independent (tokenSt1 tokenSt2 t1' t2' local1 local2 : SymbolTable)
    (syms : Array String) (pks : Array PublicKey)
    (h1 : tokenSt1.forBlock true syms pks = .ok (t1', local1))
    (h2 : tokenSt2.forBlock true syms pks = .ok (t2', local2)) :
    local1 = local2 := by
  unfold SymbolTable.forBlock at h1 h2
  simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h1 h2
  cases hiso : SymbolTable.isolated syms pks with
  | error _ => rw [hiso] at h1; cases h1
  | ok _ =>
      rw [hiso] at h1 h2
      exact (Prod.mk.inj (Except.ok.inj h1)).2.symm.trans (Prod.mk.inj (Except.ok.inj h2)).2

/-- Every non-default symbol and public key resolved by a third-party block comes solely from its own block lists. -/
theorem thirdParty_local_only (localSt : SymbolTable)
    (syms : Array String) (pks : Array PublicKey)
    (h : SymbolTable.isolated syms pks = .ok localSt) :
    localSt.defaultSymbols = defaultSymbols ∧
    localSt.symbols = syms ∧
    localSt.publicKeys = pks := by
  obtain ⟨hd, hs, hp⟩ := extendBlock_append_structure SymbolTable.empty localSt syms pks h
  simpa [SymbolTable.empty] using And.intro hd (And.intro hs hp)

/-- An empty third-party block resolves zero user symbols (`≥ 1024`) and zero public keys. -/
theorem thirdParty_empty_resolves_no_token_entries (idx : UInt64) (pkIdx : Nat)
    (hidx : defaultSymbolOffset ≤ idx.toNat) :
    SymbolTable.isolated #[] #[] = .ok SymbolTable.empty ∧
    SymbolTable.empty.resolve? idx = none ∧
    SymbolTable.empty.resolvePublicKey? pkIdx = none :=
  ⟨rfl, by simp [SymbolTable.resolve?, SymbolTable.empty, show ¬(idx.toNat < defaultSymbolOffset) by omega],
    by simp [SymbolTable.resolvePublicKey?, SymbolTable.empty]⟩

/-! ### 4. v1 Payload Tag Distinctness -/

theorem tagBlock_ne_tagExternal :
    Payload.tagBlock ≠ Payload.tagExternal := by decide

private def v1Tags : Array ByteArray := #[
  Payload.tagBlock, Payload.tagExternal, Payload.tagVersion, Payload.tagPayload,
  Payload.tagAlgorithm, Payload.tagNextKey, Payload.tagPrevSig, Payload.tagExternalSig
]

theorem v1_tags_pairwise_distinct :
    ∀ (i j : Fin v1Tags.size), v1Tags[i] = v1Tags[j] → i = j := by decide

end BiscuitProofs.Format
