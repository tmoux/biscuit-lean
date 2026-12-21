import BiscuitProofs.Format.WirePrimitives
import BiscuitProofs.Format.MessageRoundtrip
import BiscuitProofs.Format.SymbolTableSoundness
import BiscuitProofs.Crypto.PayloadInjectivity

/-! Re-exports all wire codec, message round-trip, and symbol-table soundness proofs. -/

namespace BiscuitProofs.Format

open Biscuit.Crypto
open Biscuit.Format.Protobuf

/-- Alias of `BiscuitProofs.Crypto.blockPayloadV1_ne_externalPayloadV1`. -/
theorem blockPayloadV1_ne_externalPayloadV1
    (d1 d2 : ByteArray) (nk : PublicKey)
    (ps1 es1 : Option Signature) (ps2 : Signature) :
    Payload.blockPayloadV1 d1 nk ps1 es1 ≠ Payload.externalPayloadV1 d2 ps2 :=
  BiscuitProofs.Crypto.blockPayloadV1_ne_externalPayloadV1 d1 d2 nk ps1 es1 ps2

/-! ### Prefix Self-Delimitation & Zero-Tag Rejection for `decodeBlock` -/

private theorem decodeVarintLoop_prefix {buf₁ buf₂ : ByteArray}
    (hle : buf₁.size ≤ buf₂.size)
    (hagree : ∀ i (h : i < buf₁.size), buf₂[i]'(Nat.lt_of_lt_of_le h hle) = buf₁[i]'h)
    (fuel pos : Nat) (shift acc : UInt64) (v : UInt64) (next : Nat)
    (h : decodeVarintLoop fuel buf₁ pos shift acc = .ok (v, next)) :
    decodeVarintLoop fuel buf₂ pos shift acc = .ok (v, next) := by
  induction fuel generalizing pos shift acc with
  | zero => simp [decodeVarintLoop] at h
  | succ fuel' ih =>
      unfold decodeVarintLoop at h ⊢
      split at h
      · rename_i hlt
        have hlt2 : pos < buf₂.size := Nat.lt_of_lt_of_le hlt hle
        simp only [hlt2, ↓reduceDIte, hagree pos hlt]
        dsimp only at h
        split at h
        · cases h
        · rename_i hok
          simp only [hok]
          split at h
          · rename_i hstop; simp only [hstop, ↓reduceIte]; exact h
          · rename_i hcont; simp only [hcont]; exact ih _ _ _ h
      · cases h

private theorem decodeVarint_prefix {buf₁ buf₂ : ByteArray}
    (hle : buf₁.size ≤ buf₂.size)
    (hagree : ∀ i (h : i < buf₁.size), buf₂[i]'(Nat.lt_of_lt_of_le h hle) = buf₁[i]'h)
    (pos : Nat) (v : UInt64) (next : Nat)
    (h : decodeVarint buf₁ pos = .ok (v, next)) :
    decodeVarint buf₂ pos = .ok (v, next) :=
  decodeVarintLoop_prefix hle hagree 10 pos 0 0 v next h

private theorem decodeTag_prefix {buf₁ buf₂ : ByteArray}
    (hle : buf₁.size ≤ buf₂.size)
    (hagree : ∀ i (h : i < buf₁.size), buf₂[i]'(Nat.lt_of_lt_of_le h hle) = buf₁[i]'h)
    (pos : Nat) (fn : UInt32) (wt : WireType) (next : Nat)
    (h : decodeTag buf₁ pos = .ok (fn, wt, next)) :
    decodeTag buf₂ pos = .ok (fn, wt, next) := by
  unfold decodeTag at h ⊢
  simp only [Bind.bind, Except.bind] at h ⊢
  cases hv : decodeVarint buf₁ pos with
  | error _ => rw [hv] at h; cases h
  | ok p =>
      rw [hv] at h
      rw [decodeVarint_prefix hle hagree pos p.1 p.2 hv]
      exact h

private theorem decodeTag_zero_byte {buf : ByteArray} {pos : Nat}
    (hlt : pos < buf.size) (hzero : buf[pos]'hlt = 0) :
    decodeTag buf pos = .error .invalidFieldNumber := by
  have hv : decodeVarint buf pos = .ok (0, pos + 1) := by
    unfold decodeVarint decodeVarintLoop
    simp [hlt, hzero]
  unfold decodeTag
  simp [Bind.bind, Except.bind, hv, throw, throwThe, MonadExceptOf.throw]

private theorem skipField_prefix {buf₁ buf₂ : ByteArray}
    (hle : buf₁.size ≤ buf₂.size)
    (hagree : ∀ i (h : i < buf₁.size), buf₂[i]'(Nat.lt_of_lt_of_le h hle) = buf₁[i]'h) :
    ∀ (depth : Nat) (fn : UInt32) (wt : WireType) (pos endPos₁ endPos₂ next : Nat),
      endPos₁ ≤ endPos₂ →
      skipField depth buf₁ fn wt pos endPos₁ = .ok next →
      skipField depth buf₂ fn wt pos endPos₂ = .ok next := by
  intro depth
  induction depth with
  | zero =>
      intro fn wt pos endPos₁ endPos₂ next hend h
      cases wt with
      | varint =>
          unfold skipField at h ⊢; simp only [Bind.bind, Except.bind] at h ⊢
          cases hv : decodeVarint buf₁ pos with
          | error _ => rw [hv] at h; cases h
          | ok p =>
              rw [hv] at h; rw [decodeVarint_prefix hle hagree pos p.1 p.2 hv]
              dsimp only at h ⊢
              split at h
              · cases h
              · rename_i hle1
                have hle2 : ¬ (p.2 > endPos₂) := by omega
                simp only [hle2, ↓reduceIte]; exact h
      | fixed64 =>
          unfold skipField at h ⊢
          split at h
          · rename_i hok
            have hok2 : (pos ≤ endPos₂ && 8 ≤ endPos₂ - pos) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢; omega
            simp only [hok2, ↓reduceIte]; exact h
          · cases h
      | lengthDelimited =>
          unfold skipField at h ⊢; simp only [Bind.bind, Except.bind] at h ⊢
          cases hv : decodeVarint buf₁ pos with
          | error _ => rw [hv] at h; cases h
          | ok p =>
              rw [hv] at h; rw [decodeVarint_prefix hle hagree pos p.1 p.2 hv]
              dsimp only at h ⊢
              split at h
              · rename_i hok
                have hok2 : (p.2 ≤ endPos₂ && p.1.toNat ≤ endPos₂ - p.2) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢; omega
                simp only [hok2, ↓reduceIte]; exact h
              · cases h
      | fixed32 =>
          unfold skipField at h ⊢
          split at h
          · rename_i hok
            have hok2 : (pos ≤ endPos₂ && 4 ≤ endPos₂ - pos) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢; omega
            simp only [hok2, ↓reduceIte]; exact h
          · cases h
      | endGroup => simp [skipField, throw, throwThe, MonadExceptOf.throw] at h
      | startGroup => simp [skipField, throw, throwThe, MonadExceptOf.throw] at h
  | succ depth' ih =>
      intro fn wt pos endPos₁ endPos₂ next hend h
      cases wt with
      | varint =>
          unfold skipField at h ⊢; simp only [Bind.bind, Except.bind] at h ⊢
          cases hv : decodeVarint buf₁ pos with
          | error _ => rw [hv] at h; cases h
          | ok p =>
              rw [hv] at h; rw [decodeVarint_prefix hle hagree pos p.1 p.2 hv]
              dsimp only at h ⊢
              split at h
              · cases h
              · rename_i hle1
                have hle2 : ¬ (p.2 > endPos₂) := by omega
                simp only [hle2, ↓reduceIte]; exact h
      | fixed64 =>
          unfold skipField at h ⊢
          split at h
          · rename_i hok
            have hok2 : (pos ≤ endPos₂ && 8 ≤ endPos₂ - pos) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢; omega
            simp only [hok2, ↓reduceIte]; exact h
          · cases h
      | lengthDelimited =>
          unfold skipField at h ⊢; simp only [Bind.bind, Except.bind] at h ⊢
          cases hv : decodeVarint buf₁ pos with
          | error _ => rw [hv] at h; cases h
          | ok p =>
              rw [hv] at h; rw [decodeVarint_prefix hle hagree pos p.1 p.2 hv]
              dsimp only at h ⊢
              split at h
              · rename_i hok
                have hok2 : (p.2 ≤ endPos₂ && p.1.toNat ≤ endPos₂ - p.2) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢; omega
                simp only [hok2, ↓reduceIte]; exact h
              · cases h
      | fixed32 =>
          unfold skipField at h ⊢
          split at h
          · rename_i hok
            have hok2 : (pos ≤ endPos₂ && 4 ≤ endPos₂ - pos) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢; omega
            simp only [hok2, ↓reduceIte]; exact h
          · cases h
      | endGroup => simp [skipField, throw, throwThe, MonadExceptOf.throw] at h
      | startGroup =>
          unfold skipField at h ⊢
          suffices hloop : ∀ (f₁ f₂ cur : Nat),
              f₁ ≤ f₂ →
              skipField.skipGroup depth' buf₁ fn endPos₁ f₁ cur = .ok next →
              skipField.skipGroup depth' buf₂ fn endPos₂ f₂ cur = .ok next from
            hloop (endPos₁ - pos) (endPos₂ - pos) pos (by omega) h
          intro f₁
          induction f₁ with
          | zero =>
              intro f₂ cur _ h1
              unfold skipField.skipGroup at h1
              split at h1 <;> cases h1
          | succ f₁' ihg =>
              intro f₂ cur hfle h1
              cases f₂ with
              | zero => omega
              | succ f₂' =>
                  unfold skipField.skipGroup at h1 ⊢
                  by_cases hge : cur ≥ endPos₁
                  · simp [hge] at h1
                  · have hge2 : ¬ (cur ≥ endPos₂) := by omega
                    simp only [hge, ↓reduceIte] at h1
                    simp only [hge2, ↓reduceIte]
                    cases ht : decodeTag buf₁ cur with
                    | error _ => rw [ht] at h1; cases h1
                    | ok t =>
                        rcases t with ⟨gfn, gwt, afterTag⟩
                        rw [ht] at h1
                        rw [decodeTag_prefix hle hagree cur gfn gwt afterTag ht]
                        by_cases hat : afterTag > endPos₁
                        · simp [hat] at h1
                        · have hat2 : ¬ (afterTag > endPos₂) := by omega
                          simp only [hat, ↓reduceIte] at h1
                          simp only [hat2, ↓reduceIte]
                          by_cases hgrp : gwt == .endGroup
                          · simp only [hgrp, ↓reduceIte] at h1 ⊢; exact h1
                          · simp only [hgrp, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                            cases hs : skipField depth' buf₁ gfn gwt afterTag endPos₁ with
                            | error _ => rw [hs] at h1; cases h1
                            | ok nxt =>
                                rw [hs] at h1
                                rw [ih gfn gwt afterTag endPos₁ endPos₂ nxt hend hs]
                                by_cases hbad : (nxt ≤ cur || nxt > endPos₁) = true
                                · simp [hbad] at h1
                                · have hbad2 : ¬ ((nxt ≤ cur || nxt > endPos₂) = true) := by
                                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad ⊢; omega
                                  simp only [hbad] at h1
                                  simp only [hbad2]
                                  exact ihg f₂' nxt (by omega) h1

/-- Any decoded Protobuf `Block` is either empty or has a non-zero first byte (field number ≥ 1). -/
theorem decodeBlock_first_byte_ne_zero (d : ByteArray) (limits : DecodeLimits) (blk : Block)
    (h : decodeBlock d limits = .ok blk) :
    d.size = 0 ∨ d.get! 0 ≠ 0 := by
  by_cases hsz : d.size = 0
  · exact .inl hsz
  · right
    intro hz
    have hpos : 0 < d.size := Nat.pos_of_ne_zero hsz
    have hget : d[0]'hpos = 0 := by
      have hg : d.get! 0 = d[0]'hpos := by
        show d.data[0]! = d.data[0]'hpos
        exact getElem!_pos d.data 0 hpos
      rw [← hg]; exact hz
    unfold decodeBlock decodeTopLevel at h
    split at h
    · cases h
    · unfold decodeBlockSlice at h
      cases hdep : limits.maxDepth with
      | zero => rw [hdep] at h; cases h
      | succ depth' =>
          rw [hdep] at h
          unfold decodeFields decodeFieldsLoop at h
          have hge : ¬ (0 ≥ d.size) := by omega
          simp only [hge, ↓reduceIte] at h
          have hsub : d.size - 0 = (d.size - 1) + 1 := by omega
          rw [hsub] at h
          dsimp only at h
          rw [decodeTag_zero_byte hpos hget] at h
          cases h

private theorem skipField_depth_indep (buf : ByteArray) :
    ∀ (a b : Nat) (f : UInt32) (w : WireType) (p e r₁ r₂ : Nat),
      skipField a buf f w p e = .ok r₁ → skipField b buf f w p e = .ok r₂ → r₁ = r₂ := by
  intro a
  induction a with
  | zero =>
      intro b f w p e r₁ r₂ ha hb
      cases w with
      | startGroup | endGroup => simp [skipField, throw, throwThe, MonadExceptOf.throw] at ha
      | varint | fixed64 | lengthDelimited | fixed32 =>
          cases b <;> (unfold skipField at ha hb; rw [ha] at hb; exact Except.ok.inj hb)
  | succ a' iha =>
      intro b f w p e r₁ r₂ ha hb
      cases w with
      | endGroup => simp [skipField, throw, throwThe, MonadExceptOf.throw] at ha
      | varint | fixed64 | lengthDelimited | fixed32 =>
          cases b <;> (unfold skipField at ha hb; rw [ha] at hb; exact Except.ok.inj hb)
      | startGroup =>
          cases b with
          | zero => simp [skipField, throw, throwThe, MonadExceptOf.throw] at hb
          | succ b' =>
              unfold skipField at ha hb
              suffices hg : ∀ (fuel cur' : Nat),
                  skipField.skipGroup a' buf f e fuel cur' = .ok r₁ →
                  skipField.skipGroup b' buf f e fuel cur' = .ok r₂ → r₁ = r₂ from
                hg (e - p) p ha hb
              intro fuel
              induction fuel with
              | zero => intro cur' h₁ _; unfold skipField.skipGroup at h₁; split at h₁ <;> cases h₁
              | succ fuel' ihf =>
                  intro cur' h₁ h₂
                  unfold skipField.skipGroup at h₁ h₂
                  by_cases hng : cur' ≥ e
                  · simp [hng] at h₁
                  · simp only [hng, ↓reduceIte] at h₁ h₂
                    cases ht : decodeTag buf cur' with
                    | error _ => rw [ht] at h₁; cases h₁
                    | ok t =>
                        rcases t with ⟨gfn, gwt, afterTag⟩
                        rw [ht] at h₁ h₂
                        by_cases hna : afterTag > e
                        · simp [hna] at h₁
                        · simp only [hna, ↓reduceIte] at h₁ h₂
                          by_cases heg : gwt == .endGroup
                          · simp only [heg, ↓reduceIte] at h₁ h₂
                            by_cases hfe : gfn == f
                            · simp only [hfe, ↓reduceIte, Except.ok.injEq] at h₁ h₂; omega
                            · simp [hfe] at h₁
                          · simp only [heg, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
                            cases hs1 : skipField a' buf gfn gwt afterTag e with
                            | error _ => rw [hs1] at h₁; cases h₁
                            | ok nxt1 =>
                                cases hs2 : skipField b' buf gfn gwt afterTag e with
                                | error _ => rw [hs2] at h₂; cases h₂
                                | ok nxt2 =>
                                    rw [hs1] at h₁; rw [hs2] at h₂
                                    have hnx := iha b' gfn gwt afterTag e nxt1 nxt2 hs1 hs2
                                    subst hnx
                                    by_cases hbad : (nxt1 ≤ cur' || nxt1 > e) = true
                                    · simp [hbad] at h₁
                                    · simp only [hbad] at h₁ h₂
                                      exact ihf nxt1 h₁ h₂

private theorem decodeBlockStep_nextPos {buf₁ buf₂ : ByteArray}
    (hle : buf₁.size ≤ buf₂.size)
    (hagree : ∀ i (h : i < buf₁.size), buf₂[i]'(Nat.lt_of_lt_of_le h hle) = buf₁[i]'h)
    (d₁ d₂ : Nat) (endPos₁ endPos₂ : Nat) (hend : endPos₁ ≤ endPos₂)
    (acc₁ acc₂ : Block) (fn : UInt32) (wt : WireType) (cur : Nat)
    (b₁ b₂ : Block) (next₁ next₂ : Nat)
    (h1 : (match fn with
      | 1 => do let (s, n) ← decodeStringField buf₁ fn wt cur endPos₁; pure ({ acc₁ with symbols := acc₁.symbols.push s }, n)
      | 2 => do let (c, n) ← decodeStringField buf₁ fn wt cur endPos₁; pure ({ acc₁ with context := some c }, n)
      | 3 => do let (v, n) ← decodeUInt32Field buf₁ fn wt cur endPos₁; pure ({ acc₁ with version := some v }, n)
      | 4 => do let (f, n) ← decodeSubmessage buf₁ fn wt cur endPos₁ (decodeFactSlice d₁); pure ({ acc₁ with facts := acc₁.facts.push f }, n)
      | 5 => do let (r, n) ← decodeSubmessage buf₁ fn wt cur endPos₁ (decodeRuleSlice d₁); pure ({ acc₁ with rules := acc₁.rules.push r }, n)
      | 6 => do let (c, n) ← decodeSubmessage buf₁ fn wt cur endPos₁ (decodeCheckSlice d₁); pure ({ acc₁ with checks := acc₁.checks.push c }, n)
      | 7 => do let (s, n) ← decodeSubmessage buf₁ fn wt cur endPos₁ (decodeScopeSlice d₁); pure ({ acc₁ with scope := acc₁.scope.push s }, n)
      | 8 => do let (pk, n) ← decodeSubmessage buf₁ fn wt cur endPos₁ (decodePublicKeySlice d₁); pure ({ acc₁ with publicKeys := acc₁.publicKeys.push pk }, n)
      | _ => do let n ← skipField d₁ buf₁ fn wt cur endPos₁; pure (acc₁, n)) = .ok (b₁, next₁))
    (h2 : (match fn with
      | 1 => do let (s, n) ← decodeStringField buf₂ fn wt cur endPos₂; pure ({ acc₂ with symbols := acc₂.symbols.push s }, n)
      | 2 => do let (c, n) ← decodeStringField buf₂ fn wt cur endPos₂; pure ({ acc₂ with context := some c }, n)
      | 3 => do let (v, n) ← decodeUInt32Field buf₂ fn wt cur endPos₂; pure ({ acc₂ with version := some v }, n)
      | 4 => do let (f, n) ← decodeSubmessage buf₂ fn wt cur endPos₂ (decodeFactSlice d₂); pure ({ acc₂ with facts := acc₂.facts.push f }, n)
      | 5 => do let (r, n) ← decodeSubmessage buf₂ fn wt cur endPos₂ (decodeRuleSlice d₂); pure ({ acc₂ with rules := acc₂.rules.push r }, n)
      | 6 => do let (c, n) ← decodeSubmessage buf₂ fn wt cur endPos₂ (decodeCheckSlice d₂); pure ({ acc₂ with checks := acc₂.checks.push c }, n)
      | 7 => do let (s, n) ← decodeSubmessage buf₂ fn wt cur endPos₂ (decodeScopeSlice d₂); pure ({ acc₂ with scope := acc₂.scope.push s }, n)
      | 8 => do let (pk, n) ← decodeSubmessage buf₂ fn wt cur endPos₂ (decodePublicKeySlice d₂); pure ({ acc₂ with publicKeys := acc₂.publicKeys.push pk }, n)
      | _ => do let n ← skipField d₂ buf₂ fn wt cur endPos₂; pure (acc₂, n)) = .ok (b₂, next₂)) :
    next₁ = next₂ := by
  have hbytes : ∀ {a₁ a₂ n₁ n₂},
      decodeBytes buf₁ cur endPos₁ = .ok (a₁, n₁) →
      decodeBytes buf₂ cur endPos₂ = .ok (a₂, n₂) → n₁ = n₂ := by
    intro a₁ a₂ n₁ n₂ hb1 hb2
    unfold decodeBytes at hb1 hb2; simp only [Bind.bind, Except.bind] at hb1 hb2
    cases hv : decodeVarint buf₁ cur with
    | error _ => rw [hv] at hb1; cases hb1
    | ok p =>
        rw [hv] at hb1; rw [decodeVarint_prefix hle hagree cur p.1 p.2 hv] at hb2
        dsimp only at hb1 hb2
        split at hb1
        · split at hb2
          · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb1 hb2; omega
          · cases hb2
        · cases hb1
  have hstr : ∀ {f : UInt32} {s₁ s₂ n₁ n₂},
      decodeStringField buf₁ f wt cur endPos₁ = .ok (s₁, n₁) →
      decodeStringField buf₂ f wt cur endPos₂ = .ok (s₂, n₂) → n₁ = n₂ := by
    intro f s₁ s₂ n₁ n₂ hs1 hs2
    unfold decodeStringField expectWireType decodeString at hs1 hs2
    cases hwt : (WireType.lengthDelimited == wt) with
    | false => simp [hwt, Bind.bind, Except.bind] at hs1
    | true =>
        simp only [hwt, ↓reduceIte, Bind.bind, Except.bind] at hs1 hs2
        cases hb1 : decodeBytes buf₁ cur endPos₁ with
        | error _ => rw [hb1] at hs1; cases hs1
        | ok p1 =>
            cases hb2 : decodeBytes buf₂ cur endPos₂ with
            | error _ => rw [hb2] at hs2; cases hs2
            | ok p2 =>
                rw [hb1] at hs1; rw [hb2] at hs2
                cases hutf1 : String.fromUTF8? p1.1 <;>
                  simp [hutf1, throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at hs1
                cases hutf2 : String.fromUTF8? p2.1 <;>
                  simp [hutf2, throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at hs2
                have := hbytes hb1 hb2
                rw [← hs1.2, ← hs2.2, this]
  have hsub : ∀ {α : Type} {f : UInt32} {dec₁ dec₂ : ByteArray → Nat → Nat → Except DecodeError α} {v₁ v₂ n₁ n₂},
      decodeSubmessage buf₁ f wt cur endPos₁ dec₁ = .ok (v₁, n₁) →
      decodeSubmessage buf₂ f wt cur endPos₂ dec₂ = .ok (v₂, n₂) → n₁ = n₂ := by
    intro α f dec₁ dec₂ v₁ v₂ n₁ n₂ hs1 hs2
    unfold decodeSubmessage expectWireType at hs1 hs2
    cases hwt : (WireType.lengthDelimited == wt) with
    | false => simp [hwt, Bind.bind, Except.bind] at hs1
    | true =>
        simp only [hwt, ↓reduceIte, Bind.bind, Except.bind] at hs1 hs2
        cases hv : decodeVarint buf₁ cur with
        | error _ => rw [hv] at hs1; cases hs1
        | ok p =>
            rw [hv] at hs1; rw [decodeVarint_prefix hle hagree cur p.1 p.2 hv] at hs2
            dsimp only at hs1 hs2
            split at hs1
            · split at hs2
              · cases hd1 : dec₁ buf₁ p.2 (p.2 + p.1.toNat) <;>
                  simp [hd1, Pure.pure, Except.pure] at hs1
                cases hd2 : dec₂ buf₂ p.2 (p.2 + p.1.toNat) <;>
                  simp [hd2, Pure.pure, Except.pure] at hs2
                rw [← hs1.2, ← hs2.2]
              · cases hs2
            · cases hs1
  split at h1
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : decodeStringField buf₁ 1 wt cur endPos₁ with
    | error _ => rw [hs1] at h1; cases h1
    | ok p1 =>
        cases hs2 : decodeStringField buf₂ 1 wt cur endPos₂ with
        | error _ => rw [hs2] at h2; cases h2
        | ok p2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            have := hstr hs1 hs2; omega
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : decodeStringField buf₁ 2 wt cur endPos₁ with
    | error _ => rw [hs1] at h1; cases h1
    | ok p1 =>
        cases hs2 : decodeStringField buf₂ 2 wt cur endPos₂ with
        | error _ => rw [hs2] at h2; cases h2
        | ok p2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            have := hstr hs1 hs2; omega
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : decodeUInt32Field buf₁ 3 wt cur endPos₁ with
    | error _ => rw [hs1] at h1; cases h1
    | ok p1 =>
        cases hs2 : decodeUInt32Field buf₂ 3 wt cur endPos₂ with
        | error _ => rw [hs2] at h2; cases h2
        | ok p2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            unfold decodeUInt32Field expectWireType decodeUInt32 at hs1 hs2
            cases hwt : (WireType.varint == wt) with
            | false => simp [hwt, Bind.bind, Except.bind] at hs1
            | true =>
                simp only [hwt, ↓reduceIte, Bind.bind, Except.bind] at hs1 hs2
                cases hv : decodeVarint buf₁ cur with
                | error _ => rw [hv] at hs1; cases hs1
                | ok q =>
                    rw [hv] at hs1; rw [decodeVarint_prefix hle hagree cur q.1 q.2 hv] at hs2
                    dsimp only at hs1 hs2
                    split at hs1
                    · cases hs1
                    · rename_i hle1
                      simp only [hle1] at hs2
                      simp only [Pure.pure, Except.pure] at hs1 hs2
                      split at hs1
                      · cases hs1
                      · split at hs2
                        · cases hs2
                        · have hp1 := congrArg Prod.snd (Except.ok.inj hs1)
                          have hp2 := congrArg Prod.snd (Except.ok.inj hs2)
                          omega
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : decodeSubmessage buf₁ 4 wt cur endPos₁ (decodeFactSlice d₁) with
    | error _ => rw [hs1] at h1; cases h1
    | ok p1 =>
        cases hs2 : decodeSubmessage buf₂ 4 wt cur endPos₂ (decodeFactSlice d₂) with
        | error _ => rw [hs2] at h2; cases h2
        | ok p2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            have := hsub hs1 hs2; omega
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : decodeSubmessage buf₁ 5 wt cur endPos₁ (decodeRuleSlice d₁) with
    | error _ => rw [hs1] at h1; cases h1
    | ok p1 =>
        cases hs2 : decodeSubmessage buf₂ 5 wt cur endPos₂ (decodeRuleSlice d₂) with
        | error _ => rw [hs2] at h2; cases h2
        | ok p2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            have := hsub hs1 hs2; omega
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : decodeSubmessage buf₁ 6 wt cur endPos₁ (decodeCheckSlice d₁) with
    | error _ => rw [hs1] at h1; cases h1
    | ok p1 =>
        cases hs2 : decodeSubmessage buf₂ 6 wt cur endPos₂ (decodeCheckSlice d₂) with
        | error _ => rw [hs2] at h2; cases h2
        | ok p2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            have := hsub hs1 hs2; omega
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : decodeSubmessage buf₁ 7 wt cur endPos₁ (decodeScopeSlice d₁) with
    | error _ => rw [hs1] at h1; cases h1
    | ok p1 =>
        cases hs2 : decodeSubmessage buf₂ 7 wt cur endPos₂ (decodeScopeSlice d₂) with
        | error _ => rw [hs2] at h2; cases h2
        | ok p2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            have := hsub hs1 hs2; omega
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : decodeSubmessage buf₁ 8 wt cur endPos₁ (decodePublicKeySlice d₁) with
    | error _ => rw [hs1] at h1; cases h1
    | ok p1 =>
        cases hs2 : decodeSubmessage buf₂ 8 wt cur endPos₂ (decodePublicKeySlice d₂) with
        | error _ => rw [hs2] at h2; cases h2
        | ok p2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            have := hsub hs1 hs2; omega
  · simp only [Bind.bind, Except.bind] at h1 h2
    cases hs1 : skipField d₁ buf₁ fn wt cur endPos₁ with
    | error _ => rw [hs1] at h1; cases h1
    | ok n1 =>
        cases hs2 : skipField d₂ buf₂ fn wt cur endPos₂ with
        | error _ => rw [hs2] at h2; cases h2
        | ok n2 =>
            rw [hs1] at h1; rw [hs2] at h2
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1 h2
            have h12 := skipField_prefix hle hagree d₁ fn wt cur endPos₁ endPos₂ n1 hend hs1
            have := skipField_depth_indep buf₂ d₁ d₂ fn wt cur endPos₂ n1 n2 h12 hs2
            omega

/-- No valid Protobuf `Block` encoding `d₂` can extend another valid Protobuf `Block` encoding `d₁`
    with a leading `0` byte (`d₁ ++ 0 :: rest`), because the decoder reaches offset `d₁.size` and
    rejects wire tag `0x00` with `.invalidFieldNumber`. -/
theorem decodeBlock_not_append_zero (d₁ d₂ : ByteArray) (lim₁ lim₂ : DecodeLimits) (b₁ b₂ : Block)
    (h₁ : decodeBlock d₁ lim₁ = .ok b₁)
    (h₂ : decodeBlock d₂ lim₂ = .ok b₂)
    (rest : List UInt8) :
    d₂.data.toList ≠ d₁.data.toList ++ 0 :: rest := by
  intro heq
  have hlt : d₁.size < d₂.size := by
    have := congrArg List.length heq
    show d₁.data.toList.length < d₂.data.toList.length
    simp only [List.length_append, List.length_cons] at this; omega
  have hle : d₁.size ≤ d₂.size := Nat.le_of_lt hlt
  have hagree : ∀ i (hi : i < d₁.size), d₂[i]'(Nat.lt_of_lt_of_le hi hle) = d₁[i]'hi := by
    intro i hi
    have hget := congrArg (·[i]?) heq
    have hl : d₂.data.toList[i]? = some (d₂[i]'(Nat.lt_of_lt_of_le hi hle)) :=
      List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hle)
    have hr : (d₁.data.toList ++ 0 :: rest)[i]? = some (d₁[i]'hi) := by
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]; rfl
    rw [hl, hr] at hget; exact Option.some.inj hget
  have hzero : d₂[d₁.size]'hlt = 0 := by
    have hget := congrArg (·[d₁.size]?) heq
    have hl : d₂.data.toList[d₁.size]? = some (d₂[d₁.size]'hlt) := List.getElem?_eq_getElem hlt
    have hlen1 : d₁.data.toList.length = d₁.size := rfl
    have hr : (d₁.data.toList ++ 0 :: rest)[d₁.size]? = some 0 := by
      rw [← hlen1, List.getElem?_append_right (Nat.le_refl _)]; simp
    rw [hl, hr] at hget; exact Option.some.inj hget
  unfold decodeBlock decodeTopLevel at h₁ h₂
  split at h₁
  · cases h₁
  · split at h₂
    · cases h₂
    · unfold decodeBlockSlice at h₁ h₂
      cases hd1 : lim₁.maxDepth with
      | zero => rw [hd1] at h₁; cases h₁
      | succ dep1 =>
          cases hd2 : lim₂.maxDepth with
          | zero => rw [hd2] at h₂; cases h₂
          | succ dep2 =>
              rw [hd1] at h₁; rw [hd2] at h₂
              unfold decodeFields at h₁ h₂
              suffices hloop : ∀ (f₁ f₂ cur : Nat) (acc₁ acc₂ : Block),
                  decodeFieldsLoop d₁ d₁.size _ f₁ cur acc₁ = .ok b₁ →
                  decodeFieldsLoop d₂ d₂.size _ f₂ cur acc₂ = .ok b₂ → False from
                hloop (d₁.size - 0) (d₂.size - 0) 0 {} {} h₁ h₂
              intro f₁
              induction f₁ with
              | zero =>
                  intro f₂ cur acc₁ acc₂ hl1 hl2
                  unfold decodeFieldsLoop at hl1
                  by_cases hge : cur ≥ d₁.size
                  · simp only [hge, ↓reduceIte] at hl1
                    split at hl1
                    · rename_i heqc; simp only [beq_iff_eq] at heqc; subst heqc
                      unfold decodeFieldsLoop at hl2
                      have hng2 : ¬ (d₁.size ≥ d₂.size) := by omega
                      simp only [hng2, ↓reduceIte] at hl2
                      cases f₂ with
                      | zero => cases hl2
                      | succ f₂' =>
                          dsimp only at hl2
                          rw [decodeTag_zero_byte hlt hzero] at hl2; cases hl2
                    · cases hl1
                  · simp [hge] at hl1
              | succ f₁' ih =>
                  intro f₂ cur acc₁ acc₂ hl1 hl2
                  unfold decodeFieldsLoop at hl1
                  by_cases hge : cur ≥ d₁.size
                  · simp only [hge, ↓reduceIte] at hl1
                    split at hl1
                    · rename_i heqc; simp only [beq_iff_eq] at heqc; subst heqc
                      unfold decodeFieldsLoop at hl2
                      have hng2 : ¬ (d₁.size ≥ d₂.size) := by omega
                      simp only [hng2, ↓reduceIte] at hl2
                      cases f₂ with
                      | zero => cases hl2
                      | succ f₂' =>
                          dsimp only at hl2
                          rw [decodeTag_zero_byte hlt hzero] at hl2; cases hl2
                    · cases hl1
                  · simp only [hge, ↓reduceIte] at hl1
                    unfold decodeFieldsLoop at hl2
                    have hng2 : ¬ (cur ≥ d₂.size) := by omega
                    simp only [hng2, ↓reduceIte] at hl2
                    cases f₂ with
                    | zero => cases hl2
                    | succ f₂' =>
                        dsimp only at hl1 hl2
                        cases ht : decodeTag d₁ cur with
                        | error _ => rw [ht] at hl1; cases hl1
                        | ok t =>
                            rcases t with ⟨fn, wt, afterTag⟩
                            rw [ht] at hl1
                            rw [decodeTag_prefix hle hagree cur fn wt afterTag ht] at hl2
                            by_cases hat : afterTag > d₁.size
                            · simp [hat] at hl1
                            · have hat2 : ¬ (afterTag > d₂.size) := by omega
                              simp only [hat, ↓reduceIte] at hl1
                              simp only [hat2, ↓reduceIte] at hl2
                              split at hl1
                              · cases hl1
                              · rename_i acc1' next1 hs1
                                split at hl2
                                · cases hl2
                                · rename_i acc2' next2 hs2
                                  have hnx := decodeBlockStep_nextPos hle hagree dep1 dep2 d₁.size d₂.size hle
                                    acc₁ acc₂ fn wt afterTag acc1' acc2' next1 next2 hs1 hs2
                                  subst hnx
                                  by_cases hbad1 : (next1 ≤ cur || next1 > d₁.size) = true
                                  · simp [hbad1] at hl1
                                  · have hbad2 : ¬ ((next1 ≤ cur || next1 > d₂.size) = true) := by
                                      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad1 ⊢; omega
                                    simp only [hbad1] at hl1
                                    simp only [hbad2] at hl2
                                    exact ih f₂' next1 acc1' acc2' hl1 hl2

end BiscuitProofs.Format
