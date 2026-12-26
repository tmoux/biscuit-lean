import BiscuitProofs.Format.WirePrimitives
import BiscuitProofs.Format.MessageRoundtrip

/-! Full Proto2 round-trip and injectivity proofs for Biscuit Datalog AST types,
`Block`, `AuthorizerPolicies`, `ThirdPartyBlockRequest`, and `AuthorizerSnapshot`. -/

namespace BiscuitProofs.Format

open Biscuit.Crypto
open Biscuit.Datalog
open Biscuit.Format.Protobuf

/-! ### 1. List-Encoding Bridges & Small Wire-Size Helpers -/

private theorem encodeTermList_eq_foldl (fn : UInt32) (ts : List Term) :
    encodeTermList fn ts =
      ts.foldl (fun acc t => acc ++ fieldMessage fn (encodeTerm t)) ByteArray.empty := by
  have aux : ∀ (base : ByteArray) (xs : List Term),
      base ++ encodeTermList fn xs =
        xs.foldl (fun acc t => acc ++ fieldMessage fn (encodeTerm t)) base := by
    intro base xs
    induction xs generalizing base with
    | nil => simp [encodeTermList]
    | cons x xs ih =>
        simp only [encodeTermList, List.foldl_cons]
        rw [← ByteArray.append_assoc, ih]
  simpa using aux ByteArray.empty ts

private theorem encodeMapEntryList_eq_foldl (es : List (MapKey × Term)) :
    encodeMapEntryList es =
      es.foldl (fun acc kv =>
        acc ++ fieldMessage 1 (fieldMessage 1 (encodeMapKey kv.1) ++ fieldMessage 2 (encodeTerm kv.2)))
        ByteArray.empty := by
  have aux : ∀ (base : ByteArray) (xs : List (MapKey × Term)),
      base ++ encodeMapEntryList xs =
        xs.foldl (fun acc kv =>
          acc ++ fieldMessage 1 (fieldMessage 1 (encodeMapKey kv.1) ++ fieldMessage 2 (encodeTerm kv.2)))
          base := by
    intro base xs
    induction xs generalizing base with
    | nil => simp [encodeMapEntryList]
    | cons kv xs ih =>
        rcases kv with ⟨k, v⟩
        simp only [encodeMapEntryList, List.foldl_cons]
        rw [← ByteArray.append_assoc, ih]
  simpa using aux ByteArray.empty es

private theorem encodeOpList_eq_foldl (fn : UInt32) (os : List Op) :
    encodeOpList fn os =
      os.foldl (fun acc o => acc ++ fieldMessage fn (encodeOp o)) ByteArray.empty := by
  have aux : ∀ (base : ByteArray) (xs : List Op),
      base ++ encodeOpList fn xs =
        xs.foldl (fun acc o => acc ++ fieldMessage fn (encodeOp o)) base := by
    intro base xs
    induction xs generalizing base with
    | nil => simp [encodeOpList]
    | cons x xs ih =>
        simp only [encodeOpList, List.foldl_cons]
        rw [← ByteArray.append_assoc, ih]
  simpa using aux ByteArray.empty os

private theorem encodeMapKey_size_lt (k : MapKey) : (encodeMapKey k).size < UInt64.size := by
  cases k with
  | integer v =>
      have := fieldInt64_size_le 1 v
      exact Nat.lt_of_le_of_lt this (by decide)
  | string sym =>
      have := fieldVarint_size_le 2 sym
      exact Nat.lt_of_le_of_lt this (by decide)

private theorem encodeScope_size_lt (s : Scope) : (encodeScope s).size < UInt64.size := by
  cases s with
  | authority => exact Nat.lt_of_le_of_lt (fieldVarint_size_le 1 0) (by decide)
  | previous => exact Nat.lt_of_le_of_lt (fieldVarint_size_le 1 1) (by decide)
  | publicKey idx => exact Nat.lt_of_le_of_lt (fieldInt64_size_le 2 idx) (by decide)

private theorem encodeOpUnary_size_lt (u : OpUnary) : (encodeOpUnary u).size < UInt64.size := by
  unfold encodeOpUnary
  cases u with
  | ffi name =>
      have h1 := fieldVarint_size_le 1 (opUnaryKindToUInt64 (.ffi name))
      have h2 := fieldVarint_size_le 2 name
      simp only [ByteArray.size_append]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) (by decide)
  | _ => exact Nat.lt_of_le_of_lt (fieldVarint_size_le 1 _) (by decide)

private theorem encodeOpBinary_size_lt (b : OpBinary) : (encodeOpBinary b).size < UInt64.size := by
  unfold encodeOpBinary
  cases b with
  | ffi name =>
      have h1 := fieldVarint_size_le 1 (opBinaryKindToUInt64 (.ffi name))
      have h2 := fieldVarint_size_le 2 name
      simp only [ByteArray.size_append]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) (by decide)
  | _ => exact Nat.lt_of_le_of_lt (fieldVarint_size_le 1 _) (by decide)

private theorem encodeRunLimits_size_lt (l : RunLimits) : (encodeRunLimits l).size < UInt64.size := by
  unfold encodeRunLimits
  have h1 := fieldVarint_size_le 1 l.maxFacts
  have h2 := fieldVarint_size_le 2 l.maxIterations
  have h3 := fieldVarint_size_le 3 l.maxTimeMs
  cases l.maxSteps with
  | none =>
      simp only [ByteArray.size_append]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add h1 h2) h3) (by decide)
  | some s =>
      have h4 := fieldVarint_size_le 4 s
      simp only [ByteArray.size_append]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) (by decide)

private theorem encodeOrigin_size_lt (o : Origin) : (encodeOrigin o).size < UInt64.size := by
  cases o with
  | authorizer =>
      have : (encodeOrigin .authorizer).size = (fieldMessage 1 encodeEmpty).size := rfl
      rw [this]; decide
  | block id =>
      by_cases h : id < UInt32.size
      · simp only [encodeOrigin, h, ↓reduceIte]
        exact Nat.lt_of_le_of_lt (fieldUInt32_size_le 2 id.toUInt32) (by decide)
      · simp only [encodeOrigin, h, ↓reduceIte]
        exact Nat.lt_of_le_of_lt (fieldVarint_size_le 2 (UInt64.ofNat UInt32.size)) (by decide)

private theorem size_le_encodePublicKey (pk : PublicKey) : pk.bytes.size ≤ (encodePublicKey pk).size := by
  unfold encodePublicKey
  simp only [ByteArray.size_append]
  have := size_le_fieldBytes 2 pk.bytes
  omega

private theorem size_lt_of_foldl_msg {β : Type} (fn : UInt32) (enc : β → ByteArray)
    (base : ByteArray) (xs : List β) {x : β} (hx : x ∈ xs)
    (hsz : (xs.foldl (fun acc y => acc ++ fieldMessage fn (enc y)) base).size < UInt64.size) :
    (enc x).size < UInt64.size := by
  have h1 := size_le_fieldMessage fn (enc x)
  have h2 := foldl_append_mem_size_le (fun y => fieldMessage fn (enc y)) base xs hx
  omega

private theorem size_lt_of_foldl_str (fn : UInt32) (base : ByteArray) (xs : List String)
    {s : String} (hs : s ∈ xs)
    (hsz : (xs.foldl (fun acc y => acc ++ fieldString fn y) base).size < UInt64.size) :
    s.toUTF8.size < UInt64.size := by
  have h1 := size_le_fieldString fn s
  have h2 := foldl_append_mem_size_le (fun y => fieldString fn y) base xs hs
  omega

private theorem exists_depth_forall {β : Type} (P : Nat → β → Prop)
    (hmono : ∀ {d₁ d₂ x}, d₁ ≤ d₂ → P d₁ x → P d₂ x)
    (hex : ∀ x, ∃ d, P d x) :
    ∀ (xs : List β), ∃ d, ∀ x ∈ xs, P d x
  | [] => ⟨0, by simp⟩
  | x :: xs => by
      obtain ⟨dx, hx⟩ := hex x
      obtain ⟨dxs, hxs⟩ := exists_depth_forall P hmono hex xs
      refine ⟨max dx dxs, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hm
      · exact hmono (Nat.le_max_left _ _) hx
      · exact hmono (Nat.le_max_right _ _) (hxs y hm)

private theorem foldl_field_push {α β : Type} (get : α → Array β) (set : α → Array β → α)
    (hget : ∀ a arr, get (set a arr) = arr)
    (hset : ∀ a arr₁ arr₂, set (set a arr₁) arr₂ = set a arr₂)
    (hself : ∀ a, set a (get a) = a)
    (st : α) (xs : List β) :
    xs.foldl (fun a x => set a ((get a).push x)) st = set st (get st ++ xs.toArray) := by
  induction xs generalizing st with
  | nil => simp [hself]
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (set st ((get st).push x)), hget, hset]
      congr 1
      exact Array.ext' (by simp)

/-! ### 2. Depth & Wire-Size `Fits` Predicates -/

def TermDepthFits : Nat → Term → Prop
  | 0, _ => False
  | _, .variable _ => True
  | _, .integer _ => True
  | _, .string _ => True
  | _, .date _ => True
  | _, .bytes _ => True
  | _, .bool _ => True
  | _, .null => True
  | d' + 1, .set elems => ∀ t ∈ elems.toList, TermDepthFits d' t
  | d' + 1, .array elems => ∀ t ∈ elems.toList, TermDepthFits d' t
  | d' + 1, .map entries => ∀ kv ∈ entries.toList, TermDepthFits d' kv.2

theorem TermDepthFits.mono {d₁ d₂ : Nat} {t : Term} (hle : d₁ ≤ d₂) (h : TermDepthFits d₁ t) :
    TermDepthFits d₂ t := by
  induction d₁ generalizing d₂ t with
  | zero => exact False.elim h
  | succ d₁' ih =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
          cases t with
          | set elems => exact fun x hx => ih (by omega) (h x hx)
          | array elems => exact fun x hx => ih (by omega) (h x hx)
          | map entries => exact fun kv hkv => ih (by omega) (h kv hkv)
          | _ => trivial

def TermFits (depth : Nat) (t : Term) : Prop :=
  TermDepthFits depth t ∧ (encodeTerm t).size < UInt64.size

theorem TermFits.mono {d₁ d₂ : Nat} {t : Term} (hle : d₁ ≤ d₂) (h : TermFits d₁ t) :
    TermFits d₂ t := ⟨h.1.mono hle, h.2⟩

def PredicateDepthFits : Nat → Predicate → Prop
  | 0, _ => False
  | d' + 1, p => ∀ t ∈ p.terms.toList, TermDepthFits d' t

theorem PredicateDepthFits.mono {d₁ d₂ : Nat} {p : Predicate}
    (hle : d₁ ≤ d₂) (h : PredicateDepthFits d₁ p) : PredicateDepthFits d₂ p := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' => exact fun t ht => (h t ht).mono (by omega)

def PredicateFits (depth : Nat) (p : Predicate) : Prop :=
  PredicateDepthFits depth p ∧ (encodePredicate p).size < UInt64.size

theorem PredicateFits.mono {d₁ d₂ : Nat} {p : Predicate}
    (hle : d₁ ≤ d₂) (h : PredicateFits d₁ p) : PredicateFits d₂ p := ⟨h.1.mono hle, h.2⟩

def FactDepthFits : Nat → Fact → Prop
  | 0, _ => False
  | d' + 1, f => PredicateDepthFits d' f.predicate

theorem FactDepthFits.mono {d₁ d₂ : Nat} {f : Fact}
    (hle : d₁ ≤ d₂) (h : FactDepthFits d₁ f) : FactDepthFits d₂ f := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' => exact PredicateDepthFits.mono (by omega) h

def FactFits (depth : Nat) (f : Fact) : Prop :=
  FactDepthFits depth f ∧ (encodeFact f).size < UInt64.size

theorem FactFits.mono {d₁ d₂ : Nat} {f : Fact}
    (hle : d₁ ≤ d₂) (h : FactFits d₁ f) : FactFits d₂ f := ⟨h.1.mono hle, h.2⟩

def OpDepthFits : Nat → Op → Prop
  | 0, _ => False
  | d' + 1, .value t => TermDepthFits d' t
  | _, .unary _ => True
  | _, .binary _ => True
  | d' + 1, .closure _ ops => ∀ o ∈ ops.toList, OpDepthFits d' o

theorem OpDepthFits.mono {d₁ d₂ : Nat} {o : Op} (hle : d₁ ≤ d₂) (h : OpDepthFits d₁ o) :
    OpDepthFits d₂ o := by
  induction d₁ generalizing d₂ o with
  | zero => exact False.elim h
  | succ d₁' ih =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
          cases o with
          | value t => exact TermDepthFits.mono (by omega) h
          | unary _ => trivial
          | binary _ => trivial
          | closure _ ops => exact fun op hop => ih (by omega) (h op hop)

def OpFits (depth : Nat) (o : Op) : Prop :=
  OpDepthFits depth o ∧ (encodeOp o).size < UInt64.size

theorem OpFits.mono {d₁ d₂ : Nat} {o : Op} (hle : d₁ ≤ d₂) (h : OpFits d₁ o) :
    OpFits d₂ o := ⟨h.1.mono hle, h.2⟩

def ExpressionDepthFits : Nat → Expression → Prop
  | 0, _ => False
  | d' + 1, e => ∀ o ∈ e.ops.toList, OpDepthFits d' o

theorem ExpressionDepthFits.mono {d₁ d₂ : Nat} {e : Expression}
    (hle : d₁ ≤ d₂) (h : ExpressionDepthFits d₁ e) : ExpressionDepthFits d₂ e := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' => exact fun o ho => (h o ho).mono (by omega)

def ExpressionFits (depth : Nat) (e : Expression) : Prop :=
  ExpressionDepthFits depth e ∧ (encodeExpression e).size < UInt64.size

theorem ExpressionFits.mono {d₁ d₂ : Nat} {e : Expression}
    (hle : d₁ ≤ d₂) (h : ExpressionFits d₁ e) : ExpressionFits d₂ e := ⟨h.1.mono hle, h.2⟩

def RuleDepthFits : Nat → Rule → Prop
  | 0, _ => False
  | d' + 1, r =>
      PredicateDepthFits d' r.head ∧
      (∀ p ∈ r.body.toList, PredicateDepthFits d' p) ∧
      (∀ e ∈ r.expressions.toList, ExpressionDepthFits d' e)

theorem RuleDepthFits.mono {d₁ d₂ : Nat} {r : Rule}
    (hle : d₁ ≤ d₂) (h : RuleDepthFits d₁ r) : RuleDepthFits d₂ r := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
          exact ⟨h.1.mono (by omega),
            fun p hp => (h.2.1 p hp).mono (by omega),
            fun e he => (h.2.2 e he).mono (by omega)⟩

def RuleFits (depth : Nat) (r : Rule) : Prop :=
  RuleDepthFits depth r ∧ (encodeRule r).size < UInt64.size

theorem RuleFits.mono {d₁ d₂ : Nat} {r : Rule}
    (hle : d₁ ≤ d₂) (h : RuleFits d₁ r) : RuleFits d₂ r := ⟨h.1.mono hle, h.2⟩

def CheckDepthFits : Nat → Check → Prop
  | 0, _ => False
  | d' + 1, c => ∀ q ∈ c.queries.toList, RuleDepthFits d' q

theorem CheckDepthFits.mono {d₁ d₂ : Nat} {c : Check}
    (hle : d₁ ≤ d₂) (h : CheckDepthFits d₁ c) : CheckDepthFits d₂ c := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' => exact fun q hq => (h q hq).mono (by omega)

def CheckFits (depth : Nat) (c : Check) : Prop :=
  CheckDepthFits depth c ∧ (encodeCheck c).size < UInt64.size

theorem CheckFits.mono {d₁ d₂ : Nat} {c : Check}
    (hle : d₁ ≤ d₂) (h : CheckFits d₁ c) : CheckFits d₂ c := ⟨h.1.mono hle, h.2⟩

def PolicyDepthFits : Nat → Policy → Prop
  | 0, _ => False
  | d' + 1, p => ∀ q ∈ p.queries.toList, RuleDepthFits d' q

theorem PolicyDepthFits.mono {d₁ d₂ : Nat} {p : Policy}
    (hle : d₁ ≤ d₂) (h : PolicyDepthFits d₁ p) : PolicyDepthFits d₂ p := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' => exact fun q hq => (h q hq).mono (by omega)

def PolicyFits (depth : Nat) (p : Policy) : Prop :=
  PolicyDepthFits depth p ∧ (encodePolicy p).size < UInt64.size

theorem PolicyFits.mono {d₁ d₂ : Nat} {p : Policy}
    (hle : d₁ ≤ d₂) (h : PolicyFits d₁ p) : PolicyFits d₂ p := ⟨h.1.mono hle, h.2⟩

def BlockDepthFits : Nat → Block → Prop
  | 0, _ => False
  | d' + 1, b =>
      (∀ f ∈ b.facts.toList, FactDepthFits d' f) ∧
      (∀ r ∈ b.rules.toList, RuleDepthFits d' r) ∧
      (∀ c ∈ b.checks.toList, CheckDepthFits d' c)

theorem BlockDepthFits.mono {d₁ d₂ : Nat} {b : Block}
    (hle : d₁ ≤ d₂) (h : BlockDepthFits d₁ b) : BlockDepthFits d₂ b := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
          exact ⟨fun f hf => (h.1 f hf).mono (by omega),
            fun r hr => (h.2.1 r hr).mono (by omega),
            fun c hc => (h.2.2 c hc).mono (by omega)⟩

def BlockFits (depth : Nat) (b : Block) : Prop :=
  BlockDepthFits depth b ∧ (encodeBlock b).size < UInt64.size

theorem BlockFits.mono {d₁ d₂ : Nat} {b : Block}
    (hle : d₁ ≤ d₂) (h : BlockFits d₁ b) : BlockFits d₂ b := ⟨h.1.mono hle, h.2⟩

def AuthorizerPoliciesDepthFits : Nat → AuthorizerPolicies → Prop
  | 0, _ => False
  | d' + 1, ap =>
      (∀ f ∈ ap.facts.toList, FactDepthFits d' f) ∧
      (∀ r ∈ ap.rules.toList, RuleDepthFits d' r) ∧
      (∀ c ∈ ap.checks.toList, CheckDepthFits d' c) ∧
      (∀ p ∈ ap.policies.toList, PolicyDepthFits d' p)

theorem AuthorizerPoliciesDepthFits.mono {d₁ d₂ : Nat} {ap : AuthorizerPolicies}
    (hle : d₁ ≤ d₂) (h : AuthorizerPoliciesDepthFits d₁ ap) :
    AuthorizerPoliciesDepthFits d₂ ap := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
          exact ⟨fun f hf => (h.1 f hf).mono (by omega),
            fun r hr => (h.2.1 r hr).mono (by omega),
            fun c hc => (h.2.2.1 c hc).mono (by omega),
            fun p hp => (h.2.2.2 p hp).mono (by omega)⟩

def AuthorizerPoliciesFits (depth : Nat) (ap : AuthorizerPolicies) : Prop :=
  AuthorizerPoliciesDepthFits depth ap ∧ (encodeAuthorizerPolicies ap).size < UInt64.size

theorem AuthorizerPoliciesFits.mono {d₁ d₂ : Nat} {ap : AuthorizerPolicies}
    (hle : d₁ ≤ d₂) (h : AuthorizerPoliciesFits d₁ ap) :
    AuthorizerPoliciesFits d₂ ap := ⟨h.1.mono hle, h.2⟩

def ThirdPartyBlockRequestFits (depth : Nat) (req : ThirdPartyBlockRequest) : Prop :=
  1 ≤ depth ∧ (encodeThirdPartyBlockRequest req).size < UInt64.size

theorem ThirdPartyBlockRequestFits.mono {d₁ d₂ : Nat} {req : ThirdPartyBlockRequest}
    (hle : d₁ ≤ d₂) (h : ThirdPartyBlockRequestFits d₁ req) :
    ThirdPartyBlockRequestFits d₂ req := ⟨Nat.le_trans h.1 hle, h.2⟩

def GeneratedFactsDepthFits : Nat → GeneratedFacts → Prop
  | 0, _ => False
  | d' + 1, gf =>
      (∀ o ∈ gf.origins.toList, 1 ≤ d' ∧ o.fitsUInt32 = true) ∧
      (∀ f ∈ gf.facts.toList, FactDepthFits d' f)

theorem GeneratedFactsDepthFits.mono {d₁ d₂ : Nat} {gf : GeneratedFacts}
    (hle : d₁ ≤ d₂) (h : GeneratedFactsDepthFits d₁ gf) :
    GeneratedFactsDepthFits d₂ gf := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
          exact ⟨fun o ho => ⟨by have := (h.1 o ho).1; omega, (h.1 o ho).2⟩,
            fun f hf => (h.2 f hf).mono (by omega)⟩

def GeneratedFactsFits (depth : Nat) (gf : GeneratedFacts) : Prop :=
  GeneratedFactsDepthFits depth gf ∧ (encodeGeneratedFacts gf).size < UInt64.size

theorem GeneratedFactsFits.mono {d₁ d₂ : Nat} {gf : GeneratedFacts}
    (hle : d₁ ≤ d₂) (h : GeneratedFactsFits d₁ gf) :
    GeneratedFactsFits d₂ gf := ⟨h.1.mono hle, h.2⟩

def SnapshotBlockDepthFits : Nat → SnapshotBlock → Prop
  | 0, _ => False
  | d' + 1, sb =>
      (∀ f ∈ sb.facts.toList, FactDepthFits d' f) ∧
      (∀ r ∈ sb.rules.toList, RuleDepthFits d' r) ∧
      (∀ c ∈ sb.checks.toList, CheckDepthFits d' c)

theorem SnapshotBlockDepthFits.mono {d₁ d₂ : Nat} {sb : SnapshotBlock}
    (hle : d₁ ≤ d₂) (h : SnapshotBlockDepthFits d₁ sb) :
    SnapshotBlockDepthFits d₂ sb := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
          exact ⟨fun f hf => (h.1 f hf).mono (by omega),
            fun r hr => (h.2.1 r hr).mono (by omega),
            fun c hc => (h.2.2 c hc).mono (by omega)⟩

def SnapshotBlockFits (depth : Nat) (sb : SnapshotBlock) : Prop :=
  SnapshotBlockDepthFits depth sb ∧ (encodeSnapshotBlock sb).size < UInt64.size

theorem SnapshotBlockFits.mono {d₁ d₂ : Nat} {sb : SnapshotBlock}
    (hle : d₁ ≤ d₂) (h : SnapshotBlockFits d₁ sb) :
    SnapshotBlockFits d₂ sb := ⟨h.1.mono hle, h.2⟩

def AuthorizerWorldDepthFits : Nat → AuthorizerWorld → Prop
  | 0, _ => False
  | d' + 1, w =>
      (∀ b ∈ w.blocks.toList, SnapshotBlockDepthFits d' b) ∧
      SnapshotBlockDepthFits d' w.authorizerBlock ∧
      (∀ p ∈ w.authorizerPolicies.toList, PolicyDepthFits d' p) ∧
      (∀ gf ∈ w.generatedFacts.toList, GeneratedFactsDepthFits d' gf)

theorem AuthorizerWorldDepthFits.mono {d₁ d₂ : Nat} {w : AuthorizerWorld}
    (hle : d₁ ≤ d₂) (h : AuthorizerWorldDepthFits d₁ w) :
    AuthorizerWorldDepthFits d₂ w := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
          exact ⟨fun b hb => (h.1 b hb).mono (by omega),
            h.2.1.mono (by omega),
            fun p hp => (h.2.2.1 p hp).mono (by omega),
            fun gf hgf => (h.2.2.2 gf hgf).mono (by omega)⟩

def AuthorizerWorldFits (depth : Nat) (w : AuthorizerWorld) : Prop :=
  AuthorizerWorldDepthFits depth w ∧ (encodeAuthorizerWorld w).size < UInt64.size

theorem AuthorizerWorldFits.mono {d₁ d₂ : Nat} {w : AuthorizerWorld}
    (hle : d₁ ≤ d₂) (h : AuthorizerWorldFits d₁ w) :
    AuthorizerWorldFits d₂ w := ⟨h.1.mono hle, h.2⟩

def AuthorizerSnapshotDepthFits : Nat → AuthorizerSnapshot → Prop
  | 0, _ => False
  | d' + 1, snap => AuthorizerWorldDepthFits d' snap.world

theorem AuthorizerSnapshotDepthFits.mono {d₁ d₂ : Nat} {snap : AuthorizerSnapshot}
    (hle : d₁ ≤ d₂) (h : AuthorizerSnapshotDepthFits d₁ snap) :
    AuthorizerSnapshotDepthFits d₂ snap := by
  cases d₁ with
  | zero => exact False.elim h
  | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' => exact AuthorizerWorldDepthFits.mono (by omega) h

def AuthorizerSnapshotFits (depth : Nat) (snap : AuthorizerSnapshot) : Prop :=
  AuthorizerSnapshotDepthFits depth snap ∧ (encodeAuthorizerSnapshot snap).size < UInt64.size

theorem AuthorizerSnapshotFits.mono {d₁ d₂ : Nat} {snap : AuthorizerSnapshot}
    (hle : d₁ ≤ d₂) (h : AuthorizerSnapshotFits d₁ snap) :
    AuthorizerSnapshotFits d₂ snap := ⟨h.1.mono hle, h.2⟩

/-! ### 3. Depth Existence Lemmas (for quantifier-free injectivity) -/

mutual
  private theorem termDepthFits_exists : (t : Term) → ∃ d, TermDepthFits d t
    | .variable _ => ⟨1, trivial⟩
    | .integer _ => ⟨1, trivial⟩
    | .string _ => ⟨1, trivial⟩
    | .date _ => ⟨1, trivial⟩
    | .bytes _ => ⟨1, trivial⟩
    | .bool _ => ⟨1, trivial⟩
    | .null => ⟨1, trivial⟩
    | .set (.mk elems) =>
        let ⟨d, hd⟩ := termListDepthFits_exists elems
        ⟨d + 1, hd⟩
    | .array (.mk elems) =>
        let ⟨d, hd⟩ := termListDepthFits_exists elems
        ⟨d + 1, hd⟩
    | .map (.mk entries) =>
        let ⟨d, hd⟩ := mapEntryListDepthFits_exists entries
        ⟨d + 1, hd⟩
  termination_by t => sizeOf t

  private theorem termListDepthFits_exists : (ts : List Term) → ∃ d, ∀ t ∈ ts, TermDepthFits d t
    | [] => ⟨0, by simp⟩
    | t :: ts =>
        let ⟨dt, ht⟩ := termDepthFits_exists t
        let ⟨dts, hts⟩ := termListDepthFits_exists ts
        ⟨max dt dts, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm
          · exact ht.mono (Nat.le_max_left _ _)
          · exact (hts y hm).mono (Nat.le_max_right _ _)⟩
  termination_by ts => sizeOf ts

  private theorem mapEntryListDepthFits_exists :
      (es : List (MapKey × Term)) → ∃ d, ∀ kv ∈ es, TermDepthFits d kv.2
    | [] => ⟨0, by simp⟩
    | (_, v) :: es =>
        let ⟨dv, hv⟩ := termDepthFits_exists v
        let ⟨des, hes⟩ := mapEntryListDepthFits_exists es
        ⟨max dv des, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm
          · exact hv.mono (Nat.le_max_left _ _)
          · exact (hes y hm).mono (Nat.le_max_right _ _)⟩
  termination_by es => sizeOf es
end

private theorem predicateDepthFits_exists (p : Predicate) : ∃ d, PredicateDepthFits d p := by
  obtain ⟨d, hd⟩ := exists_depth_forall TermDepthFits TermDepthFits.mono termDepthFits_exists p.terms.toList
  exact ⟨d + 1, hd⟩

private theorem factDepthFits_exists (f : Fact) : ∃ d, FactDepthFits d f := by
  obtain ⟨d, hd⟩ := predicateDepthFits_exists f.predicate
  exact ⟨d + 1, hd⟩

mutual
  private theorem opDepthFits_exists : (o : Op) → ∃ d, OpDepthFits d o
    | .value t =>
        let ⟨d, hd⟩ := termDepthFits_exists t
        ⟨d + 1, hd⟩
    | .unary _ => ⟨1, trivial⟩
    | .binary _ => ⟨1, trivial⟩
    | .closure _ (.mk ops) =>
        let ⟨d, hd⟩ := opListDepthFits_exists ops
        ⟨d + 1, hd⟩
  termination_by o => sizeOf o

  private theorem opListDepthFits_exists : (os : List Op) → ∃ d, ∀ o ∈ os, OpDepthFits d o
    | [] => ⟨0, by simp⟩
    | o :: os =>
        let ⟨do_, ho⟩ := opDepthFits_exists o
        let ⟨dos, hos⟩ := opListDepthFits_exists os
        ⟨max do_ dos, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm
          · exact ho.mono (Nat.le_max_left _ _)
          · exact (hos y hm).mono (Nat.le_max_right _ _)⟩
  termination_by os => sizeOf os
end

private theorem expressionDepthFits_exists (e : Expression) : ∃ d, ExpressionDepthFits d e := by
  obtain ⟨d, hd⟩ := exists_depth_forall OpDepthFits OpDepthFits.mono opDepthFits_exists e.ops.toList
  exact ⟨d + 1, hd⟩

private theorem ruleDepthFits_exists (r : Rule) : ∃ d, RuleDepthFits d r := by
  obtain ⟨d1, h1⟩ := predicateDepthFits_exists r.head
  obtain ⟨d2, h2⟩ := exists_depth_forall PredicateDepthFits PredicateDepthFits.mono predicateDepthFits_exists r.body.toList
  obtain ⟨d3, h3⟩ := exists_depth_forall ExpressionDepthFits ExpressionDepthFits.mono expressionDepthFits_exists r.expressions.toList
  let d := max d1 (max d2 d3)
  exact ⟨d + 1, h1.mono (by omega), fun p hp => (h2 p hp).mono (by omega),
    fun e he => (h3 e he).mono (by omega)⟩

private theorem checkDepthFits_exists (c : Check) : ∃ d, CheckDepthFits d c := by
  obtain ⟨d, hd⟩ := exists_depth_forall RuleDepthFits RuleDepthFits.mono ruleDepthFits_exists c.queries.toList
  exact ⟨d + 1, hd⟩

private theorem policyDepthFits_exists (p : Policy) : ∃ d, PolicyDepthFits d p := by
  obtain ⟨d, hd⟩ := exists_depth_forall RuleDepthFits RuleDepthFits.mono ruleDepthFits_exists p.queries.toList
  exact ⟨d + 1, hd⟩

private theorem blockDepthFits_exists (b : Block) : ∃ d, BlockDepthFits d b := by
  obtain ⟨d1, h1⟩ := exists_depth_forall FactDepthFits FactDepthFits.mono factDepthFits_exists b.facts.toList
  obtain ⟨d2, h2⟩ := exists_depth_forall RuleDepthFits RuleDepthFits.mono ruleDepthFits_exists b.rules.toList
  obtain ⟨d3, h3⟩ := exists_depth_forall CheckDepthFits CheckDepthFits.mono checkDepthFits_exists b.checks.toList
  let d := max d1 (max d2 d3)
  exact ⟨d + 1, fun f hf => (h1 f hf).mono (by omega),
    fun r hr => (h2 r hr).mono (by omega),
    fun c hc => (h3 c hc).mono (by omega)⟩

private theorem generatedFactsDepthFits_exists (gf : GeneratedFacts)
    (ho : ∀ o ∈ gf.origins.toList, o.fitsUInt32 = true) :
    ∃ d, GeneratedFactsDepthFits d gf := by
  obtain ⟨df, hf⟩ := exists_depth_forall FactDepthFits FactDepthFits.mono factDepthFits_exists gf.facts.toList
  let d := max 1 df
  exact ⟨d + 1, fun o hmo => ⟨by omega, ho o hmo⟩, fun f hmf => (hf f hmf).mono (by omega)⟩

private theorem snapshotBlockDepthFits_exists (sb : SnapshotBlock) :
    ∃ d, SnapshotBlockDepthFits d sb := by
  obtain ⟨d1, h1⟩ := exists_depth_forall FactDepthFits FactDepthFits.mono factDepthFits_exists sb.facts.toList
  obtain ⟨d2, h2⟩ := exists_depth_forall RuleDepthFits RuleDepthFits.mono ruleDepthFits_exists sb.rules.toList
  obtain ⟨d3, h3⟩ := exists_depth_forall CheckDepthFits CheckDepthFits.mono checkDepthFits_exists sb.checks.toList
  let d := max d1 (max d2 d3)
  exact ⟨d + 1, fun f hf => (h1 f hf).mono (by omega),
    fun r hr => (h2 r hr).mono (by omega),
    fun c hc => (h3 c hc).mono (by omega)⟩

private theorem authorizerWorldDepthFits_exists (w : AuthorizerWorld)
    (ho : ∀ gf ∈ w.generatedFacts.toList, ∀ o ∈ gf.origins.toList, o.fitsUInt32 = true) :
    ∃ d, AuthorizerWorldDepthFits d w := by
  obtain ⟨d1, h1⟩ := exists_depth_forall SnapshotBlockDepthFits SnapshotBlockDepthFits.mono snapshotBlockDepthFits_exists w.blocks.toList
  obtain ⟨d2, h2⟩ := snapshotBlockDepthFits_exists w.authorizerBlock
  obtain ⟨d3, h3⟩ := exists_depth_forall PolicyDepthFits PolicyDepthFits.mono policyDepthFits_exists w.authorizerPolicies.toList
  have hgf_ex : ∀ gfs : List GeneratedFacts,
      (∀ gf ∈ gfs, ∀ o ∈ gf.origins.toList, o.fitsUInt32 = true) →
      ∃ d, ∀ gf ∈ gfs, GeneratedFactsDepthFits d gf := by
    intro gfs
    induction gfs with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons gf gfs ih =>
        intro ho'
        obtain ⟨d, hd⟩ := generatedFactsDepthFits_exists gf (ho' gf List.mem_cons_self)
        obtain ⟨ds, hds⟩ := ih (fun g hg => ho' g (List.mem_cons_of_mem gf hg))
        refine ⟨max d ds, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hm
        · exact hd.mono (Nat.le_max_left _ _)
        · exact (hds g hm).mono (Nat.le_max_right _ _)
  obtain ⟨d4, h4⟩ := hgf_ex w.generatedFacts.toList ho
  let d := max (max d1 d2) (max d3 d4)
  exact ⟨d + 1,
    fun b hb => (h1 b hb).mono (by omega),
    h2.mono (by omega),
    fun p hp => (h3 p hp).mono (by omega),
    fun gf hgf => (h4 gf hgf).mono (by omega)⟩

/-! ### 4. Core Datalog AST Slice & Top-Level Round-Trips -/

private def termStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (acc : Option Term) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError (Option Term × Nat) :=
  match fn with
  | 1 => do let (v, next) ← decodeUInt32Field buf fn wt cur endPos; pure (some (.variable v), next)
  | 2 => do let (v, next) ← decodeInt64Field buf fn wt cur endPos; pure (some (.integer v), next)
  | 3 => do let (v, next) ← decodeVarintField buf fn wt cur endPos; pure (some (.string v), next)
  | 4 => do let (v, next) ← decodeVarintField buf fn wt cur endPos; pure (some (.date v), next)
  | 5 => do let (bs, next) ← decodeBytesField buf fn wt cur endPos; pure (some (.bytes bs), next)
  | 6 => do let (b, next) ← decodeBoolField buf fn wt cur endPos; pure (some (.bool b), next)
  | 7 => do
      let (elems, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
        decodeFields b s e #[] fun ts tfn twt tcur =>
          if tfn == 1 then do
            let (t, tnext) ← decodeSubmessage b tfn twt tcur e (decodeTermSlice depth')
            pure (ts.push t, tnext)
          else do
            let tnext ← skipField depth' b tfn twt tcur e
            pure (ts, tnext)
      pure (some (.set elems), next)
  | 8 => do
      let ((), next) ← decodeSubmessage buf fn wt cur endPos (decodeEmptySlice depth')
      pure (some .null, next)
  | 9 => do
      let (elems, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
        decodeFields b s e #[] fun ts tfn twt tcur =>
          if tfn == 1 then do
            let (t, tnext) ← decodeSubmessage b tfn twt tcur e (decodeTermSlice depth')
            pure (ts.push t, tnext)
          else do
            let tnext ← skipField depth' b tfn twt tcur e
            pure (ts, tnext)
      pure (some (.array elems), next)
  | 10 => do
      let (entries, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
        decodeFields b s e #[] fun es efn ewt ecur =>
          if efn == 1 then do
            let (entry, enext) ← decodeSubmessage b efn ewt ecur e fun eb es' ee' => do
              let (k?, v?) ← decodeFields eb es' ee' (none, none) fun (mk, mv) kfn kwt kcur =>
                match kfn with
                | 1 => do
                    let (k, knext) ← decodeSubmessage eb kfn kwt kcur ee' (decodeMapKeySlice depth')
                    pure ((some k, mv), knext)
                | 2 => do
                    let (v, vnext) ← decodeSubmessage eb kfn kwt kcur ee' (decodeTermSlice depth')
                    pure ((mk, some v), vnext)
                | _ => do
                    let knext ← skipField depth' eb kfn kwt kcur ee'
                    pure ((mk, mv), knext)
              let key ← requireField "MapEntry" "key" k?
              let val ← requireField "MapEntry" "value" v?
              pure (key, val)
            pure (es.push entry, enext)
          else do
            let enext ← skipField depth' b efn ewt ecur e
            pure (es, enext)
      pure (some (.map entries), next)
  | _ => do
      let next ← skipField depth' buf fn wt cur endPos
      pure (acc, next)

theorem decodeTermSlice_encodeTerm :
    ∀ (depth : Nat) (pre post : ByteArray) (t : Term),
      TermFits depth t →
      decodeTermSlice depth (pre ++ encodeTerm t ++ post) pre.size
        (pre.size + (encodeTerm t).size) = .ok t
  | 0, _, _, _, hfit => False.elim hfit.1
  | depth' + 1, pre, post, t, ⟨hd, hsz⟩ => by
      have hbody : decodeFields (pre ++ encodeTerm t ++ post) pre.size
          (pre.size + (encodeTerm t).size) none
          (termStep depth' (pre ++ encodeTerm t ++ post) (pre.size + (encodeTerm t).size)) = .ok (some t) := by
        cases t with
        | «variable» id =>
            exact (Advances.fieldUInt32 (termStep depth') 1 id (by decide) (by decide)
              none (some (.variable id)) (fun _ x => some (.variable x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | integer v =>
            exact (Advances.fieldInt64 (termStep depth') 2 v (by decide) (by decide)
              none (some (.integer v)) (fun _ x => some (.integer x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | string s =>
            exact (Advances.fieldVarint (termStep depth') 3 s (by decide) (by decide)
              none (some (.string s)) (fun _ x => some (.string x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | date d =>
            exact (Advances.fieldVarint (termStep depth') 4 d (by decide) (by decide)
              none (some (.date d)) (fun _ x => some (.date x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | bytes bs =>
            have hbz : bs.size < UInt64.size := Nat.lt_of_le_of_lt (size_le_fieldBytes 5 bs) hsz
            exact (Advances.fieldBytes (termStep depth') 5 bs (by decide) (by decide) hbz
              none (some (.bytes bs)) (fun _ x => some (.bytes x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | bool b =>
            exact (Advances.fieldBool (termStep depth') 6 b (by decide) (by decide)
              none (some (.bool b)) (fun _ x => some (.bool x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | null =>
            exact (Advances.fieldMessage (termStep depth') 8 encodeEmpty (by decide) (by decide)
              (decodeEmptySlice depth') () (by decide)
              (fun _ _ => by unfold decodeEmptySlice; simp [encodeEmpty, decodeFields_empty])
              none (some .null) (fun _ _ => some .null) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | set elems =>
            have hlz : (encodeTermList 1 elems.toList).size < UInt64.size :=
              Nat.lt_of_le_of_lt (size_le_fieldMessage 7 _) hsz
            have hdecElems : ∀ (pre' post' : ByteArray),
                decodeFields (pre' ++ encodeTermList 1 elems.toList ++ post') pre'.size
                  (pre'.size + (encodeTermList 1 elems.toList).size) #[]
                  (fun ts tfn twt tcur =>
                    if tfn == 1 then do
                      let (x, tnext) ← decodeSubmessage (pre' ++ encodeTermList 1 elems.toList ++ post')
                        tfn twt tcur (pre'.size + (encodeTermList 1 elems.toList).size) (decodeTermSlice depth')
                      pure (ts.push x, tnext)
                    else do
                      let tnext ← skipField depth' (pre' ++ encodeTermList 1 elems.toList ++ post')
                        tfn twt tcur (pre'.size + (encodeTermList 1 elems.toList).size)
                      pure (ts, tnext)) = .ok elems := by
              intro pre' post'
              let elStep : ByteArray → Nat → Array Term → UInt32 → WireType → Nat →
                  Except DecodeError (Array Term × Nat) :=
                fun b e ts tfn twt tcur =>
                  if tfn == 1 then do
                    let (x, tnext) ← decodeSubmessage b tfn twt tcur e (decodeTermSlice depth')
                    pure (ts.push x, tnext)
                  else do
                    let tnext ← skipField depth' b tfn twt tcur e
                    pure (ts, tnext)
              have hrep := decodeFields_repeatedSubmessage elStep 1 (by decide) (by decide)
                encodeTerm (decodeTermSlice depth') Array.push
                (fun _ _ _ _ => by simp [elStep])
                (TermFits depth')
                (fun x p1 p2 hx => ⟨hx.2, decodeTermSlice_encodeTerm depth' p1 p2 x hx⟩)
                elems.toList
                (fun x hx => ⟨hd x hx, size_lt_of_foldl_msg 1 encodeTerm ByteArray.empty elems.toList hx
                  (by rw [← encodeTermList_eq_foldl]; exact hlz)⟩)
                ByteArray.empty #[] #[] (Advances.refl elStep #[])
              have hrun := hrep.run pre' post'
              simp only [foldl_push_toArray, Array.toArray_toList] at hrun
              simpa [encodeTermList_eq_foldl, elStep] using hrun
            exact (Advances.fieldMessage (termStep depth') 7 (encodeTermList 1 elems.toList)
              (by decide) (by decide) _ elems hlz hdecElems
              none (some (.set elems)) (fun _ x => some (.set x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | array elems =>
            have hlz : (encodeTermList 1 elems.toList).size < UInt64.size :=
              Nat.lt_of_le_of_lt (size_le_fieldMessage 9 _) hsz
            have hdecElems : ∀ (pre' post' : ByteArray),
                decodeFields (pre' ++ encodeTermList 1 elems.toList ++ post') pre'.size
                  (pre'.size + (encodeTermList 1 elems.toList).size) #[]
                  (fun ts tfn twt tcur =>
                    if tfn == 1 then do
                      let (x, tnext) ← decodeSubmessage (pre' ++ encodeTermList 1 elems.toList ++ post')
                        tfn twt tcur (pre'.size + (encodeTermList 1 elems.toList).size) (decodeTermSlice depth')
                      pure (ts.push x, tnext)
                    else do
                      let tnext ← skipField depth' (pre' ++ encodeTermList 1 elems.toList ++ post')
                        tfn twt tcur (pre'.size + (encodeTermList 1 elems.toList).size)
                      pure (ts, tnext)) = .ok elems := by
              intro pre' post'
              let elStep : ByteArray → Nat → Array Term → UInt32 → WireType → Nat →
                  Except DecodeError (Array Term × Nat) :=
                fun b e ts tfn twt tcur =>
                  if tfn == 1 then do
                    let (x, tnext) ← decodeSubmessage b tfn twt tcur e (decodeTermSlice depth')
                    pure (ts.push x, tnext)
                  else do
                    let tnext ← skipField depth' b tfn twt tcur e
                    pure (ts, tnext)
              have hrep := decodeFields_repeatedSubmessage elStep 1 (by decide) (by decide)
                encodeTerm (decodeTermSlice depth') Array.push
                (fun _ _ _ _ => by simp [elStep])
                (TermFits depth')
                (fun x p1 p2 hx => ⟨hx.2, decodeTermSlice_encodeTerm depth' p1 p2 x hx⟩)
                elems.toList
                (fun x hx => ⟨hd x hx, size_lt_of_foldl_msg 1 encodeTerm ByteArray.empty elems.toList hx
                  (by rw [← encodeTermList_eq_foldl]; exact hlz)⟩)
                ByteArray.empty #[] #[] (Advances.refl elStep #[])
              have hrun := hrep.run pre' post'
              simp only [foldl_push_toArray, Array.toArray_toList] at hrun
              simpa [encodeTermList_eq_foldl, elStep] using hrun
            exact (Advances.fieldMessage (termStep depth') 9 (encodeTermList 1 elems.toList)
              (by decide) (by decide) _ elems hlz hdecElems
              none (some (.array elems)) (fun _ x => some (.array x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | map entries =>
            have hlz : (encodeMapEntryList entries.toList).size < UInt64.size :=
              Nat.lt_of_le_of_lt (size_le_fieldMessage 10 _) hsz
            let encEntry : MapKey × Term → ByteArray := fun kv =>
              fieldMessage 1 (encodeMapKey kv.1) ++ fieldMessage 2 (encodeTerm kv.2)
            let kvStep : ByteArray → Nat → Option MapKey × Option Term → UInt32 → WireType → Nat →
                Except DecodeError ((Option MapKey × Option Term) × Nat) :=
              fun eb ee' st kfn kwt kcur =>
                match kfn with
                | 1 => do
                    let (k, knext) ← decodeSubmessage eb kfn kwt kcur ee' (decodeMapKeySlice depth')
                    pure ((some k, st.2), knext)
                | 2 => do
                    let (v, vnext) ← decodeSubmessage eb kfn kwt kcur ee' (decodeTermSlice depth')
                    pure ((st.1, some v), vnext)
                | _ => do
                    let knext ← skipField depth' eb kfn kwt kcur ee'
                    pure (st, knext)
            let decEntry : ByteArray → Nat → Nat → Except DecodeError (MapKey × Term) :=
              fun eb es' ee' => do
                let (k?, v?) ← decodeFields eb es' ee' (none, none) (kvStep eb ee')
                let key ← requireField "MapEntry" "key" k?
                let val ← requireField "MapEntry" "value" v?
                pure (key, val)
            let mapStep : ByteArray → Nat → Array (MapKey × Term) → UInt32 → WireType → Nat →
                Except DecodeError (Array (MapKey × Term) × Nat) :=
              fun b e es efn ewt ecur =>
                if efn == 1 then do
                  let (entry, enext) ← decodeSubmessage b efn ewt ecur e decEntry
                  pure (es.push entry, enext)
                else do
                  let enext ← skipField depth' b efn ewt ecur e
                  pure (es, enext)
            have hdecEntry : ∀ (kv : MapKey × Term) (p1 p2 : ByteArray),
                (TermFits depth' kv.2 ∧ (encEntry kv).size < UInt64.size) →
                (encEntry kv).size < UInt64.size ∧
                decEntry (p1 ++ encEntry kv ++ p2) p1.size (p1.size + (encEntry kv).size) = .ok kv := by
              intro ⟨k, v⟩ p1 p2 ⟨hvfit, hesz⟩
              refine ⟨hesz, ?_⟩
              have h1 : Advances kvStep (fieldMessage 1 (encodeMapKey k)) (none, none) (some k, none) :=
                Advances.fieldMessage kvStep 1 (encodeMapKey k) (by decide) (by decide)
                  (decodeMapKeySlice depth') k (encodeMapKey_size_lt k)
                  (fun q1 q2 => decodeMapKeySlice_encodeMapKey depth' q1 q2 k)
                  (none, none) (some k, none) (fun st x => (some x, st.2)) rfl (fun _ _ _ _ => rfl)
              have h2 : Advances kvStep (fieldMessage 2 (encodeTerm v)) (some k, none) (some k, some v) :=
                Advances.fieldMessage kvStep 2 (encodeTerm v) (by decide) (by decide)
                  (decodeTermSlice depth') v hvfit.2
                  (fun q1 q2 => decodeTermSlice_encodeTerm depth' q1 q2 v hvfit)
                  (some k, none) (some k, some v) (fun st x => (st.1, some x)) rfl (fun _ _ _ _ => rfl)
              have hrun := (h1.trans h2).run p1 p2
              dsimp only [decEntry, encEntry]
              rw [hrun]; rfl
            have hdecEntries : ∀ (pre' post' : ByteArray),
                decodeFields (pre' ++ encodeMapEntryList entries.toList ++ post') pre'.size
                  (pre'.size + (encodeMapEntryList entries.toList).size) #[]
                  (mapStep (pre' ++ encodeMapEntryList entries.toList ++ post')
                    (pre'.size + (encodeMapEntryList entries.toList).size)) = .ok entries := by
              intro pre' post'
              have hrep := decodeFields_repeatedSubmessage mapStep 1 (by decide) (by decide)
                encEntry decEntry Array.push
                (fun _ _ _ _ => by simp [mapStep])
                (fun kv => TermFits depth' kv.2 ∧ (encEntry kv).size < UInt64.size)
                hdecEntry entries.toList
                (fun kv hkv =>
                  have hesz : (encEntry kv).size < UInt64.size :=
                    size_lt_of_foldl_msg 1 encEntry ByteArray.empty entries.toList hkv
                      (by rw [← encodeMapEntryList_eq_foldl]; exact hlz)
                  have hvsz : (encodeTerm kv.2).size < UInt64.size := by
                    have ha := size_le_fieldMessage 2 (encodeTerm kv.2)
                    have hb : (fieldMessage 2 (encodeTerm kv.2)).size ≤ (encEntry kv).size := by
                      simp [encEntry]
                    omega
                  ⟨⟨hd kv hkv, hvsz⟩, hesz⟩)
                ByteArray.empty #[] #[] (Advances.refl mapStep #[])
              have hrun := hrep.run pre' post'
              simp only [foldl_push_toArray, Array.toArray_toList] at hrun
              simpa [encodeMapEntryList_eq_foldl, encEntry] using hrun
            exact (Advances.fieldMessage (termStep depth') 10 (encodeMapEntryList entries.toList)
              (by decide) (by decide) _ entries hlz hdecEntries
              none (some (.map entries)) (fun _ x => some (.map x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
      unfold decodeTermSlice
      change (decodeFields (pre ++ encodeTerm t ++ post) pre.size
        (pre.size + (encodeTerm t).size) none
        (termStep depth' (pre ++ encodeTerm t ++ post) (pre.size + (encodeTerm t).size)) >>=
        requireField "Term" "Content") = .ok t
      rw [hbody]; rfl

theorem term_roundtrip (t : Term) (limits : DecodeLimits := {})
    (hfit : TermFits limits.maxDepth t)
    (hlim : (encodeTerm t).size ≤ limits.maxMessageSize) :
    decodeTerm (encodeTerm t) limits = .ok t :=
  decodeTopLevel_of_slice limits _ _ t hlim (decodeTermSlice_encodeTerm _ _ _ t hfit)

private def predicateStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option UInt64 × Array Term) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError ((Option UInt64 × Array Term) × Nat) :=
  match fn with
  | 1 => do let (v, next) ← decodeVarintField buf fn wt cur endPos; pure ((some v, st.2), next)
  | 2 => do
      let (t, next) ← decodeSubmessage buf fn wt cur endPos (decodeTermSlice depth')
      pure ((st.1, st.2.push t), next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (st, next)

theorem decodePredicateSlice_encodePredicate (depth : Nat) (pre post : ByteArray) (p : Predicate)
    (hfit : PredicateFits depth p) :
    decodePredicateSlice depth (pre ++ encodePredicate p ++ post) pre.size
      (pre.size + (encodePredicate p).size) = .ok p := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨hd, hsz⟩
      have henc : encodePredicate p =
          p.terms.toList.foldl (fun acc t => acc ++ fieldMessage 2 (encodeTerm t)) (fieldVarint 1 p.name) := by
        simp [encodePredicate, ← Array.foldl_toList]
      have h1 : Advances (predicateStep depth') (fieldVarint 1 p.name) (none, #[]) (some p.name, #[]) :=
        Advances.fieldVarint (predicateStep depth') 1 p.name (by decide) (by decide)
          (none, #[]) (some p.name, #[]) (fun st v => (some v, st.2)) rfl (fun _ _ _ _ => rfl)
      have h2 := decodeFields_repeatedSubmessage (predicateStep depth') 2 (by decide) (by decide)
        encodeTerm (decodeTermSlice depth') (fun st t => (st.1, st.2.push t))
        (fun _ _ _ _ => rfl) (TermFits depth')
        (fun t p1 p2 ht => ⟨ht.2, decodeTermSlice_encodeTerm depth' p1 p2 t ht⟩)
        p.terms.toList
        (fun t ht => ⟨hd t ht, size_lt_of_foldl_msg 2 encodeTerm (fieldVarint 1 p.name) p.terms.toList ht
          (by rw [← henc]; exact hsz)⟩)
        (fieldVarint 1 p.name) (none, #[]) (some p.name, #[]) h1
      have hpush : p.terms.toList.foldl (fun (st : Option UInt64 × Array Term) t => (st.1, st.2.push t))
          (some p.name, #[]) = (some p.name, p.terms) := by
        rw [foldl_field_push Prod.snd (fun st a => (st.1, a)) (fun _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ => rfl)]; simp
      have hrun := h2.run pre post
      rw [hpush, ← henc] at hrun
      unfold decodePredicateSlice
      change (do
        let (name?, terms) ← decodeFields (pre ++ encodePredicate p ++ post) pre.size
          (pre.size + (encodePredicate p).size) (none, #[])
          (predicateStep depth' (pre ++ encodePredicate p ++ post) (pre.size + (encodePredicate p).size))
        let name ← requireField "Predicate" "name" name?
        pure ({ name, terms } : Predicate)) = .ok p
      rw [hrun]; cases p; rfl

theorem predicate_roundtrip (p : Predicate) (limits : DecodeLimits := {})
    (hfit : PredicateFits limits.maxDepth p)
    (hlim : (encodePredicate p).size ≤ limits.maxMessageSize) :
    decodePredicate (encodePredicate p) limits = .ok p :=
  decodeTopLevel_of_slice limits _ _ p hlim (decodePredicateSlice_encodePredicate _ _ _ p hfit)

private def factStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (acc : Option Predicate) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError (Option Predicate × Nat) :=
  match fn with
  | 1 => do
      let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
      pure (some p, next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (acc, next)

theorem decodeFactSlice_encodeFact (depth : Nat) (pre post : ByteArray) (f : Fact)
    (hfit : FactFits depth f) :
    decodeFactSlice depth (pre ++ encodeFact f ++ post) pre.size
      (pre.size + (encodeFact f).size) = .ok f := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      have hpfit : PredicateFits depth' f.predicate :=
        ⟨hfit.1, Nat.lt_of_le_of_lt (size_le_fieldMessage 1 _) hfit.2⟩
      have hrun := (Advances.fieldMessage (factStep depth') 1 (encodePredicate f.predicate)
        (by decide) (by decide) (decodePredicateSlice depth') f.predicate hpfit.2
        (fun p1 p2 => decodePredicateSlice_encodePredicate depth' p1 p2 f.predicate hpfit)
        none (some f.predicate) (fun _ p => some p) rfl (fun _ _ _ _ => rfl)).run pre post
      unfold decodeFactSlice encodeFact
      change (do
        let pred? ← decodeFields (pre ++ fieldMessage 1 (encodePredicate f.predicate) ++ post) pre.size
          (pre.size + (fieldMessage 1 (encodePredicate f.predicate)).size) none
          (factStep depth' (pre ++ fieldMessage 1 (encodePredicate f.predicate) ++ post)
            (pre.size + (fieldMessage 1 (encodePredicate f.predicate)).size))
        let predicate ← requireField "Fact" "predicate" pred?
        pure ({ predicate } : Fact)) = .ok f
      rw [hrun]; cases f; rfl

theorem fact_roundtrip (f : Fact) (limits : DecodeLimits := {})
    (hfit : FactFits limits.maxDepth f)
    (hlim : (encodeFact f).size ≤ limits.maxMessageSize) :
    decodeFact (encodeFact f) limits = .ok f :=
  decodeTopLevel_of_slice limits _ _ f hlim (decodeFactSlice_encodeFact _ _ _ f hfit)

private def opStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (acc : Option Op) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError (Option Op × Nat) :=
  match fn with
  | 1 => do
      let (t, next) ← decodeSubmessage buf fn wt cur endPos (decodeTermSlice depth')
      pure (some (.value t), next)
  | 2 => do
      let (u, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpUnarySlice depth')
      pure (some (.unary u), next)
  | 3 => do
      let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpBinarySlice depth')
      pure (some (.binary b), next)
  | 4 => do
      let ((params, ops), next) ← decodeSubmessage buf fn wt cur endPos fun cb cs ce =>
        decodeFields cb cs ce (#[], #[]) fun (ps, os) cfn cwt ccur =>
          match cfn with
          | 1 =>
              match cwt with
              | .varint => do
                  let (p, cnext) ← decodeUInt32 cb ccur
                  if cnext > ce then throw .unexpectedEof
                  pure ((ps.push p, os), cnext)
              | .lengthDelimited => do
                  let (packed, cnext) ← decodeSubmessage cb cfn cwt ccur ce decodePackedUInt32s
                  pure ((ps ++ packed, os), cnext)
              | _ => throw (.unexpectedWireType cfn .varint cwt)
          | 2 => do
              let (op, cnext) ← decodeSubmessage cb cfn cwt ccur ce (decodeOpSlice depth')
              pure ((ps, os.push op), cnext)
          | _ => do
              let cnext ← skipField depth' cb cfn cwt ccur ce
              pure ((ps, os), cnext)
      pure (some (.closure params ops), next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (acc, next)

theorem decodeOpSlice_encodeOp :
    ∀ (depth : Nat) (pre post : ByteArray) (o : Op),
      OpFits depth o →
      decodeOpSlice depth (pre ++ encodeOp o ++ post) pre.size
        (pre.size + (encodeOp o).size) = .ok o
  | 0, _, _, _, hfit => False.elim hfit.1
  | depth' + 1, pre, post, o, ⟨hd, hsz⟩ => by
      have hbody : decodeFields (pre ++ encodeOp o ++ post) pre.size
          (pre.size + (encodeOp o).size) none
          (opStep depth' (pre ++ encodeOp o ++ post) (pre.size + (encodeOp o).size)) = .ok (some o) := by
        cases o with
        | value t =>
            have htfit : TermFits depth' t :=
              ⟨hd, Nat.lt_of_le_of_lt (size_le_fieldMessage 1 _) hsz⟩
            exact (Advances.fieldMessage (opStep depth') 1 (encodeTerm t) (by decide) (by decide)
              (decodeTermSlice depth') t htfit.2
              (fun p1 p2 => decodeTermSlice_encodeTerm depth' p1 p2 t htfit)
              none (some (.value t)) (fun _ x => some (.value x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | unary u =>
            exact (Advances.fieldMessage (opStep depth') 2 (encodeOpUnary u) (by decide) (by decide)
              (decodeOpUnarySlice depth') u (encodeOpUnary_size_lt u)
              (fun p1 p2 => decodeOpUnarySlice_encodeOpUnary depth' p1 p2 u)
              none (some (.unary u)) (fun _ x => some (.unary x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | binary b =>
            exact (Advances.fieldMessage (opStep depth') 3 (encodeOpBinary b) (by decide) (by decide)
              (decodeOpBinarySlice depth') b (encodeOpBinary_size_lt b)
              (fun p1 p2 => decodeOpBinarySlice_encodeOpBinary depth' p1 p2 b)
              none (some (.binary b)) (fun _ x => some (.binary x)) rfl
              (fun _ _ _ _ => rfl)).run pre post
        | closure params ops =>
            let pBytes := params.foldl (init := ByteArray.empty) fun acc p => acc ++ fieldUInt32 1 p
            let oBytes := encodeOpList 2 ops.toList
            have hcsz : (pBytes ++ oBytes).size < UInt64.size :=
              Nat.lt_of_le_of_lt (size_le_fieldMessage 4 _) hsz
            have hosz : oBytes.size < UInt64.size := by
              simp only [ByteArray.size_append] at hcsz; omega
            let clStep : ByteArray → Nat → Array UInt32 × Array Op → UInt32 → WireType → Nat →
                Except DecodeError ((Array UInt32 × Array Op) × Nat) :=
              fun cb ce st cfn cwt ccur =>
                match cfn with
                | 1 =>
                    match cwt with
                    | .varint => do
                        let (p, cnext) ← decodeUInt32 cb ccur
                        if cnext > ce then throw .unexpectedEof
                        pure ((st.1.push p, st.2), cnext)
                    | .lengthDelimited => do
                        let (packed, cnext) ← decodeSubmessage cb cfn cwt ccur ce decodePackedUInt32s
                        pure ((st.1 ++ packed, st.2), cnext)
                    | _ => throw (.unexpectedWireType cfn .varint cwt)
                | 2 => do
                    let (op, cnext) ← decodeSubmessage cb cfn cwt ccur ce (decodeOpSlice depth')
                    pure ((st.1, st.2.push op), cnext)
                | _ => do
                    let cnext ← skipField depth' cb cfn cwt ccur ce
                    pure (st, cnext)
            have h1 := decodeFields_repeatedUInt32 clStep 1 (by decide) (by decide)
              (fun st p => (st.1.push p, st.2))
              (fun cb ce st ccur p hdec hle => by
                dsimp only [clStep]
                rw [hdec]; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
                simp [Nat.not_lt.mpr hle])
              params.toList ByteArray.empty (#[], #[]) (#[], #[]) (Advances.refl clStep (#[], #[]))
            have hp_push : params.toList.foldl (fun (st : Array UInt32 × Array Op) p => (st.1.push p, st.2))
                (#[], #[]) = (params, #[]) := by
              rw [foldl_field_push Prod.fst (fun st a => (a, st.2)) (fun _ _ => rfl) (fun _ _ _ => rfl)
                (fun _ => rfl)]; simp
            rw [hp_push] at h1
            have h1' : Advances clStep pBytes (#[], #[]) (params, #[]) := by
              simpa [pBytes, ← Array.foldl_toList] using h1
            have h2 := decodeFields_repeatedSubmessage clStep 2 (by decide) (by decide)
              encodeOp (decodeOpSlice depth') (fun st op => (st.1, st.2.push op))
              (fun _ _ _ _ => rfl) (OpFits depth')
              (fun op p1 p2 hop => ⟨hop.2, decodeOpSlice_encodeOp depth' p1 p2 op hop⟩)
              ops.toList
              (fun op hop => ⟨hd op hop, size_lt_of_foldl_msg 2 encodeOp ByteArray.empty ops.toList hop
                (by rw [← encodeOpList_eq_foldl]; exact hosz)⟩)
              pBytes (#[], #[]) (params, #[]) h1'
            have ho_push : ops.toList.foldl (fun (st : Array UInt32 × Array Op) op => (st.1, st.2.push op))
                (params, #[]) = (params, ops) := by
              rw [foldl_field_push Prod.snd (fun st a => (st.1, a)) (fun _ _ => rfl) (fun _ _ _ => rfl)
                (fun _ => rfl)]; simp
            rw [ho_push] at h2
            have hdecCl : ∀ (pre' post' : ByteArray),
                decodeFields (pre' ++ (pBytes ++ oBytes) ++ post') pre'.size
                  (pre'.size + (pBytes ++ oBytes).size) (#[], #[])
                  (clStep (pre' ++ (pBytes ++ oBytes) ++ post') (pre'.size + (pBytes ++ oBytes).size)) =
                  .ok (params, ops) := by
              intro pre' post'
              have hrun := h2.run pre' post'
              rw [foldl_append_shift (fun op => fieldMessage 2 (encodeOp op)) pBytes ops.toList,
                ← encodeOpList_eq_foldl] at hrun
              exact hrun
            exact (Advances.fieldMessage (opStep depth') 4 (pBytes ++ oBytes) (by decide) (by decide)
              _ (params, ops) hcsz hdecCl
              none (some (.closure params ops)) (fun _ x => some (.closure x.1 x.2)) rfl
              (fun _ _ _ _ => rfl)).run pre post
      unfold decodeOpSlice
      change (decodeFields (pre ++ encodeOp o ++ post) pre.size
        (pre.size + (encodeOp o).size) none
        (opStep depth' (pre ++ encodeOp o ++ post) (pre.size + (encodeOp o).size)) >>=
        requireField "Op" "Content") = .ok o
      rw [hbody]; rfl

theorem op_roundtrip (o : Op) (limits : DecodeLimits := {})
    (hfit : OpFits limits.maxDepth o)
    (hlim : (encodeOp o).size ≤ limits.maxMessageSize) :
    decodeOp (encodeOp o) limits = .ok o :=
  decodeTopLevel_of_slice limits _ _ o hlim (decodeOpSlice_encodeOp _ _ _ o hfit)

private def exprStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (acc : Array Op) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError (Array Op × Nat) :=
  match fn with
  | 1 => do
      let (op, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpSlice depth')
      pure (acc.push op, next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (acc, next)

theorem decodeExpressionSlice_encodeExpression (depth : Nat) (pre post : ByteArray) (e : Expression)
    (hfit : ExpressionFits depth e) :
    decodeExpressionSlice depth (pre ++ encodeExpression e ++ post) pre.size
      (pre.size + (encodeExpression e).size) = .ok e := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨hd, hsz⟩
      have henc : encodeExpression e =
          e.ops.toList.foldl (fun acc o => acc ++ fieldMessage 1 (encodeOp o)) ByteArray.empty :=
        encodeOpList_eq_foldl 1 e.ops.toList
      have hrep := decodeFields_repeatedSubmessage (exprStep depth') 1 (by decide) (by decide)
        encodeOp (decodeOpSlice depth') Array.push
        (fun _ _ _ _ => rfl) (OpFits depth')
        (fun op p1 p2 hop => ⟨hop.2, decodeOpSlice_encodeOp depth' p1 p2 op hop⟩)
        e.ops.toList
        (fun op hop => ⟨hd op hop, size_lt_of_foldl_msg 1 encodeOp ByteArray.empty e.ops.toList hop
          (by rw [← henc]; exact hsz)⟩)
        ByteArray.empty #[] #[] (Advances.refl (exprStep depth') #[])
      have hrun := hrep.run pre post
      simp only [foldl_push_toArray, Array.empty_append, Array.toArray_toList] at hrun
      rw [← henc] at hrun
      unfold decodeExpressionSlice
      change (do
        let ops ← decodeFields (pre ++ encodeExpression e ++ post) pre.size
          (pre.size + (encodeExpression e).size) #[]
          (exprStep depth' (pre ++ encodeExpression e ++ post) (pre.size + (encodeExpression e).size))
        pure ({ ops } : Expression)) = .ok e
      rw [hrun]; cases e; rfl

theorem expression_roundtrip (e : Expression) (limits : DecodeLimits := {})
    (hfit : ExpressionFits limits.maxDepth e)
    (hlim : (encodeExpression e).size ≤ limits.maxMessageSize) :
    decodeExpression (encodeExpression e) limits = .ok e :=
  decodeTopLevel_of_slice limits _ _ e hlim (decodeExpressionSlice_encodeExpression _ _ _ e hfit)

private def ruleStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option Predicate × Array Predicate × Array Expression × Array Scope)
    (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError ((Option Predicate × Array Predicate × Array Expression × Array Scope) × Nat) :=
  let (h, b, e, sc) := st
  match fn with
  | 1 => do
      let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
      pure ((some p, b, e, sc), next)
  | 2 => do
      let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
      pure ((h, b.push p, e, sc), next)
  | 3 => do
      let (ex, next) ← decodeSubmessage buf fn wt cur endPos (decodeExpressionSlice depth')
      pure ((h, b, e.push ex, sc), next)
  | 4 => do
      let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
      pure ((h, b, e, sc.push s), next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure ((h, b, e, sc), next)

theorem decodeRuleSlice_encodeRule (depth : Nat) (pre post : ByteArray) (r : Rule)
    (hfit : RuleFits depth r) :
    decodeRuleSlice depth (pre ++ encodeRule r ++ post) pre.size
      (pre.size + (encodeRule r).size) = .ok r := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨⟨hd1, hd2, hd3⟩, hsz⟩
      let s1 := fieldMessage 1 (encodePredicate r.head)
      let s2 := r.body.toList.foldl (fun acc p => acc ++ fieldMessage 2 (encodePredicate p)) s1
      let s3 := r.expressions.toList.foldl (fun acc e => acc ++ fieldMessage 3 (encodeExpression e)) s2
      let s4 := r.scopes.toList.foldl (fun acc s => acc ++ fieldMessage 4 (encodeScope s)) s3
      have henc : encodeRule r = s4 := by simp [encodeRule, s1, s2, s3, s4, ← Array.foldl_toList]
      have hs4 : s4.size < UInt64.size := henc ▸ hsz
      have hs3 : s3.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s3 r.scopes.toList) hs4
      have hs2 : s2.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s2 r.expressions.toList) hs3
      have hs1 : s1.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s1 r.body.toList) hs2
      have hheadFit : PredicateFits depth' r.head :=
        ⟨hd1, Nat.lt_of_le_of_lt (size_le_fieldMessage 1 _) hs1⟩
      have h1 : Advances (ruleStep depth') s1 (none, #[], #[], #[]) (some r.head, #[], #[], #[]) :=
        Advances.fieldMessage (ruleStep depth') 1 (encodePredicate r.head) (by decide) (by decide)
          (decodePredicateSlice depth') r.head hheadFit.2
          (fun p1 p2 => decodePredicateSlice_encodePredicate depth' p1 p2 r.head hheadFit)
          (none, #[], #[], #[]) (some r.head, #[], #[], #[])
          (fun st p => (some p, st.2.1, st.2.2.1, st.2.2.2)) rfl (fun _ _ _ _ => rfl)
      have h2 := decodeFields_repeatedSubmessage (ruleStep depth') 2 (by decide) (by decide)
        encodePredicate (decodePredicateSlice depth') (fun st p => (st.1, st.2.1.push p, st.2.2.1, st.2.2.2))
        (fun _ _ _ _ => rfl) (PredicateFits depth')
        (fun p p1 p2 hp => ⟨hp.2, decodePredicateSlice_encodePredicate depth' p1 p2 p hp⟩)
        r.body.toList (fun p hp => ⟨hd2 p hp, size_lt_of_foldl_msg 2 encodePredicate s1 r.body.toList hp hs2⟩)
        s1 (none, #[], #[], #[]) (some r.head, #[], #[], #[]) h1
      have hp2 : r.body.toList.foldl
          (fun (st : Option Predicate × Array Predicate × Array Expression × Array Scope) p =>
            (st.1, st.2.1.push p, st.2.2.1, st.2.2.2))
          (some r.head, #[], #[], #[]) = (some r.head, r.body, #[], #[]) := by
        rw [foldl_field_push (fun st => st.2.1) (fun st a => (st.1, a, st.2.2.1, st.2.2.2))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)]; simp
      rw [hp2] at h2
      have h3 := decodeFields_repeatedSubmessage (ruleStep depth') 3 (by decide) (by decide)
        encodeExpression (decodeExpressionSlice depth') (fun st e => (st.1, st.2.1, st.2.2.1.push e, st.2.2.2))
        (fun _ _ _ _ => rfl) (ExpressionFits depth')
        (fun e p1 p2 he => ⟨he.2, decodeExpressionSlice_encodeExpression depth' p1 p2 e he⟩)
        r.expressions.toList (fun e he => ⟨hd3 e he, size_lt_of_foldl_msg 3 encodeExpression s2 r.expressions.toList he hs3⟩)
        s2 (none, #[], #[], #[]) (some r.head, r.body, #[], #[]) h2
      have hp3 : r.expressions.toList.foldl
          (fun (st : Option Predicate × Array Predicate × Array Expression × Array Scope) e =>
            (st.1, st.2.1, st.2.2.1.push e, st.2.2.2))
          (some r.head, r.body, #[], #[]) = (some r.head, r.body, r.expressions, #[]) := by
        rw [foldl_field_push (fun st => st.2.2.1) (fun st a => (st.1, st.2.1, a, st.2.2.2))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)]; simp
      rw [hp3] at h3
      have h4 := decodeFields_repeatedSubmessage (ruleStep depth') 4 (by decide) (by decide)
        encodeScope (decodeScopeSlice depth') (fun st s => (st.1, st.2.1, st.2.2.1, st.2.2.2.push s))
        (fun _ _ _ _ => rfl) (fun _ => True)
        (fun s p1 p2 _ => ⟨encodeScope_size_lt s, decodeScopeSlice_encodeScope depth' p1 p2 s⟩)
        r.scopes.toList (fun _ _ => trivial)
        s3 (none, #[], #[], #[]) (some r.head, r.body, r.expressions, #[]) h3
      have hp4 : r.scopes.toList.foldl
          (fun (st : Option Predicate × Array Predicate × Array Expression × Array Scope) s =>
            (st.1, st.2.1, st.2.2.1, st.2.2.2.push s))
          (some r.head, r.body, r.expressions, #[]) = (some r.head, r.body, r.expressions, r.scopes) := by
        rw [foldl_field_push (fun st => st.2.2.2) (fun st a => (st.1, st.2.1, st.2.2.1, a))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)]; simp
      rw [hp4] at h4
      have hrun := h4.run pre post
      have hrun' : decodeFields (pre ++ s4 ++ post) pre.size (pre.size + s4.size) (none, #[], #[], #[])
          (ruleStep depth' (pre ++ s4 ++ post) (pre.size + s4.size)) =
          .ok (some r.head, r.body, r.expressions, r.scopes) := hrun
      rw [← henc] at hrun'
      unfold decodeRuleSlice
      change (do
        let (head?, body, exprs, scopes) ← decodeFields (pre ++ encodeRule r ++ post) pre.size
          (pre.size + (encodeRule r).size) (none, #[], #[], #[])
          (ruleStep depth' (pre ++ encodeRule r ++ post) (pre.size + (encodeRule r).size))
        let head ← requireField "Rule" "head" head?
        pure ({ head, body, expressions := exprs, scopes } : Rule)) = .ok r
      rw [hrun']; cases r; rfl

theorem rule_roundtrip (r : Rule) (limits : DecodeLimits := {})
    (hfit : RuleFits limits.maxDepth r)
    (hlim : (encodeRule r).size ≤ limits.maxMessageSize) :
    decodeRule (encodeRule r) limits = .ok r :=
  decodeTopLevel_of_slice limits _ _ r hlim (decodeRuleSlice_encodeRule _ _ _ r hfit)

private def checkStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Array Rule × CheckKind) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError ((Array Rule × CheckKind) × Nat) :=
  match fn with
  | 1 => do
      let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
      pure ((st.1.push r, st.2), next)
  | 2 => do
      let (v, next) ← decodeVarintField buf fn wt cur endPos
      match checkKindOfUInt64? v with
      | some k' => pure ((st.1, k'), next)
      | none    => throw (.invalidEnumValue "Check.Kind" v)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (st, next)

theorem decodeCheckSlice_encodeCheck (depth : Nat) (pre post : ByteArray) (c : Check)
    (hfit : CheckFits depth c) :
    decodeCheckSlice depth (pre ++ encodeCheck c ++ post) pre.size
      (pre.size + (encodeCheck c).size) = .ok c := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨hd, hsz⟩
      let s1 := c.queries.toList.foldl (fun acc q => acc ++ fieldMessage 1 (encodeRule q)) ByteArray.empty
      have hs1 : s1.size < UInt64.size := by
        cases hk : c.kind with
        | one =>
            have : encodeCheck c = s1 := by simp [encodeCheck, hk, s1, ← Array.foldl_toList]
            rwa [← this]
        | all =>
            have : encodeCheck c = s1 ++ fieldVarint 2 (checkKindToUInt64 .all) := by
              simp [encodeCheck, hk, s1, ← Array.foldl_toList]
            rw [this, ByteArray.size_append] at hsz; omega
        | reject =>
            have : encodeCheck c = s1 ++ fieldVarint 2 (checkKindToUInt64 .reject) := by
              simp [encodeCheck, hk, s1, ← Array.foldl_toList]
            rw [this, ByteArray.size_append] at hsz; omega
      have h1 := decodeFields_repeatedSubmessage (checkStep depth') 1 (by decide) (by decide)
        encodeRule (decodeRuleSlice depth') (fun st q => (st.1.push q, st.2))
        (fun _ _ _ _ => rfl) (RuleFits depth')
        (fun q p1 p2 hq => ⟨hq.2, decodeRuleSlice_encodeRule depth' p1 p2 q hq⟩)
        c.queries.toList (fun q hq => ⟨hd q hq, size_lt_of_foldl_msg 1 encodeRule ByteArray.empty c.queries.toList hq hs1⟩)
        ByteArray.empty (#[], CheckKind.one) (#[], CheckKind.one) (Advances.refl (checkStep depth') (#[], CheckKind.one))
      have hp1 : c.queries.toList.foldl (fun (st : Array Rule × CheckKind) q => (st.1.push q, st.2))
          (#[], CheckKind.one) = (c.queries, CheckKind.one) := by
        rw [foldl_field_push Prod.fst (fun st a => (a, st.2)) (fun _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ => rfl)]; simp
      rw [hp1] at h1
      have hrun : decodeFields (pre ++ encodeCheck c ++ post) pre.size
          (pre.size + (encodeCheck c).size) (#[], CheckKind.one)
          (checkStep depth' (pre ++ encodeCheck c ++ post) (pre.size + (encodeCheck c).size)) =
          .ok (c.queries, c.kind) := by
        cases hk : c.kind with
        | one =>
            have henc : encodeCheck c = s1 := by simp [encodeCheck, hk, s1, ← Array.foldl_toList]
            rw [henc]; exact h1.run pre post
        | all =>
            have henc : encodeCheck c = s1 ++ fieldVarint 2 (checkKindToUInt64 .all) := by
              simp [encodeCheck, hk, s1, ← Array.foldl_toList]
            have h2 : Advances (checkStep depth') (fieldVarint 2 (checkKindToUInt64 .all))
                (c.queries, CheckKind.one) (c.queries, CheckKind.all) := by
              intro p1 p2 e hend _
              exact step_fieldVarint p1 p2 e 2 _ (by decide) (by decide) hend _ _ _ (by
                dsimp only [checkStep]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
                rw [decodeVarintField_at p1 p2 e 2 _ hend]; simp [checkKind_roundtrip])
            rw [henc]; exact (h1.trans h2).run pre post
        | reject =>
            have henc : encodeCheck c = s1 ++ fieldVarint 2 (checkKindToUInt64 .reject) := by
              simp [encodeCheck, hk, s1, ← Array.foldl_toList]
            have h2 : Advances (checkStep depth') (fieldVarint 2 (checkKindToUInt64 .reject))
                (c.queries, CheckKind.one) (c.queries, CheckKind.reject) := by
              intro p1 p2 e hend _
              exact step_fieldVarint p1 p2 e 2 _ (by decide) (by decide) hend _ _ _ (by
                dsimp only [checkStep]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
                rw [decodeVarintField_at p1 p2 e 2 _ hend]; simp [checkKind_roundtrip])
            rw [henc]; exact (h1.trans h2).run pre post
      unfold decodeCheckSlice
      change (do
        let (queries, kind) ← decodeFields (pre ++ encodeCheck c ++ post) pre.size
          (pre.size + (encodeCheck c).size) (#[], CheckKind.one)
          (checkStep depth' (pre ++ encodeCheck c ++ post) (pre.size + (encodeCheck c).size))
        pure ({ queries, kind } : Check)) = .ok c
      rw [hrun]; cases c; rfl

theorem check_roundtrip (c : Check) (limits : DecodeLimits := {})
    (hfit : CheckFits limits.maxDepth c)
    (hlim : (encodeCheck c).size ≤ limits.maxMessageSize) :
    decodeCheck (encodeCheck c) limits = .ok c :=
  decodeTopLevel_of_slice limits _ _ c hlim (decodeCheckSlice_encodeCheck _ _ _ c hfit)

private def policyStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Array Rule × Option PolicyKind) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError ((Array Rule × Option PolicyKind) × Nat) :=
  match fn with
  | 1 => do
      let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
      pure ((st.1.push r, st.2), next)
  | 2 => do
      let (v, next) ← decodeVarintField buf fn wt cur endPos
      match policyKindOfUInt64? v with
      | some k' => pure ((st.1, some k'), next)
      | none    => throw (.invalidEnumValue "Policy.Kind" v)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (st, next)

theorem decodePolicySlice_encodePolicy (depth : Nat) (pre post : ByteArray) (p : Policy)
    (hfit : PolicyFits depth p) :
    decodePolicySlice depth (pre ++ encodePolicy p ++ post) pre.size
      (pre.size + (encodePolicy p).size) = .ok p := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨hd, hsz⟩
      let s1 := p.queries.toList.foldl (fun acc q => acc ++ fieldMessage 1 (encodeRule q)) ByteArray.empty
      have henc : encodePolicy p = s1 ++ fieldVarint 2 (policyKindToUInt64 p.kind) := by
        simp [encodePolicy, s1, ← Array.foldl_toList]
      have hs1 : s1.size < UInt64.size := by
        rw [henc, ByteArray.size_append] at hsz; omega
      have h1 := decodeFields_repeatedSubmessage (policyStep depth') 1 (by decide) (by decide)
        encodeRule (decodeRuleSlice depth') (fun st q => (st.1.push q, st.2))
        (fun _ _ _ _ => rfl) (RuleFits depth')
        (fun q p1 p2 hq => ⟨hq.2, decodeRuleSlice_encodeRule depth' p1 p2 q hq⟩)
        p.queries.toList (fun q hq => ⟨hd q hq, size_lt_of_foldl_msg 1 encodeRule ByteArray.empty p.queries.toList hq hs1⟩)
        ByteArray.empty (#[], none) (#[], none) (Advances.refl (policyStep depth') (#[], none))
      have hp1 : p.queries.toList.foldl (fun (st : Array Rule × Option PolicyKind) q => (st.1.push q, st.2))
          (#[], none) = (p.queries, none) := by
        rw [foldl_field_push Prod.fst (fun st a => (a, st.2)) (fun _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ => rfl)]; simp
      rw [hp1] at h1
      have h2 : Advances (policyStep depth') (fieldVarint 2 (policyKindToUInt64 p.kind))
          (p.queries, none) (p.queries, some p.kind) := by
        intro p1 p2 e hend _
        exact step_fieldVarint p1 p2 e 2 _ (by decide) (by decide) hend _ _ _ (by
          dsimp only [policyStep]; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at p1 p2 e 2 _ hend]; simp [policyKind_roundtrip])
      have hrun := (h1.trans h2).run pre post
      rw [← henc] at hrun
      unfold decodePolicySlice
      change (do
        let (queries, kind?) ← decodeFields (pre ++ encodePolicy p ++ post) pre.size
          (pre.size + (encodePolicy p).size) (#[], none)
          (policyStep depth' (pre ++ encodePolicy p ++ post) (pre.size + (encodePolicy p).size))
        let kind ← requireField "Policy" "kind" kind?
        pure ({ queries, kind } : Policy)) = .ok p
      rw [hrun]; cases p; rfl

theorem policy_roundtrip (p : Policy) (limits : DecodeLimits := {})
    (hfit : PolicyFits limits.maxDepth p)
    (hlim : (encodePolicy p).size ≤ limits.maxMessageSize) :
    decodePolicy (encodePolicy p) limits = .ok p :=
  decodeTopLevel_of_slice limits _ _ p hlim (decodePolicySlice_encodePolicy _ _ _ p hfit)

/-! ### 5. `Block`, `AuthorizerPolicies`, and `ThirdPartyBlockRequest` Round-Trips -/

private def blockStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (acc : Block) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError (Block × Nat) :=
  match fn with
  | 1 => do
      let (s, next) ← decodeStringField buf fn wt cur endPos
      pure ({ acc with symbols := acc.symbols.push s }, next)
  | 2 => do
      let (c, next) ← decodeStringField buf fn wt cur endPos
      pure ({ acc with context := some c }, next)
  | 3 => do
      let (v, next) ← decodeUInt32Field buf fn wt cur endPos
      pure ({ acc with version := some v }, next)
  | 4 => do
      let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
      pure ({ acc with facts := acc.facts.push f }, next)
  | 5 => do
      let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
      pure ({ acc with rules := acc.rules.push r }, next)
  | 6 => do
      let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
      pure ({ acc with checks := acc.checks.push c }, next)
  | 7 => do
      let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
      pure ({ acc with scope := acc.scope.push s }, next)
  | 8 => do
      let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
      pure ({ acc with publicKeys := acc.publicKeys.push pk }, next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (acc, next)

theorem decodeBlockSlice_encodeBlock (depth : Nat) (pre post : ByteArray) (b : Block)
    (hfit : BlockFits depth b) :
    decodeBlockSlice depth (pre ++ encodeBlock b ++ post) pre.size
      (pre.size + (encodeBlock b).size) = .ok b := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨⟨hdf, hdr, hdc⟩, hsz⟩
      let s1 := b.symbols.toList.foldl (fun acc s => acc ++ fieldString 1 s) ByteArray.empty
      let s2 := match b.context with | none => s1 | some c => s1 ++ fieldString 2 c
      let s3 := match b.version with | none => s2 | some v => s2 ++ fieldUInt32 3 v
      let s4 := b.facts.toList.foldl (fun acc f => acc ++ fieldMessage 4 (encodeFact f)) s3
      let s5 := b.rules.toList.foldl (fun acc r => acc ++ fieldMessage 5 (encodeRule r)) s4
      let s6 := b.checks.toList.foldl (fun acc c => acc ++ fieldMessage 6 (encodeCheck c)) s5
      let s7 := b.scope.toList.foldl (fun acc s => acc ++ fieldMessage 7 (encodeScope s)) s6
      let s8 := b.publicKeys.toList.foldl (fun acc pk => acc ++ fieldMessage 8 (encodePublicKey pk)) s7
      have henc : encodeBlock b = s8 := by
        simp [encodeBlock, s1, s2, s3, s4, s5, s6, s7, s8, ← Array.foldl_toList]; rfl
      have hs8 : s8.size < UInt64.size := henc ▸ hsz
      have hs7 : s7.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s7 _) hs8
      have hs6 : s6.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s6 _) hs7
      have hs5 : s5.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s5 _) hs6
      have hs4 : s4.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s4 _) hs5
      have hs3 : s3.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s3 _) hs4
      have hs2 : s2.size < UInt64.size := by
        cases hv : b.version with
        | none => simpa [s3, hv] using hs3
        | some v => simp only [s3, hv, ByteArray.size_append] at hs3; omega
      have hs1 : s1.size < UInt64.size := by
        cases hc : b.context with
        | none => simpa [s2, hc] using hs2
        | some c => simp only [s2, hc, ByteArray.size_append] at hs2; omega
      have h1 := decodeFields_repeatedString (blockStep depth') 1 (by decide) (by decide)
        (fun acc s => { acc with symbols := acc.symbols.push s }) (fun _ _ _ _ => rfl)
        b.symbols.toList (fun s hs => size_lt_of_foldl_str 1 ByteArray.empty b.symbols.toList hs hs1)
        ByteArray.empty {} {} (Advances.refl (blockStep depth') {})
      rw [foldl_field_push (fun a : Block => a.symbols) (fun a x => { a with symbols := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h1
      simp only [Array.empty_append, Array.toArray_toList] at h1
      have h2 := decodeFields_opt (blockStep depth') s1 (fieldString 2) b.context
        {} { symbols := b.symbols } (fun a c => { a with context := c }) h1 rfl
        (fun c hc => by
          have hcz : c.toUTF8.size < UInt64.size := by
            simp only [s2, hc, ByteArray.size_append] at hs2
            have := size_le_fieldString 2 c; omega
          exact Advances.fieldString (blockStep depth') 2 c (by decide) (by decide) hcz
            _ _ (fun a x => { a with context := some x }) rfl (fun _ _ _ _ => rfl))
      have h2' : Advances (blockStep depth') s2 {} { symbols := b.symbols, context := b.context } := by
        cases h : b.context <;> simpa [s2, h] using h2
      have h3 := decodeFields_opt (blockStep depth') s2 (fieldUInt32 3) b.version
        {} { symbols := b.symbols, context := b.context } (fun a v => { a with version := v }) h2' rfl
        (fun v _ => Advances.fieldUInt32 (blockStep depth') 3 v (by decide) (by decide)
          _ _ (fun a x => { a with version := some x }) rfl (fun _ _ _ _ => rfl))
      have h3' : Advances (blockStep depth') s3 {}
          { symbols := b.symbols, context := b.context, version := b.version } := by
        cases h : b.version <;> simpa [s3, h] using h3
      have h4 := decodeFields_repeatedSubmessage (blockStep depth') 4 (by decide) (by decide)
        encodeFact (decodeFactSlice depth') (fun a f => { a with facts := a.facts.push f })
        (fun _ _ _ _ => rfl) (FactFits depth')
        (fun f p1 p2 hf => ⟨hf.2, decodeFactSlice_encodeFact depth' p1 p2 f hf⟩)
        b.facts.toList (fun f hf => ⟨hdf f hf, size_lt_of_foldl_msg 4 encodeFact s3 b.facts.toList hf hs4⟩)
        s3 {} { symbols := b.symbols, context := b.context, version := b.version } h3'
      rw [foldl_field_push (fun a : Block => a.facts) (fun a x => { a with facts := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h4
      simp only [Array.empty_append, Array.toArray_toList] at h4
      have h5 := decodeFields_repeatedSubmessage (blockStep depth') 5 (by decide) (by decide)
        encodeRule (decodeRuleSlice depth') (fun a r => { a with rules := a.rules.push r })
        (fun _ _ _ _ => rfl) (RuleFits depth')
        (fun r p1 p2 hr => ⟨hr.2, decodeRuleSlice_encodeRule depth' p1 p2 r hr⟩)
        b.rules.toList (fun r hr => ⟨hdr r hr, size_lt_of_foldl_msg 5 encodeRule s4 b.rules.toList hr hs5⟩)
        s4 {} { symbols := b.symbols, context := b.context, version := b.version, facts := b.facts } h4
      rw [foldl_field_push (fun a : Block => a.rules) (fun a x => { a with rules := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h5
      simp only [Array.empty_append, Array.toArray_toList] at h5
      have h6 := decodeFields_repeatedSubmessage (blockStep depth') 6 (by decide) (by decide)
        encodeCheck (decodeCheckSlice depth') (fun a c => { a with checks := a.checks.push c })
        (fun _ _ _ _ => rfl) (CheckFits depth')
        (fun c p1 p2 hc => ⟨hc.2, decodeCheckSlice_encodeCheck depth' p1 p2 c hc⟩)
        b.checks.toList (fun c hc => ⟨hdc c hc, size_lt_of_foldl_msg 6 encodeCheck s5 b.checks.toList hc hs6⟩)
        s5 {} { symbols := b.symbols, context := b.context, version := b.version, facts := b.facts, rules := b.rules } h5
      rw [foldl_field_push (fun a : Block => a.checks) (fun a x => { a with checks := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h6
      simp only [Array.empty_append, Array.toArray_toList] at h6
      have h7 := decodeFields_repeatedSubmessage (blockStep depth') 7 (by decide) (by decide)
        encodeScope (decodeScopeSlice depth') (fun a s => { a with scope := a.scope.push s })
        (fun _ _ _ _ => rfl) (fun _ => True)
        (fun s p1 p2 _ => ⟨encodeScope_size_lt s, decodeScopeSlice_encodeScope depth' p1 p2 s⟩)
        b.scope.toList (fun _ _ => trivial)
        s6 {} { symbols := b.symbols, context := b.context, version := b.version, facts := b.facts, rules := b.rules, checks := b.checks } h6
      rw [foldl_field_push (fun a : Block => a.scope) (fun a x => { a with scope := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h7
      simp only [Array.empty_append, Array.toArray_toList] at h7
      have h8 := decodeFields_repeatedSubmessage (blockStep depth') 8 (by decide) (by decide)
        encodePublicKey (decodePublicKeySlice depth') (fun a pk => { a with publicKeys := a.publicKeys.push pk })
        (fun _ _ _ _ => rfl) (fun pk => (encodePublicKey pk).size < UInt64.size)
        (fun pk p1 p2 hpk => ⟨hpk, decodePublicKeySlice_encodePublicKey depth' p1 p2 pk
          (Nat.lt_of_le_of_lt (size_le_encodePublicKey pk) hpk)⟩)
        b.publicKeys.toList (fun pk hpk => size_lt_of_foldl_msg 8 encodePublicKey s7 b.publicKeys.toList hpk hs8)
        s7 {} { symbols := b.symbols, context := b.context, version := b.version, facts := b.facts, rules := b.rules, checks := b.checks, scope := b.scope } h7
      rw [foldl_field_push (fun a : Block => a.publicKeys) (fun a x => { a with publicKeys := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h8
      simp only [Array.empty_append, Array.toArray_toList] at h8
      have hrun := h8.run pre post
      have hrun' : decodeFields (pre ++ s8 ++ post) pre.size (pre.size + s8.size) {}
          (blockStep depth' (pre ++ s8 ++ post) (pre.size + s8.size)) =
          .ok { symbols := b.symbols, context := b.context, version := b.version, facts := b.facts,
                rules := b.rules, checks := b.checks, scope := b.scope, publicKeys := b.publicKeys } := hrun
      rw [← henc] at hrun'
      unfold decodeBlockSlice
      change decodeFields (pre ++ encodeBlock b ++ post) pre.size
        (pre.size + (encodeBlock b).size) {}
        (blockStep depth' (pre ++ encodeBlock b ++ post) (pre.size + (encodeBlock b).size)) = .ok b
      rw [hrun']

theorem block_roundtrip (b : Block) (limits : DecodeLimits := {})
    (hfit : BlockFits limits.maxDepth b)
    (hlim : (encodeBlock b).size ≤ limits.maxMessageSize) :
    decodeBlock (encodeBlock b) limits = .ok b :=
  decodeTopLevel_of_slice limits _ _ b hlim (decodeBlockSlice_encodeBlock _ _ _ b hfit)

theorem encodeBlock_injective (b₁ b₂ : Block)
    (h₁ : (encodeBlock b₁).size < UInt64.size)
    (h₂ : (encodeBlock b₂).size < UInt64.size)
    (heq : encodeBlock b₁ = encodeBlock b₂) : b₁ = b₂ := by
  obtain ⟨d₁, hd₁⟩ := blockDepthFits_exists b₁
  obtain ⟨d₂, hd₂⟩ := blockDepthFits_exists b₂
  let d := max d₁ d₂
  exact injective_of_slice_roundtrip (d := d)
    (decodeBlockSlice_encodeBlock d _ _ b₁ ⟨hd₁.mono (Nat.le_max_left _ _), h₁⟩)
    (decodeBlockSlice_encodeBlock d _ _ b₂ ⟨hd₂.mono (Nat.le_max_right _ _), h₂⟩) heq

private def authPolStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (acc : AuthorizerPolicies) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError (AuthorizerPolicies × Nat) :=
  match fn with
  | 1 => do
      let (s, next) ← decodeStringField buf fn wt cur endPos
      pure ({ acc with symbols := acc.symbols.push s }, next)
  | 2 => do
      let (v, next) ← decodeUInt32Field buf fn wt cur endPos
      pure ({ acc with version := some v }, next)
  | 3 => do
      let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
      pure ({ acc with facts := acc.facts.push f }, next)
  | 4 => do
      let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
      pure ({ acc with rules := acc.rules.push r }, next)
  | 5 => do
      let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
      pure ({ acc with checks := acc.checks.push c }, next)
  | 6 => do
      let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePolicySlice depth')
      pure ({ acc with policies := acc.policies.push p }, next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (acc, next)

theorem decodeAuthorizerPoliciesSlice_encodeAuthorizerPolicies (depth : Nat)
    (pre post : ByteArray) (ap : AuthorizerPolicies)
    (hfit : AuthorizerPoliciesFits depth ap) :
    decodeAuthorizerPoliciesSlice depth (pre ++ encodeAuthorizerPolicies ap ++ post) pre.size
      (pre.size + (encodeAuthorizerPolicies ap).size) = .ok ap := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨⟨hdf, hdr, hdc, hdp⟩, hsz⟩
      let s1 := ap.symbols.toList.foldl (fun acc s => acc ++ fieldString 1 s) ByteArray.empty
      let s2 := match ap.version with | none => s1 | some v => s1 ++ fieldUInt32 2 v
      let s3 := ap.facts.toList.foldl (fun acc f => acc ++ fieldMessage 3 (encodeFact f)) s2
      let s4 := ap.rules.toList.foldl (fun acc r => acc ++ fieldMessage 4 (encodeRule r)) s3
      let s5 := ap.checks.toList.foldl (fun acc c => acc ++ fieldMessage 5 (encodeCheck c)) s4
      let s6 := ap.policies.toList.foldl (fun acc p => acc ++ fieldMessage 6 (encodePolicy p)) s5
      have henc : encodeAuthorizerPolicies ap = s6 := by
        simp [encodeAuthorizerPolicies, s1, s2, s3, s4, s5, s6, ← Array.foldl_toList]; rfl
      have hs6 : s6.size < UInt64.size := henc ▸ hsz
      have hs5 : s5.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s5 _) hs6
      have hs4 : s4.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s4 _) hs5
      have hs3 : s3.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s3 _) hs4
      have hs2 : s2.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s2 _) hs3
      have hs1 : s1.size < UInt64.size := by
        cases hv : ap.version with
        | none => simpa [s2, hv] using hs2
        | some v => simp only [s2, hv, ByteArray.size_append] at hs2; omega
      have h1 := decodeFields_repeatedString (authPolStep depth') 1 (by decide) (by decide)
        (fun acc s => { acc with symbols := acc.symbols.push s }) (fun _ _ _ _ => rfl)
        ap.symbols.toList (fun s hs => size_lt_of_foldl_str 1 ByteArray.empty ap.symbols.toList hs hs1)
        ByteArray.empty {} {} (Advances.refl (authPolStep depth') {})
      rw [foldl_field_push (fun a : AuthorizerPolicies => a.symbols) (fun a x => { a with symbols := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h1
      simp only [Array.empty_append, Array.toArray_toList] at h1
      have h2 := decodeFields_opt (authPolStep depth') s1 (fieldUInt32 2) ap.version
        {} { symbols := ap.symbols } (fun a v => { a with version := v }) h1 rfl
        (fun v _ => Advances.fieldUInt32 (authPolStep depth') 2 v (by decide) (by decide)
          _ _ (fun a x => { a with version := some x }) rfl (fun _ _ _ _ => rfl))
      have h2' : Advances (authPolStep depth') s2 {} { symbols := ap.symbols, version := ap.version } := by
        cases h : ap.version <;> simpa [s2, h] using h2
      have h3 := decodeFields_repeatedSubmessage (authPolStep depth') 3 (by decide) (by decide)
        encodeFact (decodeFactSlice depth') (fun a f => { a with facts := a.facts.push f })
        (fun _ _ _ _ => rfl) (FactFits depth')
        (fun f p1 p2 hf => ⟨hf.2, decodeFactSlice_encodeFact depth' p1 p2 f hf⟩)
        ap.facts.toList (fun f hf => ⟨hdf f hf, size_lt_of_foldl_msg 3 encodeFact s2 ap.facts.toList hf hs3⟩)
        s2 {} { symbols := ap.symbols, version := ap.version } h2'
      rw [foldl_field_push (fun a : AuthorizerPolicies => a.facts) (fun a x => { a with facts := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h3
      simp only [Array.empty_append, Array.toArray_toList] at h3
      have h4 := decodeFields_repeatedSubmessage (authPolStep depth') 4 (by decide) (by decide)
        encodeRule (decodeRuleSlice depth') (fun a r => { a with rules := a.rules.push r })
        (fun _ _ _ _ => rfl) (RuleFits depth')
        (fun r p1 p2 hr => ⟨hr.2, decodeRuleSlice_encodeRule depth' p1 p2 r hr⟩)
        ap.rules.toList (fun r hr => ⟨hdr r hr, size_lt_of_foldl_msg 4 encodeRule s3 ap.rules.toList hr hs4⟩)
        s3 {} { symbols := ap.symbols, version := ap.version, facts := ap.facts } h3
      rw [foldl_field_push (fun a : AuthorizerPolicies => a.rules) (fun a x => { a with rules := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h4
      simp only [Array.empty_append, Array.toArray_toList] at h4
      have h5 := decodeFields_repeatedSubmessage (authPolStep depth') 5 (by decide) (by decide)
        encodeCheck (decodeCheckSlice depth') (fun a c => { a with checks := a.checks.push c })
        (fun _ _ _ _ => rfl) (CheckFits depth')
        (fun c p1 p2 hc => ⟨hc.2, decodeCheckSlice_encodeCheck depth' p1 p2 c hc⟩)
        ap.checks.toList (fun c hc => ⟨hdc c hc, size_lt_of_foldl_msg 5 encodeCheck s4 ap.checks.toList hc hs5⟩)
        s4 {} { symbols := ap.symbols, version := ap.version, facts := ap.facts, rules := ap.rules } h4
      rw [foldl_field_push (fun a : AuthorizerPolicies => a.checks) (fun a x => { a with checks := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h5
      simp only [Array.empty_append, Array.toArray_toList] at h5
      have h6 := decodeFields_repeatedSubmessage (authPolStep depth') 6 (by decide) (by decide)
        encodePolicy (decodePolicySlice depth') (fun a p => { a with policies := a.policies.push p })
        (fun _ _ _ _ => rfl) (PolicyFits depth')
        (fun p p1 p2 hp => ⟨hp.2, decodePolicySlice_encodePolicy depth' p1 p2 p hp⟩)
        ap.policies.toList (fun p hp => ⟨hdp p hp, size_lt_of_foldl_msg 6 encodePolicy s5 ap.policies.toList hp hs6⟩)
        s5 {} { symbols := ap.symbols, version := ap.version, facts := ap.facts, rules := ap.rules, checks := ap.checks } h5
      rw [foldl_field_push (fun a : AuthorizerPolicies => a.policies) (fun a x => { a with policies := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h6
      simp only [Array.empty_append, Array.toArray_toList] at h6
      have hrun := h6.run pre post
      have hrun' : decodeFields (pre ++ s6 ++ post) pre.size (pre.size + s6.size) {}
          (authPolStep depth' (pre ++ s6 ++ post) (pre.size + s6.size)) =
          .ok { symbols := ap.symbols, version := ap.version, facts := ap.facts,
                rules := ap.rules, checks := ap.checks, policies := ap.policies } := hrun
      rw [← henc] at hrun'
      unfold decodeAuthorizerPoliciesSlice
      change decodeFields (pre ++ encodeAuthorizerPolicies ap ++ post) pre.size
        (pre.size + (encodeAuthorizerPolicies ap).size) {}
        (authPolStep depth' (pre ++ encodeAuthorizerPolicies ap ++ post)
          (pre.size + (encodeAuthorizerPolicies ap).size)) = .ok ap
      rw [hrun']

theorem authorizerPolicies_roundtrip (ap : AuthorizerPolicies) (limits : DecodeLimits := {})
    (hfit : AuthorizerPoliciesFits limits.maxDepth ap)
    (hlim : (encodeAuthorizerPolicies ap).size ≤ limits.maxMessageSize) :
    decodeAuthorizerPolicies (encodeAuthorizerPolicies ap) limits = .ok ap :=
  decodeTopLevel_of_slice limits _ _ ap hlim
    (decodeAuthorizerPoliciesSlice_encodeAuthorizerPolicies _ _ _ ap hfit)

private def tpReqStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option PublicKey × Array PublicKey × Option ByteArray)
    (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError ((Option PublicKey × Array PublicKey × Option ByteArray) × Nat) :=
  let (lp, lps, ps) := st
  match fn with
  | 1 => do
      let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
      pure ((some pk, lps, ps), next)
  | 2 => do
      let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
      pure ((lp, lps.push pk, ps), next)
  | 3 => do
      let (bs, next) ← decodeBytesField buf fn wt cur endPos
      pure ((lp, lps, some bs), next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure ((lp, lps, ps), next)

theorem decodeThirdPartyBlockRequestSlice_encodeThirdPartyBlockRequest (depth : Nat)
    (pre post : ByteArray) (req : ThirdPartyBlockRequest)
    (hfit : ThirdPartyBlockRequestFits depth req) :
    decodeThirdPartyBlockRequestSlice depth (pre ++ encodeThirdPartyBlockRequest req ++ post) pre.size
      (pre.size + (encodeThirdPartyBlockRequest req).size) = .ok req := by
  obtain ⟨depth', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hfit.1; omega : depth ≠ 0)
  have hsz := hfit.2
  let s1 := match req.legacyPreviousKey with
    | none => ByteArray.empty | some pk => fieldMessage 1 (encodePublicKey pk)
  let s2 := req.legacyPublicKeys.toList.foldl (fun acc pk => acc ++ fieldMessage 2 (encodePublicKey pk)) s1
  let s3 := s2 ++ fieldBytes 3 req.previousSignature
  have henc : encodeThirdPartyBlockRequest req = s3 := by
    simp [encodeThirdPartyBlockRequest, s1, s2, s3, ← Array.foldl_toList]; rfl
  have hs3 : s3.size < UInt64.size := henc ▸ hsz
  have hs2 : s2.size < UInt64.size := by dsimp only [s3] at hs3; simp only [ByteArray.size_append] at hs3; omega
  have hs1 : s1.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s1 _) hs2
  have hps : req.previousSignature.size < UInt64.size := by
    dsimp only [s3] at hs3; simp only [ByteArray.size_append] at hs3
    have := size_le_fieldBytes 3 req.previousSignature; omega
  have h1 := decodeFields_opt (tpReqStep depth') ByteArray.empty
    (fun pk => fieldMessage 1 (encodePublicKey pk)) req.legacyPreviousKey
    (none, #[], none) (none, #[], none) (fun st pk => (pk, st.2.1, st.2.2))
    (Advances.refl (tpReqStep depth') (none, #[], none)) rfl
    (fun pk hpk => by
      have hpksz : (encodePublicKey pk).size < UInt64.size := by
        simp only [s1, hpk] at hs1
        exact Nat.lt_of_le_of_lt (size_le_fieldMessage 1 _) hs1
      exact Advances.fieldMessage (tpReqStep depth') 1 (encodePublicKey pk) (by decide) (by decide)
        (decodePublicKeySlice depth') pk hpksz
        (fun p1 p2 => decodePublicKeySlice_encodePublicKey depth' p1 p2 pk
          (Nat.lt_of_le_of_lt (size_le_encodePublicKey pk) hpksz))
        _ _ (fun st x => (some x, st.2.1, st.2.2)) rfl (fun _ _ _ _ => rfl))
  have h1' : Advances (tpReqStep depth') s1 (none, #[], none) (req.legacyPreviousKey, #[], none) := by
    cases h : req.legacyPreviousKey <;> simpa [s1, h] using h1
  have h2 := decodeFields_repeatedSubmessage (tpReqStep depth') 2 (by decide) (by decide)
    encodePublicKey (decodePublicKeySlice depth') (fun st pk => (st.1, st.2.1.push pk, st.2.2))
    (fun _ _ _ _ => rfl) (fun pk => (encodePublicKey pk).size < UInt64.size)
    (fun pk p1 p2 hpk => ⟨hpk, decodePublicKeySlice_encodePublicKey depth' p1 p2 pk
      (Nat.lt_of_le_of_lt (size_le_encodePublicKey pk) hpk)⟩)
    req.legacyPublicKeys.toList
    (fun pk hpk => size_lt_of_foldl_msg 2 encodePublicKey s1 req.legacyPublicKeys.toList hpk hs2)
    s1 (none, #[], none) (req.legacyPreviousKey, #[], none) h1'
  rw [foldl_field_push (fun st => st.2.1) (fun st a => (st.1, a, st.2.2))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h2
  simp only [Array.empty_append, Array.toArray_toList] at h2
  have h3 := Advances.fieldBytes (tpReqStep depth') 3 req.previousSignature (by decide) (by decide) hps
    (req.legacyPreviousKey, req.legacyPublicKeys, none)
    (req.legacyPreviousKey, req.legacyPublicKeys, some req.previousSignature)
    (fun st bs => (st.1, st.2.1, some bs)) rfl (fun _ _ _ _ => rfl)
  have hrun := (h2.trans h3).run pre post
  have hrun' : decodeFields (pre ++ s3 ++ post) pre.size (pre.size + s3.size) (none, #[], none)
      (tpReqStep depth' (pre ++ s3 ++ post) (pre.size + s3.size)) =
      .ok (req.legacyPreviousKey, req.legacyPublicKeys, some req.previousSignature) := hrun
  rw [← henc] at hrun'
  unfold decodeThirdPartyBlockRequestSlice
  change (do
    let (lpk?, lpks, prevSig?) ← decodeFields (pre ++ encodeThirdPartyBlockRequest req ++ post) pre.size
      (pre.size + (encodeThirdPartyBlockRequest req).size) (none, #[], none)
      (tpReqStep depth' (pre ++ encodeThirdPartyBlockRequest req ++ post)
        (pre.size + (encodeThirdPartyBlockRequest req).size))
    let previousSignature ← requireField "ThirdPartyBlockRequest" "previousSignature" prevSig?
    pure ({ legacyPreviousKey := lpk?, legacyPublicKeys := lpks, previousSignature } : ThirdPartyBlockRequest)) = .ok req
  rw [hrun']; cases req; rfl

theorem thirdPartyBlockRequest_roundtrip (req : ThirdPartyBlockRequest) (limits : DecodeLimits := {})
    (hfit : ThirdPartyBlockRequestFits limits.maxDepth req)
    (hlim : (encodeThirdPartyBlockRequest req).size ≤ limits.maxMessageSize) :
    decodeThirdPartyBlockRequest (encodeThirdPartyBlockRequest req) limits = .ok req :=
  decodeTopLevel_of_slice limits _ _ req hlim
    (decodeThirdPartyBlockRequestSlice_encodeThirdPartyBlockRequest _ _ _ req hfit)

/-! ### 6. Authorizer Snapshot Round-Trips -/

private def runLimitsStep (depth : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option UInt64 × Option UInt64 × Option UInt64 × Option UInt64)
    (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError ((Option UInt64 × Option UInt64 × Option UInt64 × Option UInt64) × Nat) :=
  let (f, i, t, s) := st
  match fn with
  | 1 => do let (v, next) ← decodeVarintField buf fn wt cur endPos; pure ((some v, i, t, s), next)
  | 2 => do let (v, next) ← decodeVarintField buf fn wt cur endPos; pure ((f, some v, t, s), next)
  | 3 => do let (v, next) ← decodeVarintField buf fn wt cur endPos; pure ((f, i, some v, s), next)
  | 4 => do let (v, next) ← decodeVarintField buf fn wt cur endPos; pure ((f, i, t, some v), next)
  | _ => do let next ← skipField depth buf fn wt cur endPos; pure ((f, i, t, s), next)

theorem decodeRunLimitsSlice_encodeRunLimits (depth : Nat) (pre post : ByteArray) (l : RunLimits) :
    decodeRunLimitsSlice depth (pre ++ encodeRunLimits l ++ post) pre.size
      (pre.size + (encodeRunLimits l).size) = .ok l := by
  let s3 := fieldVarint 1 l.maxFacts ++ fieldVarint 2 l.maxIterations ++ fieldVarint 3 l.maxTimeMs
  have h1 := Advances.fieldVarint (runLimitsStep depth) 1 l.maxFacts (by decide) (by decide)
    (none, none, none, none) (some l.maxFacts, none, none, none)
    (fun st v => (some v, st.2.1, st.2.2.1, st.2.2.2)) rfl (fun _ _ _ _ => rfl)
  have h2 := Advances.fieldVarint (runLimitsStep depth) 2 l.maxIterations (by decide) (by decide)
    (some l.maxFacts, none, none, none) (some l.maxFacts, some l.maxIterations, none, none)
    (fun st v => (st.1, some v, st.2.2.1, st.2.2.2)) rfl (fun _ _ _ _ => rfl)
  have h3 := Advances.fieldVarint (runLimitsStep depth) 3 l.maxTimeMs (by decide) (by decide)
    (some l.maxFacts, some l.maxIterations, none, none)
    (some l.maxFacts, some l.maxIterations, some l.maxTimeMs, none)
    (fun st v => (st.1, st.2.1, some v, st.2.2.2)) rfl (fun _ _ _ _ => rfl)
  have h4 := decodeFields_opt (runLimitsStep depth) s3 (fieldVarint 4) l.maxSteps
    (none, none, none, none) (some l.maxFacts, some l.maxIterations, some l.maxTimeMs, none)
    (fun st v => (st.1, st.2.1, st.2.2.1, v)) ((h1.trans h2).trans h3) rfl
    (fun s _ => Advances.fieldVarint (runLimitsStep depth) 4 s (by decide) (by decide)
      _ _ (fun st v => (st.1, st.2.1, st.2.2.1, some v)) rfl (fun _ _ _ _ => rfl))
  have hrun := h4.run pre post
  have hrun' : decodeFields (pre ++ encodeRunLimits l ++ post) pre.size
      (pre.size + (encodeRunLimits l).size) (none, none, none, none)
      (runLimitsStep depth (pre ++ encodeRunLimits l ++ post) (pre.size + (encodeRunLimits l).size)) =
      .ok (some l.maxFacts, some l.maxIterations, some l.maxTimeMs, l.maxSteps) := by
    cases hs : l.maxSteps <;> simpa [encodeRunLimits, s3, hs] using hrun
  unfold decodeRunLimitsSlice
  change (do
    let (mf?, mi?, mt?, ms?) ← decodeFields (pre ++ encodeRunLimits l ++ post) pre.size
      (pre.size + (encodeRunLimits l).size) (none, none, none, none)
      (runLimitsStep depth (pre ++ encodeRunLimits l ++ post) (pre.size + (encodeRunLimits l).size))
    let maxFacts ← requireField "RunLimits" "maxFacts" mf?
    let maxIterations ← requireField "RunLimits" "maxIterations" mi?
    let maxTimeMs ← requireField "RunLimits" "maxTime" mt?
    pure ({ maxFacts, maxIterations, maxTimeMs, maxSteps := ms? } : RunLimits)) = .ok l
  rw [hrun']; cases l; rfl

theorem runLimits_roundtrip (l : RunLimits) (limits : DecodeLimits := {})
    (hlim : (encodeRunLimits l).size ≤ limits.maxMessageSize) :
    decodeRunLimits (encodeRunLimits l) limits = .ok l :=
  decodeTopLevel_of_slice limits _ _ l hlim (decodeRunLimitsSlice_encodeRunLimits _ _ _ l)

private def genFactsStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (acc : GeneratedFacts) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError (GeneratedFacts × Nat) :=
  match fn with
  | 1 => do
      let (o, next) ← decodeSubmessage buf fn wt cur endPos (decodeOriginSlice depth')
      pure ({ acc with origins := acc.origins.push o }, next)
  | 2 => do
      let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
      pure ({ acc with facts := acc.facts.push f }, next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (acc, next)

theorem decodeGeneratedFactsSlice_encodeGeneratedFacts (depth : Nat)
    (pre post : ByteArray) (gf : GeneratedFacts) (hfit : GeneratedFactsFits depth gf) :
    decodeGeneratedFactsSlice depth (pre ++ encodeGeneratedFacts gf ++ post) pre.size
      (pre.size + (encodeGeneratedFacts gf).size) = .ok gf := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨⟨hdo, hdf⟩, hsz⟩
      let s1 := gf.origins.toList.foldl (fun acc o => acc ++ fieldMessage 1 (encodeOrigin o)) ByteArray.empty
      let s2 := gf.facts.toList.foldl (fun acc f => acc ++ fieldMessage 2 (encodeFact f)) s1
      have henc : encodeGeneratedFacts gf = s2 := by
        simp [encodeGeneratedFacts, s1, s2, ← Array.foldl_toList]
      have hs2 : s2.size < UInt64.size := henc ▸ hsz
      have h1 := decodeFields_repeatedSubmessage (genFactsStep depth') 1 (by decide) (by decide)
        encodeOrigin (decodeOriginSlice depth') (fun a o => { a with origins := a.origins.push o })
        (fun _ _ _ _ => rfl) (fun o => 1 ≤ depth' ∧ o.fitsUInt32 = true)
        (fun o p1 p2 ⟨hd1, ho⟩ => ⟨encodeOrigin_size_lt o, decodeOriginSlice_encodeOrigin depth' p1 p2 o hd1 ho⟩)
        gf.origins.toList hdo ByteArray.empty {} {} (Advances.refl (genFactsStep depth') {})
      rw [foldl_field_push (fun a : GeneratedFacts => a.origins) (fun a x => { a with origins := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h1
      simp only [Array.empty_append, Array.toArray_toList] at h1
      have h2 := decodeFields_repeatedSubmessage (genFactsStep depth') 2 (by decide) (by decide)
        encodeFact (decodeFactSlice depth') (fun a f => { a with facts := a.facts.push f })
        (fun _ _ _ _ => rfl) (FactFits depth')
        (fun f p1 p2 hf => ⟨hf.2, decodeFactSlice_encodeFact depth' p1 p2 f hf⟩)
        gf.facts.toList (fun f hf => ⟨hdf f hf, size_lt_of_foldl_msg 2 encodeFact s1 gf.facts.toList hf hs2⟩)
        s1 {} { origins := gf.origins } h1
      rw [foldl_field_push (fun a : GeneratedFacts => a.facts) (fun a x => { a with facts := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h2
      simp only [Array.empty_append, Array.toArray_toList] at h2
      have hrun := h2.run pre post
      have hrun' : decodeFields (pre ++ s2 ++ post) pre.size (pre.size + s2.size) {}
          (genFactsStep depth' (pre ++ s2 ++ post) (pre.size + s2.size)) =
          .ok { origins := gf.origins, facts := gf.facts } := hrun
      rw [← henc] at hrun'
      unfold decodeGeneratedFactsSlice
      change decodeFields (pre ++ encodeGeneratedFacts gf ++ post) pre.size
        (pre.size + (encodeGeneratedFacts gf).size) {}
        (genFactsStep depth' (pre ++ encodeGeneratedFacts gf ++ post)
          (pre.size + (encodeGeneratedFacts gf).size)) = .ok gf
      rw [hrun']

theorem generatedFacts_roundtrip (gf : GeneratedFacts) (limits : DecodeLimits := {})
    (hfit : GeneratedFactsFits limits.maxDepth gf)
    (hlim : (encodeGeneratedFacts gf).size ≤ limits.maxMessageSize) :
    decodeGeneratedFacts (encodeGeneratedFacts gf) limits = .ok gf :=
  decodeTopLevel_of_slice limits _ _ gf hlim
    (decodeGeneratedFactsSlice_encodeGeneratedFacts _ _ _ gf hfit)

private def snapBlockStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (acc : SnapshotBlock) (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError (SnapshotBlock × Nat) :=
  match fn with
  | 1 => do
      let (c, next) ← decodeStringField buf fn wt cur endPos
      pure ({ acc with context := some c }, next)
  | 2 => do
      let (v, next) ← decodeUInt32Field buf fn wt cur endPos
      pure ({ acc with version := some v }, next)
  | 3 => do
      let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
      pure ({ acc with facts := acc.facts.push f }, next)
  | 4 => do
      let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
      pure ({ acc with rules := acc.rules.push r }, next)
  | 5 => do
      let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
      pure ({ acc with checks := acc.checks.push c }, next)
  | 6 => do
      let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
      pure ({ acc with scope := acc.scope.push s }, next)
  | 7 => do
      let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
      pure ({ acc with externalKey := some pk }, next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure (acc, next)

theorem decodeSnapshotBlockSlice_encodeSnapshotBlock (depth : Nat)
    (pre post : ByteArray) (sb : SnapshotBlock) (hfit : SnapshotBlockFits depth sb) :
    decodeSnapshotBlockSlice depth (pre ++ encodeSnapshotBlock sb ++ post) pre.size
      (pre.size + (encodeSnapshotBlock sb).size) = .ok sb := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨⟨hdf, hdr, hdc⟩, hsz⟩
      let s1 := match sb.context with | none => ByteArray.empty | some c => fieldString 1 c
      let s2 := match sb.version with | none => s1 | some v => s1 ++ fieldUInt32 2 v
      let s3 := sb.facts.toList.foldl (fun acc f => acc ++ fieldMessage 3 (encodeFact f)) s2
      let s4 := sb.rules.toList.foldl (fun acc r => acc ++ fieldMessage 4 (encodeRule r)) s3
      let s5 := sb.checks.toList.foldl (fun acc c => acc ++ fieldMessage 5 (encodeCheck c)) s4
      let s6 := sb.scope.toList.foldl (fun acc s => acc ++ fieldMessage 6 (encodeScope s)) s5
      let s7 := match sb.externalKey with | none => s6 | some pk => s6 ++ fieldMessage 7 (encodePublicKey pk)
      have henc : encodeSnapshotBlock sb = s7 := by
        simp [encodeSnapshotBlock, s1, s2, s3, s4, s5, s6, s7, ← Array.foldl_toList]; rfl
      have hs7 : s7.size < UInt64.size := henc ▸ hsz
      have hs6 : s6.size < UInt64.size := by
        cases hk : sb.externalKey with
        | none => simpa [s7, hk] using hs7
        | some pk => simp only [s7, hk, ByteArray.size_append] at hs7; omega
      have hs5 : s5.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s5 _) hs6
      have hs4 : s4.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s4 _) hs5
      have hs3 : s3.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s3 _) hs4
      have hs2 : s2.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s2 _) hs3
      have hs1 : s1.size < UInt64.size := by
        cases hv : sb.version with
        | none => simpa [s2, hv] using hs2
        | some v => simp only [s2, hv, ByteArray.size_append] at hs2; omega
      have h1 := decodeFields_opt (snapBlockStep depth') ByteArray.empty (fieldString 1) sb.context
        {} {} (fun a c => { a with context := c }) (Advances.refl (snapBlockStep depth') {}) rfl
        (fun c hc => by
          have hcz : c.toUTF8.size < UInt64.size := by
            simp only [s1, hc] at hs1
            exact Nat.lt_of_le_of_lt (size_le_fieldString 1 c) hs1
          exact Advances.fieldString (snapBlockStep depth') 1 c (by decide) (by decide) hcz
            _ _ (fun a x => { a with context := some x }) rfl (fun _ _ _ _ => rfl))
      have h1' : Advances (snapBlockStep depth') s1 {} { context := sb.context } := by
        cases h : sb.context <;> simpa [s1, h] using h1
      have h2 := decodeFields_opt (snapBlockStep depth') s1 (fieldUInt32 2) sb.version
        {} { context := sb.context } (fun a v => { a with version := v }) h1' rfl
        (fun v _ => Advances.fieldUInt32 (snapBlockStep depth') 2 v (by decide) (by decide)
          _ _ (fun a x => { a with version := some x }) rfl (fun _ _ _ _ => rfl))
      have h2' : Advances (snapBlockStep depth') s2 {} { context := sb.context, version := sb.version } := by
        cases h : sb.version <;> simpa [s2, h] using h2
      have h3 := decodeFields_repeatedSubmessage (snapBlockStep depth') 3 (by decide) (by decide)
        encodeFact (decodeFactSlice depth') (fun a f => { a with facts := a.facts.push f })
        (fun _ _ _ _ => rfl) (FactFits depth')
        (fun f p1 p2 hf => ⟨hf.2, decodeFactSlice_encodeFact depth' p1 p2 f hf⟩)
        sb.facts.toList (fun f hf => ⟨hdf f hf, size_lt_of_foldl_msg 3 encodeFact s2 sb.facts.toList hf hs3⟩)
        s2 {} { context := sb.context, version := sb.version } h2'
      rw [foldl_field_push (fun a : SnapshotBlock => a.facts) (fun a x => { a with facts := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h3
      simp only [Array.empty_append, Array.toArray_toList] at h3
      have h4 := decodeFields_repeatedSubmessage (snapBlockStep depth') 4 (by decide) (by decide)
        encodeRule (decodeRuleSlice depth') (fun a r => { a with rules := a.rules.push r })
        (fun _ _ _ _ => rfl) (RuleFits depth')
        (fun r p1 p2 hr => ⟨hr.2, decodeRuleSlice_encodeRule depth' p1 p2 r hr⟩)
        sb.rules.toList (fun r hr => ⟨hdr r hr, size_lt_of_foldl_msg 4 encodeRule s3 sb.rules.toList hr hs4⟩)
        s3 {} { context := sb.context, version := sb.version, facts := sb.facts } h3
      rw [foldl_field_push (fun a : SnapshotBlock => a.rules) (fun a x => { a with rules := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h4
      simp only [Array.empty_append, Array.toArray_toList] at h4
      have h5 := decodeFields_repeatedSubmessage (snapBlockStep depth') 5 (by decide) (by decide)
        encodeCheck (decodeCheckSlice depth') (fun a c => { a with checks := a.checks.push c })
        (fun _ _ _ _ => rfl) (CheckFits depth')
        (fun c p1 p2 hc => ⟨hc.2, decodeCheckSlice_encodeCheck depth' p1 p2 c hc⟩)
        sb.checks.toList (fun c hc => ⟨hdc c hc, size_lt_of_foldl_msg 5 encodeCheck s4 sb.checks.toList hc hs5⟩)
        s4 {} { context := sb.context, version := sb.version, facts := sb.facts, rules := sb.rules } h4
      rw [foldl_field_push (fun a : SnapshotBlock => a.checks) (fun a x => { a with checks := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h5
      simp only [Array.empty_append, Array.toArray_toList] at h5
      have h6 := decodeFields_repeatedSubmessage (snapBlockStep depth') 6 (by decide) (by decide)
        encodeScope (decodeScopeSlice depth') (fun a s => { a with scope := a.scope.push s })
        (fun _ _ _ _ => rfl) (fun _ => True)
        (fun s p1 p2 _ => ⟨encodeScope_size_lt s, decodeScopeSlice_encodeScope depth' p1 p2 s⟩)
        sb.scope.toList (fun _ _ => trivial)
        s5 {} { context := sb.context, version := sb.version, facts := sb.facts, rules := sb.rules, checks := sb.checks } h5
      rw [foldl_field_push (fun a : SnapshotBlock => a.scope) (fun a x => { a with scope := x })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h6
      simp only [Array.empty_append, Array.toArray_toList] at h6
      have h7 := decodeFields_opt (snapBlockStep depth') s6
        (fun pk => fieldMessage 7 (encodePublicKey pk)) sb.externalKey
        {} { context := sb.context, version := sb.version, facts := sb.facts, rules := sb.rules, checks := sb.checks, scope := sb.scope }
        (fun a pk => { a with externalKey := pk }) h6 rfl
        (fun pk hpk => by
          have hpksz : (encodePublicKey pk).size < UInt64.size := by
            simp only [s7, hpk, ByteArray.size_append] at hs7
            have := size_le_fieldMessage 7 (encodePublicKey pk); omega
          exact Advances.fieldMessage (snapBlockStep depth') 7 (encodePublicKey pk) (by decide) (by decide)
            (decodePublicKeySlice depth') pk hpksz
            (fun p1 p2 => decodePublicKeySlice_encodePublicKey depth' p1 p2 pk
              (Nat.lt_of_le_of_lt (size_le_encodePublicKey pk) hpksz))
            _ _ (fun a x => { a with externalKey := some x }) rfl (fun _ _ _ _ => rfl))
      have h7' : Advances (snapBlockStep depth') s7 {} sb := by
        have heq : s7 = Option.casesOn (motive := fun _ => ByteArray) sb.externalKey s6
            (fun x => s6 ++ fieldMessage 7 (encodePublicKey x)) := by
          cases h : sb.externalKey <;> simp [s7, h]
        rw [heq]; exact h7
      have hrun := h7'.run pre post
      have hrun' : decodeFields (pre ++ s7 ++ post) pre.size (pre.size + s7.size) {}
          (snapBlockStep depth' (pre ++ s7 ++ post) (pre.size + s7.size)) =
          .ok { context := sb.context, version := sb.version, facts := sb.facts,
                rules := sb.rules, checks := sb.checks, scope := sb.scope, externalKey := sb.externalKey } := hrun
      rw [← henc] at hrun'
      unfold decodeSnapshotBlockSlice
      change decodeFields (pre ++ encodeSnapshotBlock sb ++ post) pre.size
        (pre.size + (encodeSnapshotBlock sb).size) {}
        (snapBlockStep depth' (pre ++ encodeSnapshotBlock sb ++ post)
          (pre.size + (encodeSnapshotBlock sb).size)) = .ok sb
      rw [hrun']

theorem snapshotBlock_roundtrip (sb : SnapshotBlock) (limits : DecodeLimits := {})
    (hfit : SnapshotBlockFits limits.maxDepth sb)
    (hlim : (encodeSnapshotBlock sb).size ≤ limits.maxMessageSize) :
    decodeSnapshotBlock (encodeSnapshotBlock sb) limits = .ok sb :=
  decodeTopLevel_of_slice limits _ _ sb hlim
    (decodeSnapshotBlockSlice_encodeSnapshotBlock _ _ _ sb hfit)

private def worldStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option UInt32 × Array String × Array PublicKey × Array SnapshotBlock ×
      Option SnapshotBlock × Array Policy × Array GeneratedFacts × Option UInt64)
    (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError
      ((Option UInt32 × Array String × Array PublicKey × Array SnapshotBlock ×
        Option SnapshotBlock × Array Policy × Array GeneratedFacts × Option UInt64) × Nat) :=
  let (v, sy, pk, bl, ab, po, gf, it) := st
  match fn with
  | 1 => do let (v', next) ← decodeUInt32Field buf fn wt cur endPos; pure ((some v', sy, pk, bl, ab, po, gf, it), next)
  | 2 => do let (s, next) ← decodeStringField buf fn wt cur endPos; pure ((v, sy.push s, pk, bl, ab, po, gf, it), next)
  | 3 => do let (k, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth'); pure ((v, sy, pk.push k, bl, ab, po, gf, it), next)
  | 4 => do let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeSnapshotBlockSlice depth'); pure ((v, sy, pk, bl.push b, ab, po, gf, it), next)
  | 5 => do let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeSnapshotBlockSlice depth'); pure ((v, sy, pk, bl, some b, po, gf, it), next)
  | 6 => do let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePolicySlice depth'); pure ((v, sy, pk, bl, ab, po.push p, gf, it), next)
  | 7 => do let (g, next) ← decodeSubmessage buf fn wt cur endPos (decodeGeneratedFactsSlice depth'); pure ((v, sy, pk, bl, ab, po, gf.push g, it), next)
  | 8 => do let (n, next) ← decodeVarintField buf fn wt cur endPos; pure ((v, sy, pk, bl, ab, po, gf, some n), next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure ((v, sy, pk, bl, ab, po, gf, it), next)

theorem decodeAuthorizerWorldSlice_encodeAuthorizerWorld (depth : Nat)
    (pre post : ByteArray) (w : AuthorizerWorld) (hfit : AuthorizerWorldFits depth w) :
    decodeAuthorizerWorldSlice depth (pre ++ encodeAuthorizerWorld w ++ post) pre.size
      (pre.size + (encodeAuthorizerWorld w).size) = .ok w := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨⟨hdbl, hdab, hdpo, hdgf⟩, hsz⟩
      let s1 := match w.version with | none => ByteArray.empty | some v => fieldUInt32 1 v
      let s2 := w.symbols.toList.foldl (fun acc s => acc ++ fieldString 2 s) s1
      let s3 := w.publicKeys.toList.foldl (fun acc pk => acc ++ fieldMessage 3 (encodePublicKey pk)) s2
      let s4 := w.blocks.toList.foldl (fun acc b => acc ++ fieldMessage 4 (encodeSnapshotBlock b)) s3
      let s5 := s4 ++ fieldMessage 5 (encodeSnapshotBlock w.authorizerBlock)
      let s6 := w.authorizerPolicies.toList.foldl (fun acc p => acc ++ fieldMessage 6 (encodePolicy p)) s5
      let s7 := w.generatedFacts.toList.foldl (fun acc gf => acc ++ fieldMessage 7 (encodeGeneratedFacts gf)) s6
      let s8 := s7 ++ fieldVarint 8 w.iterations
      have henc : encodeAuthorizerWorld w = s8 := by
        simp [encodeAuthorizerWorld, s1, s2, s3, s4, s5, s6, s7, s8, ← Array.foldl_toList]; rfl
      have hs8 : s8.size < UInt64.size := henc ▸ hsz
      have hs7 : s7.size < UInt64.size := by dsimp only [s8] at hs8; simp only [ByteArray.size_append] at hs8; omega
      have hs6 : s6.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s6 _) hs7
      have hs5 : s5.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s5 _) hs6
      have hs4 : s4.size < UInt64.size := by dsimp only [s5] at hs5; simp only [ByteArray.size_append] at hs5; omega
      have hs3 : s3.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s3 _) hs4
      have hs2 : s2.size < UInt64.size := Nat.lt_of_le_of_lt (foldl_append_base_size_le _ s2 _) hs3
      have habFit : SnapshotBlockFits depth' w.authorizerBlock := by
        refine ⟨hdab, ?_⟩
        dsimp only [s5] at hs5; simp only [ByteArray.size_append] at hs5
        have := size_le_fieldMessage 5 (encodeSnapshotBlock w.authorizerBlock); omega
      let init : Option UInt32 × Array String × Array PublicKey × Array SnapshotBlock ×
          Option SnapshotBlock × Array Policy × Array GeneratedFacts × Option UInt64 :=
        (none, #[], #[], #[], none, #[], #[], none)
      have h1 := decodeFields_opt (worldStep depth') ByteArray.empty (fieldUInt32 1) w.version
        init init (fun st v => (v, st.2)) (Advances.refl (worldStep depth') init) rfl
        (fun v _ => Advances.fieldUInt32 (worldStep depth') 1 v (by decide) (by decide)
          _ _ (fun st x => (some x, st.2)) rfl (fun _ _ _ _ => rfl))
      have h1' : Advances (worldStep depth') s1 init (w.version, #[], #[], #[], none, #[], #[], none) := by
        cases h : w.version <;> simpa [s1, h, init] using h1
      have h2 := decodeFields_repeatedString (worldStep depth') 2 (by decide) (by decide)
        (fun st s => (st.1, st.2.1.push s, st.2.2)) (fun _ _ _ _ => rfl)
        w.symbols.toList (fun s hs => size_lt_of_foldl_str 2 s1 w.symbols.toList hs hs2)
        s1 init (w.version, #[], #[], #[], none, #[], #[], none) h1'
      rw [foldl_field_push (fun st => st.2.1) (fun st x => (st.1, x, st.2.2))
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h2
      simp only [Array.empty_append, Array.toArray_toList] at h2
      have h3 := decodeFields_repeatedSubmessage (worldStep depth') 3 (by decide) (by decide)
        encodePublicKey (decodePublicKeySlice depth') (fun st k => (st.1, st.2.1, st.2.2.1.push k, st.2.2.2))
        (fun _ _ _ _ => rfl) (fun pk => (encodePublicKey pk).size < UInt64.size)
        (fun pk p1 p2 hpk => ⟨hpk, decodePublicKeySlice_encodePublicKey depth' p1 p2 pk
          (Nat.lt_of_le_of_lt (size_le_encodePublicKey pk) hpk)⟩)
        w.publicKeys.toList (fun pk hpk => size_lt_of_foldl_msg 3 encodePublicKey s2 w.publicKeys.toList hpk hs3)
        s2 init (w.version, w.symbols, #[], #[], none, #[], #[], none) h2
      rw [foldl_field_push (fun st => st.2.2.1) (fun st x => (st.1, st.2.1, x, st.2.2.2))
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h3
      simp only [Array.empty_append, Array.toArray_toList] at h3
      have h4 := decodeFields_repeatedSubmessage (worldStep depth') 4 (by decide) (by decide)
        encodeSnapshotBlock (decodeSnapshotBlockSlice depth')
        (fun st b => (st.1, st.2.1, st.2.2.1, st.2.2.2.1.push b, st.2.2.2.2))
        (fun _ _ _ _ => rfl) (SnapshotBlockFits depth')
        (fun b p1 p2 hb => ⟨hb.2, decodeSnapshotBlockSlice_encodeSnapshotBlock depth' p1 p2 b hb⟩)
        w.blocks.toList (fun b hb => ⟨hdbl b hb, size_lt_of_foldl_msg 4 encodeSnapshotBlock s3 w.blocks.toList hb hs4⟩)
        s3 init (w.version, w.symbols, w.publicKeys, #[], none, #[], #[], none) h3
      rw [foldl_field_push (fun st => st.2.2.2.1) (fun st x => (st.1, st.2.1, st.2.2.1, x, st.2.2.2.2))
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h4
      simp only [Array.empty_append, Array.toArray_toList] at h4
      have h5 := h4.trans (Advances.fieldMessage (worldStep depth') 5 (encodeSnapshotBlock w.authorizerBlock)
        (by decide) (by decide) (decodeSnapshotBlockSlice depth') w.authorizerBlock habFit.2
        (fun p1 p2 => decodeSnapshotBlockSlice_encodeSnapshotBlock depth' p1 p2 w.authorizerBlock habFit)
        (w.version, w.symbols, w.publicKeys, w.blocks, none, #[], #[], none)
        (w.version, w.symbols, w.publicKeys, w.blocks, some w.authorizerBlock, #[], #[], none)
        (fun st b => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, some b, st.2.2.2.2.2)) rfl (fun _ _ _ _ => rfl))
      have h6 := decodeFields_repeatedSubmessage (worldStep depth') 6 (by decide) (by decide)
        encodePolicy (decodePolicySlice depth')
        (fun st p => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1.push p, st.2.2.2.2.2.2))
        (fun _ _ _ _ => rfl) (PolicyFits depth')
        (fun p p1 p2 hp => ⟨hp.2, decodePolicySlice_encodePolicy depth' p1 p2 p hp⟩)
        w.authorizerPolicies.toList
        (fun p hp => ⟨hdpo p hp, size_lt_of_foldl_msg 6 encodePolicy s5 w.authorizerPolicies.toList hp hs6⟩)
        s5 init (w.version, w.symbols, w.publicKeys, w.blocks, some w.authorizerBlock, #[], #[], none) h5
      rw [foldl_field_push (fun st => st.2.2.2.2.2.1)
        (fun st x => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, x, st.2.2.2.2.2.2))
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h6
      simp only [Array.empty_append, Array.toArray_toList] at h6
      have h7 := decodeFields_repeatedSubmessage (worldStep depth') 7 (by decide) (by decide)
        encodeGeneratedFacts (decodeGeneratedFactsSlice depth')
        (fun st g => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1.push g, st.2.2.2.2.2.2.2))
        (fun _ _ _ _ => rfl) (GeneratedFactsFits depth')
        (fun g p1 p2 hg => ⟨hg.2, decodeGeneratedFactsSlice_encodeGeneratedFacts depth' p1 p2 g hg⟩)
        w.generatedFacts.toList
        (fun g hg => ⟨hdgf g hg, size_lt_of_foldl_msg 7 encodeGeneratedFacts s6 w.generatedFacts.toList hg hs7⟩)
        s6 init (w.version, w.symbols, w.publicKeys, w.blocks, some w.authorizerBlock, w.authorizerPolicies, #[], none) h6
      rw [foldl_field_push (fun st => st.2.2.2.2.2.2.1)
        (fun st x => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, x, st.2.2.2.2.2.2.2))
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)] at h7
      simp only [Array.empty_append, Array.toArray_toList] at h7
      have h8 := h7.trans (Advances.fieldVarint (worldStep depth') 8 w.iterations (by decide) (by decide)
        (w.version, w.symbols, w.publicKeys, w.blocks, some w.authorizerBlock, w.authorizerPolicies, w.generatedFacts, none)
        (w.version, w.symbols, w.publicKeys, w.blocks, some w.authorizerBlock, w.authorizerPolicies, w.generatedFacts, some w.iterations)
        (fun st n => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, some n))
        rfl (fun _ _ _ _ => rfl))
      have hrun := h8.run pre post
      have hrun' : decodeFields (pre ++ s8 ++ post) pre.size (pre.size + s8.size) init
          (worldStep depth' (pre ++ s8 ++ post) (pre.size + s8.size)) =
          .ok (w.version, w.symbols, w.publicKeys, w.blocks, some w.authorizerBlock,
               w.authorizerPolicies, w.generatedFacts, some w.iterations) := hrun
      rw [← henc] at hrun'
      unfold decodeAuthorizerWorldSlice
      change (do
        let (ver?, syms, pks, blks, authBlk?, pols, gfs, iters?) ←
          decodeFields (pre ++ encodeAuthorizerWorld w ++ post) pre.size
            (pre.size + (encodeAuthorizerWorld w).size) init
            (worldStep depth' (pre ++ encodeAuthorizerWorld w ++ post)
              (pre.size + (encodeAuthorizerWorld w).size))
        let authorizerBlock ← requireField "AuthorizerWorld" "authorizerBlock" authBlk?
        let iterations ← requireField "AuthorizerWorld" "iterations" iters?
        pure ({
          version := ver?, symbols := syms, publicKeys := pks, blocks := blks,
          authorizerBlock, authorizerPolicies := pols, generatedFacts := gfs, iterations
        } : AuthorizerWorld)) = .ok w
      rw [hrun']; cases w; rfl

theorem authorizerWorld_roundtrip (w : AuthorizerWorld) (limits : DecodeLimits := {})
    (hfit : AuthorizerWorldFits limits.maxDepth w)
    (hlim : (encodeAuthorizerWorld w).size ≤ limits.maxMessageSize) :
    decodeAuthorizerWorld (encodeAuthorizerWorld w) limits = .ok w :=
  decodeTopLevel_of_slice limits _ _ w hlim
    (decodeAuthorizerWorldSlice_encodeAuthorizerWorld _ _ _ w hfit)

private def snapStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option RunLimits × Option UInt64 × Option AuthorizerWorld × Option UInt64)
    (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError
      ((Option RunLimits × Option UInt64 × Option AuthorizerWorld × Option UInt64) × Nat) :=
  let (l, t, w, es) := st
  match fn with
  | 1 => do let (rl, next) ← decodeSubmessage buf fn wt cur endPos (decodeRunLimitsSlice depth'); pure ((some rl, t, w, es), next)
  | 2 => do let (et, next) ← decodeVarintField buf fn wt cur endPos; pure ((l, some et, w, es), next)
  | 3 => do let (aw, next) ← decodeSubmessage buf fn wt cur endPos (decodeAuthorizerWorldSlice depth'); pure ((l, t, some aw, es), next)
  | 4 => do let (n, next) ← decodeVarintField buf fn wt cur endPos; pure ((l, t, w, some n), next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure ((l, t, w, es), next)

theorem decodeAuthorizerSnapshotSlice_encodeAuthorizerSnapshot (depth : Nat)
    (pre post : ByteArray) (snap : AuthorizerSnapshot)
    (hfit : AuthorizerSnapshotFits depth snap) :
    decodeAuthorizerSnapshotSlice depth (pre ++ encodeAuthorizerSnapshot snap ++ post) pre.size
      (pre.size + (encodeAuthorizerSnapshot snap).size) = .ok snap := by
  cases depth with
  | zero => exact False.elim hfit.1
  | succ depth' =>
      rcases hfit with ⟨hdw, hsz⟩
      let s3 := fieldMessage 1 (encodeRunLimits snap.limits) ++
        fieldVarint 2 snap.executionTime ++
        fieldMessage 3 (encodeAuthorizerWorld snap.world)
      have hs3 : s3.size < UInt64.size := by
        cases hs : snap.elapsedSteps with
        | none => simpa [encodeAuthorizerSnapshot, s3, hs] using hsz
        | some n =>
            simp only [encodeAuthorizerSnapshot, hs, ByteArray.size_append] at hsz
            dsimp only [s3]; simp only [ByteArray.size_append]; omega
      have hwFit : AuthorizerWorldFits depth' snap.world := by
        refine ⟨hdw, ?_⟩
        dsimp only [s3] at hs3; simp only [ByteArray.size_append] at hs3
        have := size_le_fieldMessage 3 (encodeAuthorizerWorld snap.world); omega
      have h1 := Advances.fieldMessage (snapStep depth') 1 (encodeRunLimits snap.limits)
        (by decide) (by decide) (decodeRunLimitsSlice depth') snap.limits
        (encodeRunLimits_size_lt snap.limits)
        (fun p1 p2 => decodeRunLimitsSlice_encodeRunLimits depth' p1 p2 snap.limits)
        (none, none, none, none) (some snap.limits, none, none, none)
        (fun st rl => (some rl, st.2)) rfl (fun _ _ _ _ => rfl)
      have h2 := Advances.fieldVarint (snapStep depth') 2 snap.executionTime (by decide) (by decide)
        (some snap.limits, none, none, none) (some snap.limits, some snap.executionTime, none, none)
        (fun st et => (st.1, some et, st.2.2)) rfl (fun _ _ _ _ => rfl)
      have h3 := Advances.fieldMessage (snapStep depth') 3 (encodeAuthorizerWorld snap.world)
        (by decide) (by decide) (decodeAuthorizerWorldSlice depth') snap.world hwFit.2
        (fun p1 p2 => decodeAuthorizerWorldSlice_encodeAuthorizerWorld depth' p1 p2 snap.world hwFit)
        (some snap.limits, some snap.executionTime, none, none)
        (some snap.limits, some snap.executionTime, some snap.world, none)
        (fun st aw => (st.1, st.2.1, some aw, st.2.2.2)) rfl (fun _ _ _ _ => rfl)
      have h4 := decodeFields_opt (snapStep depth') s3 (fieldVarint 4) snap.elapsedSteps
        (none, none, none, none)
        (some snap.limits, some snap.executionTime, some snap.world, none)
        (fun st es => (st.1, st.2.1, st.2.2.1, es)) ((h1.trans h2).trans h3) rfl
        (fun n _ => Advances.fieldVarint (snapStep depth') 4 n (by decide) (by decide)
          _ _ (fun st es => (st.1, st.2.1, st.2.2.1, some es)) rfl (fun _ _ _ _ => rfl))
      have hrun := h4.run pre post
      have hrun' : decodeFields (pre ++ encodeAuthorizerSnapshot snap ++ post) pre.size
          (pre.size + (encodeAuthorizerSnapshot snap).size) (none, none, none, none)
          (snapStep depth' (pre ++ encodeAuthorizerSnapshot snap ++ post)
            (pre.size + (encodeAuthorizerSnapshot snap).size)) =
          .ok (some snap.limits, some snap.executionTime, some snap.world, snap.elapsedSteps) := by
        cases hs : snap.elapsedSteps <;> simpa [encodeAuthorizerSnapshot, s3, hs] using hrun
      unfold decodeAuthorizerSnapshotSlice
      change (do
        let (lim?, execTime?, world?, steps?) ←
          decodeFields (pre ++ encodeAuthorizerSnapshot snap ++ post) pre.size
            (pre.size + (encodeAuthorizerSnapshot snap).size) (none, none, none, none)
            (snapStep depth' (pre ++ encodeAuthorizerSnapshot snap ++ post)
              (pre.size + (encodeAuthorizerSnapshot snap).size))
        let limits ← requireField "AuthorizerSnapshot" "limits" lim?
        let executionTime ← requireField "AuthorizerSnapshot" "executionTime" execTime?
        let world ← requireField "AuthorizerSnapshot" "world" world?
        pure ({ limits, executionTime, world, elapsedSteps := steps? } : AuthorizerSnapshot)) = .ok snap
      rw [hrun']; cases snap; rfl

theorem authorizerSnapshot_roundtrip (snap : AuthorizerSnapshot) (limits : DecodeLimits := {})
    (hfit : AuthorizerSnapshotFits limits.maxDepth snap)
    (hlim : (encodeAuthorizerSnapshot snap).size ≤ limits.maxMessageSize) :
    decodeAuthorizerSnapshot (encodeAuthorizerSnapshot snap) limits = .ok snap :=
  decodeTopLevel_of_slice limits _ _ snap hlim
    (decodeAuthorizerSnapshotSlice_encodeAuthorizerSnapshot _ _ _ snap hfit)

theorem encodeAuthorizerSnapshot_injective (s₁ s₂ : AuthorizerSnapshot)
    (ho₁ : ∀ gf ∈ s₁.world.generatedFacts.toList, ∀ o ∈ gf.origins.toList, o.fitsUInt32 = true)
    (ho₂ : ∀ gf ∈ s₂.world.generatedFacts.toList, ∀ o ∈ gf.origins.toList, o.fitsUInt32 = true)
    (h₁ : (encodeAuthorizerSnapshot s₁).size < UInt64.size)
    (h₂ : (encodeAuthorizerSnapshot s₂).size < UInt64.size)
    (heq : encodeAuthorizerSnapshot s₁ = encodeAuthorizerSnapshot s₂) : s₁ = s₂ := by
  obtain ⟨d₁, hd₁⟩ := authorizerWorldDepthFits_exists s₁.world ho₁
  obtain ⟨d₂, hd₂⟩ := authorizerWorldDepthFits_exists s₂.world ho₂
  let d := max d₁ d₂ + 1
  exact injective_of_slice_roundtrip (d := d)
    (decodeAuthorizerSnapshotSlice_encodeAuthorizerSnapshot d _ _ s₁ ⟨hd₁.mono (by omega), h₁⟩)
    (decodeAuthorizerSnapshotSlice_encodeAuthorizerSnapshot d _ _ s₂ ⟨hd₂.mono (by omega), h₂⟩) heq

end BiscuitProofs.Format
