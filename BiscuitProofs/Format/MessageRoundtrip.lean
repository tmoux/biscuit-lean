import BiscuitProofs.Format.WirePrimitives
import Biscuit.Format.Protobuf.Token
import Biscuit.Format.Protobuf.Datalog
import Biscuit.Format.Protobuf.Block

/-! Message-level Protobuf round-trip and injectivity theorems for Biscuit token,
Datalog, and third-party exchange wire messages. -/

namespace BiscuitProofs.Format

open Biscuit.Crypto
open Biscuit.Datalog
open Biscuit.Format.Protobuf

/-! ### 1. Token Wrapper Messages (`PublicKey`, `ExternalSignature`, `Proof`, `SignedBlock`, `RawToken`) -/

theorem decodePublicKeySlice_encodePublicKey (depth : Nat) (pre post : ByteArray) (pk : PublicKey)
    (hsz : pk.bytes.size < UInt64.size) :
    decodePublicKeySlice depth (pre ++ encodePublicKey pk ++ post) pre.size
      (pre.size + (encodePublicKey pk).size) = .ok pk := by
  unfold decodePublicKeySlice encodePublicKey
  let f1 := fieldVarint 1 pk.algorithm.toUInt32.toUInt64
  let f2 := fieldBytes 2 pk.bytes
  have hbuf1 : pre ++ (f1 ++ f2) ++ post = pre ++ f1 ++ (f2 ++ post) := by simp [ByteArray.append_assoc]
  have hbuf2 : pre ++ (f1 ++ f2) ++ post = (pre ++ f1) ++ f2 ++ post := by simp [ByteArray.append_assoc]
  have hle1 : pre.size + f1.size ≤ pre.size + (f1 ++ f2).size := by simp
  have hend : (pre ++ f1).size + f2.size = pre.size + (f1 ++ f2).size := by simp [Nat.add_assoc]
  rw [hbuf1, step_fieldVarint pre (f2 ++ post) _ 1 _ (by decide) (by decide) hle1
    (none, none) (some pk.algorithm, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeVarintField_at pre (f2 ++ post) _ 1 _ hle1]; simp [algorithm_u64_roundtrip])]
  rw [← hbuf1, hbuf2, show pre.size + f1.size = (pre ++ f1).size by simp]
  rw [step_fieldBytes (pre ++ f1) pk.bytes post _ 2 (by decide) (by decide) (by rw [hend]; exact Nat.le_refl _)
    (some pk.algorithm, none) (some pk.algorithm, some pk.bytes) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at (pre ++ f1) pk.bytes post _ 2 hsz (by rw [hend]; exact Nat.le_refl _)
        (by simp [f1]; omega)])]
  rw [hend, decodeFields_empty]; rfl

theorem publicKey_roundtrip (pk : PublicKey) (limits : DecodeLimits := {})
    (hsz : pk.bytes.size < UInt64.size)
    (hlim : (encodePublicKey pk).size ≤ limits.maxMessageSize) :
    decodePublicKey (encodePublicKey pk) limits = .ok pk :=
  decodeTopLevel_of_slice limits _ _ pk hlim (decodePublicKeySlice_encodePublicKey _ _ _ pk hsz)

theorem decodeExternalSignatureSlice_encodeExternalSignature (depth : Nat) (pre post : ByteArray)
    (es : ExternalSignature) (hd : 1 ≤ depth)
    (hsz1 : es.signature.size < UInt64.size)
    (hsz2 : es.publicKey.bytes.size < UInt64.size)
    (hsz3 : (encodePublicKey es.publicKey).size < UInt64.size) :
    decodeExternalSignatureSlice depth (pre ++ encodeExternalSignature es ++ post) pre.size
      (pre.size + (encodeExternalSignature es).size) = .ok es := by
  obtain ⟨depth', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
  unfold decodeExternalSignatureSlice encodeExternalSignature; dsimp only
  let f1 := fieldBytes 1 es.signature
  let f2 := fieldMessage 2 (encodePublicKey es.publicKey)
  have hbuf1 : pre ++ (f1 ++ f2) ++ post = pre ++ f1 ++ (f2 ++ post) := by simp [ByteArray.append_assoc]
  have hbuf2 : pre ++ (f1 ++ f2) ++ post = (pre ++ f1) ++ f2 ++ post := by simp [ByteArray.append_assoc]
  have hle1 : pre.size + f1.size ≤ pre.size + (f1 ++ f2).size := by simp
  have hend : (pre ++ f1).size + f2.size = pre.size + (f1 ++ f2).size := by simp [Nat.add_assoc]
  rw [hbuf1, step_fieldBytes pre es.signature (f2 ++ post) _ 1 (by decide) (by decide) hle1
    (none, none) (some es.signature, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at pre es.signature (f2 ++ post) _ 1 hsz1 hle1 (by simp [f1]; omega)])]
  rw [← hbuf1, hbuf2, show pre.size + f1.size = (pre ++ f1).size by simp]
  rw [step_fieldMessage (pre ++ f1) (encodePublicKey es.publicKey) post _ 2 (by decide) (by decide)
    (by rw [hend]; exact Nat.le_refl _)
    (some es.signature, none) (some es.signature, some es.publicKey) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at (pre ++ f1) (encodePublicKey es.publicKey) post _ 2
        (decodePublicKeySlice depth') es.publicKey hsz3 (by rw [hend]; exact Nat.le_refl _)
        (by simp [f1]; omega)
        (decodePublicKeySlice_encodePublicKey depth' _ post es.publicKey hsz2)])]
  rw [hend, decodeFields_empty]; rfl

theorem decodeProofSlice_encodeProof (depth : Nat) (pre post : ByteArray) (pr : Proof)
    (hsz : match pr with | .nextSecret s => s.size < UInt64.size | .finalSignature s => s.size < UInt64.size) :
    decodeProofSlice depth (pre ++ encodeProof pr ++ post) pre.size
      (pre.size + (encodeProof pr).size) = .ok pr := by
  cases pr with
  | nextSecret sk =>
      unfold decodeProofSlice encodeProof
      rw [step_fieldBytes pre sk post _ 1 (by decide) (by decide) (Nat.le_refl _) none (some (.nextSecret sk)) _ (by
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        rw [decodeBytesField_at pre sk post _ 1 hsz (Nat.le_refl _) (by simp)])]
      rw [decodeFields_empty]; rfl
  | finalSignature sig =>
      unfold decodeProofSlice encodeProof
      rw [step_fieldBytes pre sig post _ 2 (by decide) (by decide) (Nat.le_refl _) none (some (.finalSignature sig)) _ (by
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        rw [decodeBytesField_at pre sig post _ 2 hsz (Nat.le_refl _) (by simp)])]
      rw [decodeFields_empty]; rfl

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
  | 1 => do let (bs, next) ← decodeBytesField buf fn wt cur endPos; pure ((some bs, nk, s, e, v), next)
  | 2 => do let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth'); pure ((b, some pk, s, e, v), next)
  | 3 => do let (bs, next) ← decodeBytesField buf fn wt cur endPos; pure ((b, nk, some bs, e, v), next)
  | 4 => do let (es, next) ← decodeSubmessage buf fn wt cur endPos (decodeExternalSignatureSlice depth'); pure ((b, nk, s, some es, v), next)
  | 5 => do let (ver', next) ← decodeUInt32Field buf fn wt cur endPos; pure ((b, nk, s, e, ver'), next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure ((b, nk, s, e, v), next)

theorem decodeSignedBlockSlice_encodeSignedBlock (depth : Nat) (pre post : ByteArray)
    (sb : SignedBlock) (hd : 2 ≤ depth) (hfit : SignedBlockFits64 sb) :
    decodeSignedBlockSlice depth (pre ++ encodeSignedBlock sb ++ post) pre.size
      (pre.size + (encodeSignedBlock sb).size) = .ok sb := by
  obtain ⟨depth', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
  have hd' : 1 ≤ depth' := by omega
  rcases hfit with ⟨hblk, hnk, hnkenc, hsig, hext⟩
  unfold decodeSignedBlockSlice; dsimp only
  let f1 := fieldBytes 1 sb.block
  let f2 := fieldMessage 2 (encodePublicKey sb.nextKey)
  let f3 := fieldBytes 3 sb.signature
  let f4 := match sb.externalSignature with | none => ByteArray.empty | some es => fieldMessage 4 (encodeExternalSignature es)
  let f5 := if sb.version == 0 then ByteArray.empty else fieldUInt32 5 sb.version
  have henc_eq : encodeSignedBlock sb = f1 ++ f2 ++ f3 ++ f4 ++ f5 := by
    unfold encodeSignedBlock
    cases h : sb.externalSignature <;> cases hv : (sb.version == 0) <;> simp [f1, f2, f3, f4, f5, h, hv]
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
  have hsz_all : (f1 ++ f2 ++ f3 ++ f4 ++ f5).size = f1.size + f2.size + f3.size + f4.size + f5.size := by simp
  have hle1 : pre.size + f1.size ≤ endPos := by simp only [endPos, hsz_all]; omega
  rw [show pre ++ (f1 ++ f2 ++ f3 ++ f4 ++ f5) ++ post = pre ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5 ++ post) by
    simp [ByteArray.append_assoc]]
  rw [step_fieldBytes pre sb.block _ endPos 1 (by decide) (by decide) hle1
    (none, none, none, none, 0) (some sb.block, none, none, none, 0) _ (by
      unfold signedBlockStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at pre sb.block _ endPos 1 hblk hle1 (by simp [endPos, hsz_all, f1]; omega)])]
  have hle2 : (pre ++ f1).size + f2.size ≤ endPos := by simp [endPos, hsz_all]; omega
  rw [show pre ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5 ++ post) = (pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ f5 ++ post) by
    simp [ByteArray.append_assoc], show pre.size + f1.size = (pre ++ f1).size by simp]
  rw [step_fieldMessage (pre ++ f1) (encodePublicKey sb.nextKey) _ endPos 2 (by decide) (by decide) hle2
    (some sb.block, none, none, none, 0) (some sb.block, some sb.nextKey, none, none, 0) _ (by
      unfold signedBlockStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at (pre ++ f1) (encodePublicKey sb.nextKey) _ endPos 2
        (decodePublicKeySlice depth') sb.nextKey hnkenc hle2 (by simp [endPos, hsz_all, f2]; omega)
        (decodePublicKeySlice_encodePublicKey depth' _ _ sb.nextKey hnk)])]
  have hle3 : (pre ++ f1 ++ f2).size + f3.size ≤ endPos := by simp [endPos, hsz_all]; omega
  rw [show (pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ f5 ++ post) = (pre ++ f1 ++ f2) ++ f3 ++ (f4 ++ f5 ++ post) by
    simp [ByteArray.append_assoc], show (pre ++ f1).size + f2.size = (pre ++ f1 ++ f2).size by simp]
  rw [step_fieldBytes (pre ++ f1 ++ f2) sb.signature _ endPos 3 (by decide) (by decide) hle3
    (some sb.block, some sb.nextKey, none, none, 0) (some sb.block, some sb.nextKey, some sb.signature, none, 0) _ (by
      unfold signedBlockStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at (pre ++ f1 ++ f2) sb.signature _ endPos 3 hsig hle3 (by simp [endPos, hsz_all, f3]; omega)])]
  rw [show (pre ++ f1 ++ f2) ++ f3 ++ (f4 ++ f5 ++ post) = (pre ++ f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ post) by
    simp [ByteArray.append_assoc], show (pre ++ f1 ++ f2).size + f3.size = (pre ++ f1 ++ f2 ++ f3).size by simp]
  have hstep4 :
      decodeFields ((pre ++ f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ post)) (pre ++ f1 ++ f2 ++ f3).size endPos
        (some sb.block, some sb.nextKey, some sb.signature, none, 0)
        (signedBlockStep depth' ((pre ++ f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ post)) endPos) =
      decodeFields ((pre ++ f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ post) (pre ++ f1 ++ f2 ++ f3 ++ f4).size endPos
        (some sb.block, some sb.nextKey, some sb.signature, sb.externalSignature, 0)
        (signedBlockStep depth' ((pre ++ f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ post) endPos) := by
    cases hes : sb.externalSignature with
    | none => simp [f4, hes, ByteArray.append_assoc]
    | some es =>
        have hf4 : f4 = fieldMessage 4 (encodeExternalSignature es) := by simp [f4, hes]
        rcases hext es hes with ⟨hes1, hes2, hes3, hes4⟩
        have hle4 : (pre ++ f1 ++ f2 ++ f3).size + f4.size ≤ endPos := by simp [endPos, hsz_all]; omega
        rw [hf4, step_fieldMessage (pre ++ f1 ++ f2 ++ f3) (encodeExternalSignature es) (f5 ++ post) endPos 4
          (by decide) (by decide) (by rw [← hf4]; exact hle4) _ _ _ (by
            unfold signedBlockStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
            rw [decodeSubmessage_at (pre ++ f1 ++ f2 ++ f3) (encodeExternalSignature es) _ endPos 4
              (decodeExternalSignatureSlice depth') es hes4 (by rw [← hf4]; exact hle4)
              (by rw [← hf4]; simp [endPos, hsz_all]; omega)
              (decodeExternalSignatureSlice_encodeExternalSignature depth' _ _ es hd' hes1 hes2 hes3)])]
        rw [← hf4, show (pre ++ f1 ++ f2 ++ f3).size + f4.size = (pre ++ f1 ++ f2 ++ f3 ++ f4).size by simp,
          show (pre ++ f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ post) = (pre ++ f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ post by
            simp [ByteArray.append_assoc]]
  rw [hstep4]
  cases hv : (sb.version == 0) with
  | true =>
      have hv0 : sb.version = 0 := beq_iff_eq.mp hv
      have hf5 : f5 = ByteArray.empty := by simp [f5, hv]
      rw [show (pre ++ f1 ++ f2 ++ f3 ++ f4).size = endPos by simp [endPos, hf5]; omega, decodeFields_empty]
      cases sb; simp_all [Bind.bind, Except.bind, Pure.pure, Except.pure, requireField]
  | false =>
      have hf5 : f5 = fieldUInt32 5 sb.version := by simp [f5, hv]
      have hle5 : (pre ++ f1 ++ f2 ++ f3 ++ f4).size + f5.size ≤ endPos := by simp [endPos, hsz_all]; omega
      rw [hf5, step_fieldUInt32 (pre ++ f1 ++ f2 ++ f3 ++ f4) post endPos 5 sb.version
        (by decide) (by decide) (by rw [← hf5]; exact hle5) _ _ _ (by
          unfold signedBlockStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeUInt32Field_at (pre ++ f1 ++ f2 ++ f3 ++ f4) post endPos 5 sb.version (by rw [← hf5]; exact hle5)])]
      rw [show (pre ++ f1 ++ f2 ++ f3 ++ f4).size + (fieldUInt32 5 sb.version).size = endPos by
        rw [← hf5]; simp [endPos, hsz_all]; omega, decodeFields_empty]
      rfl

/-- Size well-formedness predicate for `RawToken` (satisfied on any 64-bit platform). -/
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
  | cons b bs ih => simp [encodeBlocksList, ih, ByteArray.append_assoc]

private def rawTokenStep (depth' : Nat) (buf : ByteArray) (endPos : Nat)
    (st : Option UInt32 × Option SignedBlock × Array SignedBlock × Option Proof)
    (fn : UInt32) (wt : WireType) (cur : Nat) :
    Except DecodeError
      ((Option UInt32 × Option SignedBlock × Array SignedBlock × Option Proof) × Nat) :=
  let (r, a, bs, p) := st
  match fn with
  | 1 => do let (id, next) ← decodeUInt32Field buf fn wt cur endPos; pure ((some id, a, bs, p), next)
  | 2 => do let (sb, next) ← decodeSubmessage buf fn wt cur endPos (decodeSignedBlockSlice depth'); pure ((r, some sb, bs, p), next)
  | 3 => do let (sb, next) ← decodeSubmessage buf fn wt cur endPos (decodeSignedBlockSlice depth'); pure ((r, a, bs.push sb, p), next)
  | 4 => do let (pr, next) ← decodeSubmessage buf fn wt cur endPos (decodeProofSlice depth'); pure ((r, a, bs, some pr), next)
  | _ => do let next ← skipField depth' buf fn wt cur endPos; pure ((r, a, bs, p), next)

private theorem decodeFields_blocks_list (depth' : Nat) (endPos : Nat)
    (r : Option UInt32) (a : Option SignedBlock) (p : Option Proof) (hd' : 2 ≤ depth') :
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
  | nil => intro pre post acc _ _ _; simp [encodeBlocksList]
  | cons b bs ih =>
      intro pre post acc hfit hend hebuf
      obtain ⟨hbfit, hbsz⟩ := hfit b List.mem_cons_self
      let fb := fieldMessage 3 (encodeSignedBlock b)
      have heq1 : pre ++ encodeBlocksList (b :: bs) ++ post = pre ++ fb ++ (encodeBlocksList bs ++ post) := by
        simp [encodeBlocksList, fb, ByteArray.append_assoc]
      have heq2 : pre ++ fb ++ (encodeBlocksList bs ++ post) = (pre ++ fb) ++ encodeBlocksList bs ++ post := by
        simp [ByteArray.append_assoc]
      have hsz_cons : (encodeBlocksList (b :: bs)).size = fb.size + (encodeBlocksList bs).size := by
        simp [encodeBlocksList, fb]
      have hle_b : pre.size + fb.size ≤ endPos := by rw [hsz_cons] at hend; omega
      rw [heq1, step_fieldMessage pre (encodeSignedBlock b) _ endPos 3 (by decide) (by decide) hle_b
        (r, a, acc, p) (r, a, acc.push b, p) _ (by
          unfold rawTokenStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeSubmessage_at pre (encodeSignedBlock b) _ endPos 3 (decodeSignedBlockSlice depth') b hbsz
            hle_b (by rw [← heq1]; exact hebuf) (decodeSignedBlockSlice_encodeSignedBlock depth' _ _ b hd' hbfit)])]
      rw [heq2, show pre.size + fb.size = (pre ++ fb).size by simp]
      rw [ih (pre ++ fb) post (acc.push b) (fun x hx => hfit x (List.mem_cons_of_mem b hx))
        (by simp [hsz_cons] at hend ⊢; omega) (by rw [← heq2, ← heq1]; exact hebuf)]
      rw [← heq2, ← heq1, ByteArray.size_append, hsz_cons, Nat.add_assoc,
        show acc.push b ++ bs.toArray = acc ++ (b :: bs).toArray from Array.ext' (by simp)]

theorem decodeRawTokenSlice_encodeRawToken (depth : Nat) (pre post : ByteArray)
    (tok : RawToken) (hd : 3 ≤ depth) (hfit : RawTokenFits64 tok) :
    decodeRawTokenSlice depth (pre ++ encodeRawToken tok ++ post) pre.size
      (pre.size + (encodeRawToken tok).size) = .ok tok := by
  obtain ⟨depth', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
  have hd' : 2 ≤ depth' := by omega
  rcases hfit with ⟨hauthFit, hauthSz, hblksFit, hprFit, hprSz⟩
  unfold decodeRawTokenSlice; dsimp only
  let f1 := match tok.rootKeyId with | none => ByteArray.empty | some id => fieldUInt32 1 id
  let f2 := fieldMessage 2 (encodeSignedBlock tok.authority)
  let f3 := encodeBlocksList tok.blocks.toList
  let f4 := fieldMessage 4 (encodeProof tok.proof)
  have henc_eq : encodeRawToken tok = f1 ++ f2 ++ f3 ++ f4 := by
    unfold encodeRawToken
    cases hr : tok.rootKeyId <;> simp [f1, f2, f3, f4, hr, ← Array.foldl_toList, foldl_encodeBlocks_eq]
  rw [henc_eq]
  let endPos := pre.size + (f1 ++ f2 ++ f3 ++ f4).size
  change (do
    let (rootId?, auth?, blks, proof?) ←
      decodeFields (pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post) pre.size endPos (none, none, #[], none)
        (rawTokenStep depth' (pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post) endPos)
    let authority ← requireField "Biscuit" "authority" auth?
    let proof ← requireField "Biscuit" "proof" proof?
    pure ({ rootKeyId := rootId?, authority, blocks := blks, proof } : RawToken)) = .ok tok
  have hsz_all : (f1 ++ f2 ++ f3 ++ f4).size = f1.size + f2.size + f3.size + f4.size := by simp
  have hstep1 :
      decodeFields (pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post) pre.size endPos (none, none, #[], none)
        (rawTokenStep depth' (pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post) endPos) =
      decodeFields ((pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ post)) (pre ++ f1).size endPos
        (tok.rootKeyId, none, #[], none)
        (rawTokenStep depth' ((pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ post)) endPos) := by
    have hb1 : pre ++ (f1 ++ f2 ++ f3 ++ f4) ++ post = pre ++ f1 ++ (f2 ++ f3 ++ f4 ++ post) := by simp [ByteArray.append_assoc]
    have hb2 : pre ++ f1 ++ (f2 ++ f3 ++ f4 ++ post) = (pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ post) := by simp [ByteArray.append_assoc]
    cases hr : tok.rootKeyId with
    | none => rw [hb1, hb2]; simp [f1, hr]
    | some id =>
        have hf1 : f1 = fieldUInt32 1 id := by simp [f1, hr]
        have hle1 : pre.size + f1.size ≤ endPos := by simp [endPos, hsz_all]; omega
        rw [hb1, hf1, step_fieldUInt32 pre _ endPos 1 id (by decide) (by decide) (by rw [← hf1]; exact hle1) _ _ _ (by
          unfold rawTokenStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeUInt32Field_at pre _ endPos 1 id (by rw [← hf1]; exact hle1)])]
        rw [← hf1, show pre.size + f1.size = (pre ++ f1).size by simp, hb2]
  rw [hstep1]
  have hle2 : (pre ++ f1).size + f2.size ≤ endPos := by simp [endPos, hsz_all]; omega
  rw [step_fieldMessage (pre ++ f1) (encodeSignedBlock tok.authority) _ endPos 2 (by decide) (by decide) hle2
    (tok.rootKeyId, none, #[], none) (tok.rootKeyId, some tok.authority, #[], none) _ (by
      unfold rawTokenStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at (pre ++ f1) (encodeSignedBlock tok.authority) _ endPos 2
        (decodeSignedBlockSlice depth') tok.authority hauthSz hle2 (by simp [endPos, hsz_all, f2]; omega)
        (decodeSignedBlockSlice_encodeSignedBlock depth' _ _ tok.authority hd' hauthFit)])]
  rw [show (pre ++ f1) ++ f2 ++ (f3 ++ f4 ++ post) = (pre ++ f1 ++ f2) ++ f3 ++ (f4 ++ post) by simp [ByteArray.append_assoc],
    show (pre ++ f1).size + f2.size = (pre ++ f1 ++ f2).size by simp]
  rw [decodeFields_blocks_list depth' endPos tok.rootKeyId (some tok.authority) none hd'
    tok.blocks.toList (pre ++ f1 ++ f2) (f4 ++ post) #[] hblksFit
    (by simp [endPos, hsz_all, f3]; omega) (by simp [endPos, hsz_all, f3]; omega)]
  simp only [Array.empty_append, Array.toArray_toList]
  have hle4 : (pre ++ f1 ++ f2 ++ f3).size + f4.size ≤ endPos := by simp [endPos, hsz_all]; omega
  rw [show (pre ++ f1 ++ f2) ++ f3 ++ (f4 ++ post) = (pre ++ f1 ++ f2 ++ f3) ++ f4 ++ post by simp [ByteArray.append_assoc],
    show (pre ++ f1 ++ f2).size + f3.size = (pre ++ f1 ++ f2 ++ f3).size by simp]
  rw [step_fieldMessage (pre ++ f1 ++ f2 ++ f3) (encodeProof tok.proof) post endPos 4 (by decide) (by decide) hle4
    (tok.rootKeyId, some tok.authority, tok.blocks, none)
    (tok.rootKeyId, some tok.authority, tok.blocks, some tok.proof) _ (by
      unfold rawTokenStep; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at (pre ++ f1 ++ f2 ++ f3) (encodeProof tok.proof) post endPos 4
        (decodeProofSlice depth') tok.proof hprSz hle4 (by simp [endPos, hsz_all, f4]; omega)
        (decodeProofSlice_encodeProof depth' _ post tok.proof hprFit)])]
  rw [show (pre ++ f1 ++ f2 ++ f3).size + f4.size = endPos by simp [endPos, hsz_all]; omega, decodeFields_empty]
  rfl

theorem rawToken_roundtrip (tok : RawToken) (limits : DecodeLimits := {})
    (hd : 3 ≤ limits.maxDepth) (hfit : RawTokenFits64 tok)
    (hlim : (encodeRawToken tok).size ≤ limits.maxMessageSize) :
    decodeRawToken (encodeRawToken tok) limits = .ok tok :=
  decodeTopLevel_of_slice limits _ _ tok hlim (decodeRawTokenSlice_encodeRawToken _ _ _ tok hd hfit)

theorem encodePublicKey_injective (pk1 pk2 : PublicKey)
    (h1 : pk1.bytes.size < UInt64.size) (h2 : pk2.bytes.size < UInt64.size)
    (heq : encodePublicKey pk1 = encodePublicKey pk2) : pk1 = pk2 :=
  injective_of_slice_roundtrip (d := 1)
    (decodePublicKeySlice_encodePublicKey 1 _ _ pk1 h1)
    (decodePublicKeySlice_encodePublicKey 1 _ _ pk2 h2) heq

theorem encodeSignedBlock_injective (b1 b2 : SignedBlock)
    (h1 : SignedBlockFits64 b1) (h2 : SignedBlockFits64 b2)
    (heq : encodeSignedBlock b1 = encodeSignedBlock b2) : b1 = b2 :=
  injective_of_slice_roundtrip (d := 2)
    (decodeSignedBlockSlice_encodeSignedBlock 2 _ _ b1 (by omega) h1)
    (decodeSignedBlockSlice_encodeSignedBlock 2 _ _ b2 (by omega) h2) heq

theorem encodeRawToken_injective (t1 t2 : RawToken)
    (h1 : RawTokenFits64 t1) (h2 : RawTokenFits64 t2)
    (heq : encodeRawToken t1 = encodeRawToken t2) : t1 = t2 :=
  injective_of_slice_roundtrip (d := 3)
    (decodeRawTokenSlice_encodeRawToken 3 _ _ t1 (by omega) h1)
    (decodeRawTokenSlice_encodeRawToken 3 _ _ t2 (by omega) h2) heq

/-! ### 2. Datalog & Exchange Message Round-Trips -/

private theorem decodeKindFfiFields_single (depth : Nat) (pre post : ByteArray) (k : UInt64) :
    decodeKindFfiFields depth (pre ++ fieldVarint 1 k ++ post)
      pre.size (pre.size + (fieldVarint 1 k).size) = .ok (some k, none) := by
  unfold decodeKindFfiFields
  rw [step_fieldVarint pre post _ 1 k (by decide) (by decide) (Nat.le_refl _)
    (none, none) (some k, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeVarintField_at pre post _ 1 k (Nat.le_refl _)])]
  rw [decodeFields_empty]

private theorem decodeKindFfiFields_pair (depth : Nat) (pre post : ByteArray) (k name : UInt64) :
    decodeKindFfiFields depth (pre ++ (fieldVarint 1 k ++ fieldVarint 2 name) ++ post)
      pre.size (pre.size + (fieldVarint 1 k ++ fieldVarint 2 name).size) =
      .ok (some k, some name) := by
  unfold decodeKindFfiFields
  let f1 := fieldVarint 1 k
  let f2 := fieldVarint 2 name
  have hle1 : pre.size + f1.size ≤ pre.size + (f1 ++ f2).size := by simp
  have hbuf1 : pre ++ (f1 ++ f2) ++ post = pre ++ f1 ++ (f2 ++ post) := by simp [ByteArray.append_assoc]
  have hbuf2 : pre ++ f1 ++ (f2 ++ post) = (pre ++ f1) ++ f2 ++ post := by simp [ByteArray.append_assoc]
  rw [hbuf1, step_fieldVarint pre (f2 ++ post) _ 1 k (by decide) (by decide) hle1
    (none, none) (some k, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeVarintField_at pre (f2 ++ post) _ 1 k hle1])]
  rw [hbuf2, show pre.size + f1.size = (pre ++ f1).size by simp]
  have hle2 : (pre ++ f1).size + f2.size ≤ pre.size + (f1 ++ f2).size := by simp [Nat.add_assoc]
  rw [step_fieldVarint (pre ++ f1) post _ 2 name (by decide) (by decide) hle2
    (some k, none) (some k, some name) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeVarintField_at (pre ++ f1) post _ 2 name hle2])]
  rw [show (pre ++ f1).size + f2.size = pre.size + (f1 ++ f2).size by simp [Nat.add_assoc],
    decodeFields_empty]

theorem decodeScopeSlice_encodeScope (depth : Nat) (pre post : ByteArray) (s : Scope) :
    decodeScopeSlice depth (pre ++ encodeScope s ++ post) pre.size
      (pre.size + (encodeScope s).size) = .ok s := by
  cases s with
  | authority =>
      unfold decodeScopeSlice encodeScope
      rw [step_fieldVarint pre post _ 1 0 (by decide) (by decide) (Nat.le_refl _)
        none (some .authority) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at pre post _ 1 0 (Nat.le_refl _)]; rfl)]
      rw [decodeFields_empty]; rfl
  | previous =>
      unfold decodeScopeSlice encodeScope
      rw [step_fieldVarint pre post _ 1 1 (by decide) (by decide) (Nat.le_refl _)
        none (some .previous) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at pre post _ 1 1 (Nat.le_refl _)]; rfl)]
      rw [decodeFields_empty]; rfl
  | publicKey idx =>
      unfold decodeScopeSlice encodeScope
      rw [step_fieldInt64 pre post _ 2 idx (by decide) (by decide) (Nat.le_refl _)
        none (some (.publicKey idx)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeInt64Field_at pre post _ 2 idx (Nat.le_refl _)])]
      rw [decodeFields_empty]; rfl

theorem decodeMapKeySlice_encodeMapKey (depth : Nat) (pre post : ByteArray) (k : MapKey) :
    decodeMapKeySlice depth (pre ++ encodeMapKey k ++ post) pre.size
      (pre.size + (encodeMapKey k).size) = .ok k := by
  cases k with
  | integer v =>
      unfold decodeMapKeySlice encodeMapKey
      rw [step_fieldInt64 pre post _ 1 v (by decide) (by decide) (Nat.le_refl _)
        none (some (.integer v)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeInt64Field_at pre post _ 1 v (Nat.le_refl _)])]
      rw [decodeFields_empty]; rfl
  | string sym =>
      unfold decodeMapKeySlice encodeMapKey
      rw [step_fieldVarint pre post _ 2 sym (by decide) (by decide) (Nat.le_refl _)
        none (some (.string sym)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeVarintField_at pre post _ 2 sym (Nat.le_refl _)])]
      rw [decodeFields_empty]; rfl

theorem decodeOpUnarySlice_encodeOpUnary (depth : Nat) (pre post : ByteArray) (u : OpUnary) :
    decodeOpUnarySlice depth (pre ++ encodeOpUnary u ++ post) pre.size
      (pre.size + (encodeOpUnary u).size) = .ok u := by
  unfold decodeOpUnarySlice encodeOpUnary
  cases u with
  | ffi name =>
      simp only [opUnaryKindToUInt64, Bind.bind, Except.bind, decodeKindFfiFields_pair]; rfl
  | _ =>
      simp only [opUnaryKindToUInt64, Bind.bind, Except.bind, decodeKindFfiFields_single]; rfl

theorem decodeOpBinarySlice_encodeOpBinary (depth : Nat) (pre post : ByteArray) (b : OpBinary) :
    decodeOpBinarySlice depth (pre ++ encodeOpBinary b ++ post) pre.size
      (pre.size + (encodeOpBinary b).size) = .ok b := by
  unfold decodeOpBinarySlice encodeOpBinary
  cases b with
  | ffi name =>
      simp only [opBinaryKindToUInt64, Bind.bind, Except.bind, decodeKindFfiFields_pair]; rfl
  | _ =>
      simp only [opBinaryKindToUInt64, Bind.bind, Except.bind, decodeKindFfiFields_single]; rfl

theorem scope_roundtrip (s : Scope) (limits : DecodeLimits := {})
    (hlim : (encodeScope s).size ≤ limits.maxMessageSize) :
    decodeScope (encodeScope s) limits = .ok s :=
  decodeTopLevel_of_slice limits _ _ s hlim (decodeScopeSlice_encodeScope _ _ _ s)

theorem mapKey_roundtrip (k : MapKey) (limits : DecodeLimits := {})
    (hlim : (encodeMapKey k).size ≤ limits.maxMessageSize) :
    decodeMapKey (encodeMapKey k) limits = .ok k :=
  decodeTopLevel_of_slice limits _ _ k hlim (decodeMapKeySlice_encodeMapKey _ _ _ k)

theorem opUnary_roundtrip (u : OpUnary) (limits : DecodeLimits := {})
    (hlim : (encodeOpUnary u).size ≤ limits.maxMessageSize) :
    decodeOpUnary (encodeOpUnary u) limits = .ok u :=
  decodeTopLevel_of_slice limits _ _ u hlim (decodeOpUnarySlice_encodeOpUnary _ _ _ u)

theorem opBinary_roundtrip (b : OpBinary) (limits : DecodeLimits := {})
    (hlim : (encodeOpBinary b).size ≤ limits.maxMessageSize) :
    decodeOpBinary (encodeOpBinary b) limits = .ok b :=
  decodeTopLevel_of_slice limits _ _ b hlim (decodeOpBinarySlice_encodeOpBinary _ _ _ b)

theorem thirdPartyBlockContents_roundtrip (c : ThirdPartyBlockContents) (limits : DecodeLimits := {})
    (hd : 2 ≤ limits.maxDepth)
    (h1 : c.payload.size < UInt64.size)
    (h2 : c.externalSignature.signature.size < UInt64.size)
    (h3 : c.externalSignature.publicKey.bytes.size < UInt64.size)
    (h4 : (encodePublicKey c.externalSignature.publicKey).size < UInt64.size)
    (h5 : (encodeExternalSignature c.externalSignature).size < UInt64.size)
    (hlim : (encodeThirdPartyBlockContents c).size ≤ limits.maxMessageSize) :
    decodeThirdPartyBlockContents (encodeThirdPartyBlockContents c) limits = .ok c := by
  refine decodeTopLevel_of_slice limits _ _ c hlim ?_
  obtain ⟨depth', hdeq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : limits.maxDepth ≠ 0)
  rw [hdeq]
  have hd' : 1 ≤ depth' := by omega
  unfold decodeThirdPartyBlockContentsSlice encodeThirdPartyBlockContents; dsimp only
  let f1 := fieldBytes 1 c.payload
  let f2 := fieldMessage 2 (encodeExternalSignature c.externalSignature)
  have hle1 : ByteArray.empty.size + f1.size ≤ ByteArray.empty.size + (f1 ++ f2).size := by simp
  have hbuf1 : ByteArray.empty ++ (f1 ++ f2) ++ ByteArray.empty = ByteArray.empty ++ f1 ++ f2 := by simp
  have hbuf2 : ByteArray.empty ++ f1 ++ f2 = f1 ++ f2 ++ ByteArray.empty := by simp
  rw [hbuf1, step_fieldBytes ByteArray.empty c.payload f2 _ 1 (by decide) (by decide) hle1
    (none, none) (some c.payload, none) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeBytesField_at ByteArray.empty c.payload f2 _ 1 h1 hle1 (by simp [f1])])]
  rw [hbuf2, show ByteArray.empty.size + f1.size = f1.size by simp]
  have hle2 : f1.size + f2.size ≤ ByteArray.empty.size + (f1 ++ f2).size := by simp
  rw [step_fieldMessage f1 (encodeExternalSignature c.externalSignature) ByteArray.empty _ 2
    (by decide) (by decide) hle2 (some c.payload, none) (some c.payload, some c.externalSignature) _ (by
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [decodeSubmessage_at f1 (encodeExternalSignature c.externalSignature) ByteArray.empty _ 2
        (decodeExternalSignatureSlice depth') c.externalSignature h5 hle2 (by simp [f1, f2])
        (decodeExternalSignatureSlice_encodeExternalSignature depth' _ ByteArray.empty
          c.externalSignature hd' h2 h3 h4)])]
  rw [show f1.size + f2.size = ByteArray.empty.size + (f1 ++ f2).size by simp, decodeFields_empty]
  rfl

/-! ### 3. `Origin` Round-Trip & Overflow Rejection -/

theorem decodeOriginSlice_encodeOrigin (depth : Nat) (pre post : ByteArray)
    (o : Origin) (hd : 1 ≤ depth) (hfit : o.fitsUInt32 = true) :
    decodeOriginSlice depth (pre ++ encodeOrigin o ++ post) pre.size
      (pre.size + (encodeOrigin o).size) = .ok o := by
  obtain ⟨depth', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
  cases o with
  | authorizer =>
      unfold decodeOriginSlice encodeOrigin; dsimp only
      rw [step_fieldMessage pre encodeEmpty post _ 1 (by decide) (by decide) (Nat.le_refl _)
        none (some Origin.authorizer) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeSubmessage_at pre encodeEmpty post _ 1 (decodeEmptySlice depth') ()
            (by decide) (Nat.le_refl _) (by simp)
            (by unfold decodeEmptySlice; simp [encodeEmpty, decodeFields_empty])])]
      rw [decodeFields_empty]; rfl
  | block id =>
      have hlt : id < UInt32.size := by simpa [Origin.fitsUInt32] using hfit
      unfold decodeOriginSlice encodeOrigin; dsimp only
      simp only [hlt, ↓reduceIte]
      rw [step_fieldUInt32 pre post _ 2 id.toUInt32 (by decide) (by decide) (Nat.le_refl _)
        none (some (Origin.block id.toUInt32.toNat)) _ (by
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [decodeUInt32Field_at pre post _ 2 id.toUInt32 (Nat.le_refl _)])]
      have hnat : id.toUInt32.toNat = id := Nat.mod_eq_of_lt hlt
      rw [decodeFields_empty, hnat]; rfl

theorem origin_roundtrip (o : Origin) (limits : DecodeLimits := {})
    (hfit : o.fitsUInt32 = true)
    (hd : 1 ≤ limits.maxDepth)
    (hlim : (encodeOrigin o).size ≤ limits.maxMessageSize) :
    decodeOrigin (encodeOrigin o) limits = .ok o :=
  decodeTopLevel_of_slice limits _ _ o hlim
    (decodeOriginSlice_encodeOrigin _ _ _ o hd hfit)

theorem decodeOrigin_encodeOrigin_overflow (id : Nat) (limits : DecodeLimits := {})
    (hge : ¬id < UInt32.size) :
    ∃ e, decodeOrigin (encodeOrigin (.block id)) limits = .error e := by
  unfold decodeOrigin decodeTopLevel encodeOrigin
  simp only [hge, ↓reduceIte]
  by_cases hsz : (fieldVarint 2 (UInt64.ofNat UInt32.size)).size > limits.maxMessageSize
  · exact ⟨.sizeLimitExceeded, by simp [hsz]⟩
  · simp only [hsz, ↓reduceIte]
    cases hd : limits.maxDepth with
    | zero => exact ⟨.depthLimitExceeded, rfl⟩
    | succ depth' =>
        refine ⟨.malformedVarint, ?_⟩
        let f := fieldVarint 2 (UInt64.ofNat UInt32.size)
        have hpos_tag : 0 < (encodeTag 2 .varint).size := encodeVarint_size_pos _
        have hszf : f.size = (encodeTag 2 .varint).size + (encodeVarint (UInt64.ofNat UInt32.size)).size :=
          ByteArray.size_append
        have hpos_f : 0 < f.size := by
          have := encodeVarint_size_pos (UInt64.ofNat UInt32.size); omega
        have htag : decodeTag f 0 = .ok (2, .varint, (encodeTag 2 .varint).size) := by
          simpa [f, fieldVarint] using decodeTag_at ByteArray.empty (encodeVarint (UInt64.ofNat UInt32.size))
            2 .varint (by decide) (by decide)
        have hvar : decodeVarint f (encodeTag 2 .varint).size =
            .ok (UInt64.ofNat UInt32.size, f.size) := by
          simpa [f, fieldVarint, hszf] using decodeVarint_at (encodeTag 2 .varint) ByteArray.empty
            (UInt64.ofNat UInt32.size)
        have hov : (UInt64.ofNat UInt32.size > 0xFFFFFFFF) = true := by decide
        have hdu32 : decodeUInt32Field f 2 .varint (encodeTag 2 .varint).size f.size =
            .error .malformedVarint := by
          unfold decodeUInt32Field decodeUInt32
          rw [expectWireType_self]
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hvar, hov, ↓reduceIte]
          rfl
        unfold decodeOriginSlice
        change (decodeFields f 0 f.size none _ >>= requireField "Origin" "Content") =
          .error .malformedVarint
        unfold decodeFields
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f.size ≠ 0)
        conv => lhs; arg 1; rw [show f.size - 0 = k + 1 by omega]
        unfold decodeFieldsLoop
        dsimp only [f] at hdu32
        simp only [show ¬(0 ≥ f.size) by omega, ↓reduceIte, htag,
          show ¬((encodeTag 2 .varint).size > f.size) by omega, hdu32, Bind.bind, Except.bind]

theorem decodeOrigin_encodeOrigin_eq (o o' : Origin) (limits : DecodeLimits := {})
    (h : decodeOrigin (encodeOrigin o) limits = .ok o') : o' = o := by
  by_cases hfit : o.fitsUInt32 = true
  · by_cases hsz : (encodeOrigin o).size ≤ limits.maxMessageSize
    · cases hd : limits.maxDepth with
      | zero =>
          unfold decodeOrigin decodeTopLevel at h
          simp only [show ¬((encodeOrigin o).size > limits.maxMessageSize) by omega, ↓reduceIte, hd,
            decodeOriginSlice] at h
          cases h
      | succ depth' =>
          have hok := origin_roundtrip o limits hfit (by omega) hsz
          rw [hok] at h
          exact (Except.ok.inj h).symm
    · unfold decodeOrigin decodeTopLevel at h
      simp only [show (encodeOrigin o).size > limits.maxMessageSize by omega, ↓reduceIte] at h
      cases h
  · cases o with
    | authorizer => simp [Origin.fitsUInt32] at hfit
    | block id =>
        have hge : ¬id < UInt32.size := by simpa [Origin.fitsUInt32] using hfit
        obtain ⟨e, he⟩ := decodeOrigin_encodeOrigin_overflow id limits hge
        rw [he] at h
        cases h

end BiscuitProofs.Format
