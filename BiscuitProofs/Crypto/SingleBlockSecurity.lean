import BiscuitProofs.Crypto.VerifySpec

/-! Single-block `VCVio` EUF-CMA security reductions for Eclipse Biscuit:
- `seal_immutability`: extending a sealed token reduces to EUF-CMA under `pk_n`.
- `third_party_non_transplantable`: replaying/forging an external signature reduces to EUF-CMA under `external_pk`.
- `attenuation_non_stripping`: dropping/replacing block `i ≥ 1` reduces to EUF-CMA under `pk_{i-1}`. -/

namespace BiscuitProofs.Crypto

open Biscuit.Crypto Biscuit.Crypto.Payload
open OracleComp OracleSpec MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

private def setLastNextKey (alg : Algorithm) (prefixTok : RawToken) (pk : ByteArray) : RawToken :=
  match h : prefixTok.blocks.size with
  | 0 => { prefixTok with authority := { prefixTok.authority with nextKey := ⟨alg, pk⟩ } }
  | k + 1 =>
      let last := prefixTok.blocks[k]'(by omega)
      { prefixTok with blocks := prefixTok.blocks.set k { last with nextKey := ⟨alg, pk⟩ } (by omega) }

private lemma probComp_evalDist_le_of_joint {α : Type}
    (exp₁ exp₂ : ProbComp Bool) (joint : ProbComp α) (f g : α → Bool)
    (h₁ : 𝒟[exp₁] {true} = 𝒟[joint >>= fun t => pure (f t)] {true})
    (h₂ : 𝒟[exp₂] {true} = 𝒟[joint >>= fun t => pure (g t)] {true})
    (himp : ∀ x ∈ support joint, f x = true → g x = true) :
    ProbCompRuntime.probComp.evalDist exp₁ {true} ≤
      ProbCompRuntime.probComp.evalDist exp₂ {true} := by
  rw [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist, h₁, h₂]
  exact evalDist_bind_pure_bool_le joint f g himp

/-! ## 1. Seal Immutability (`seal_immutability`) -/

/-- Replace `prefixTok.lastBlock.nextKey` with `⟨alg, pk⟩` and set `proof := .finalSignature finalSig`. -/
def makeSealedPrefix (alg : Algorithm) (prefixTok : RawToken) (pk : ByteArray)
    (finalSig : Signature) : RawToken :=
  { setLastNextKey alg prefixTok pk with proof := .finalSignature finalSig }

/-- Adversary attempting to extend a sealed token without knowing the final ephemeral secret key. -/
structure SealImmutabilityAdversary where
  main (sealedTok : RawToken) : ProbComp RawToken

/-- Winning condition for extending a sealed token with a v1 attenuation block under `pk`. -/
noncomputable def sealImmutabilityWin (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (pk : ByteArray) (tok' : RawToken) : Bool :=
  decide (verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
    prefixTok.blocks.size < tok'.blocks.size ∧
    blockKey rootPk tok' (prefixTok.blocks.size + 1) = ⟨alg, pk⟩ ∧
    (blockAt tok' (prefixTok.blocks.size + 1)).version = 1)

/-- Seal immutability security experiment. -/
noncomputable def sealImmutabilityExperiment (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (adv : SealImmutabilityAdversary) : ProbComp Bool := do
  let (pk, sk) ← (S.algOf alg).keygen
  let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
  let finalSig ← (S.algOf alg).sign pk sk sealMsg
  let tok' ← adv.main (makeSealedPrefix alg prefixTok pk finalSig)
  pure (sealImmutabilityWin S alg rootPk prefixTok pk tok')

/-- Seal immutability advantage. -/
noncomputable def sealImmutabilityAdvantage (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (adv : SealImmutabilityAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (sealImmutabilityExperiment S alg rootPk prefixTok adv) {true}

/-- Explicit black-box EUF-CMA reduction for seal immutability: queries the signing oracle once on
    the seal payload, feeds the sealed token to `adv`, and extracts the appended v1 block signature. -/
def sealImmutabilityReduction (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (prefixTok : RawToken) (adv : SealImmutabilityAdversary) :
    SignatureAlg.UnforgeableAdversary (S.algOf alg) where
  main pk := do
    let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
    let finalSig ← signQuery sealMsg
    let tok' ← liftProb (adv.main (makeSealedPrefix alg prefixTok pk finalSig))
    let idx := prefixTok.blocks.size + 1
    let msg := match blockPayloadAt tok' idx with
      | .ok m => m
      | .error _ => ByteArray.empty
    pure (msg, (blockAt tok' idx).signature)

/-- **Seal Immutability**: extending a sealed token with a v1 attenuation block reduces directly to
    EUF-CMA under the sealing key `pk_n`, using `sealPayload_ne_blockPayloadV1` for freshness. -/
theorem seal_immutability
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (rootPk : PublicKey)
    (prefixTok : RawToken)
    (hproto : prefixTok.lastBlock.block.size = 0 ∨ prefixTok.lastBlock.block.get! 0 ≠ 0)
    (adv : SealImmutabilityAdversary) :
    sealImmutabilityAdvantage S alg rootPk prefixTok adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (sealImmutabilityReduction S alg prefixTok adv) := by
  let joint : ProbComp (ByteArray × ByteArray × Signature × RawToken) := do
    let (pk, sk) ← (S.algOf alg).keygen
    let sealMsg := Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature
    let finalSig ← (S.algOf alg).sign pk sk sealMsg
    let tok' ← adv.main (makeSealedPrefix alg prefixTok pk finalSig)
    pure (pk, sealMsg, finalSig, tok')
  let idx := prefixTok.blocks.size + 1
  let f : ByteArray × ByteArray × Signature × RawToken → Bool :=
    fun t => sealImmutabilityWin S alg rootPk prefixTok t.1 t.2.2.2
  let g : ByteArray × ByteArray × Signature × RawToken → Bool := fun t =>
    let msg := match blockPayloadAt t.2.2.2 idx with | .ok m => m | .error _ => ByteArray.empty
    !QueryLog.wasQueried ([⟨t.2.1, t.2.2.1⟩] : QueryLog (ByteArray →ₒ ByteArray)) msg &&
      S.verifyFn alg t.1 msg (blockAt t.2.2.2 idx).signature
  refine probComp_evalDist_le_of_joint _ _ joint f g
    (by congr 1; simp [sealImmutabilityExperiment, joint, f])
    (by
      congr 1
      unfold SignatureAlg.unforgeableExperiment sealImmutabilityReduction
      simp only [runWithSigningOracle_bind, runWithSigningOracle_signQuery,
        runWithSigningOracle_liftProb, runWithSigningOracle_pure, S.verify_eq,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.append_nil,
        joint, g, idx]
      convert rfl) ?_
  rintro ⟨pk, sealMsg, finalSig, tok'⟩ hsupp hf
  have hwin : verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
      prefixTok.blocks.size < tok'.blocks.size ∧
      blockKey rootPk tok' idx = ⟨alg, pk⟩ ∧
      (blockAt tok' idx).version = 1 := by
    simpa [f, sealImmutabilityWin, idx] using hf
  obtain ⟨hver, hlt, hkey, hblkVer⟩ := hwin
  have hvalid := (verifyChain_ok_iff S rootPk tok' true).mp hver
  obtain ⟨msg, hmsg, hvf⟩ := hvalid.2.1 idx (by omega)
  have hsealEq : sealMsg = Payload.sealPayload prefixTok.lastBlock.block ⟨alg, pk⟩ prefixTok.lastBlock.signature := by
    unfold joint at hsupp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
    rcases hsupp with ⟨⟨_, _⟩, _, _, _, _, _, heq⟩
    cases heq; rfl
  have hmsgEq : msg = Payload.blockPayloadV1 (blockAt tok' idx).block (blockAt tok' idx).nextKey
      (prevSigAt tok' idx) ((blockAt tok' idx).externalSignature.map (·.signature)) := by
    dsimp only [blockPayloadAt] at hmsg
    rw [hblkVer] at hmsg
    rw [prevSigAt_succ] at hmsg ⊢
    simp only [Payload.blockPayload, Option.isNone_some, Bool.false_and] at hmsg
    exact (Except.ok.inj hmsg).symm
  have hne : sealMsg ≠ msg := by
    rw [hsealEq, hmsgEq]
    exact sealPayload_ne_blockPayloadV1 _ _ _ _ _ _ _ hproto
  have hnotQ := wasQueried_singleton_eq_false (σ := finalSig) hne
  rw [hkey] at hvf
  simp [g, hmsg, hnotQ, hvf]

/-! ## 2. Third-Party Non-Transplantability (`third_party_non_transplantable`) -/

/-- Interactive oracle issuing third-party external signatures over `(blockData, prevSig)`. -/
abbrev ThirdPartyOracleSpec : OracleSpec (ByteArray × Signature) := (ByteArray × Signature) →ₒ ByteArray

/-- Adversary with access to a third-party external-signature issuer oracle. -/
structure ThirdPartyAdversary where
  main (extPk : ByteArray) :
    OracleComp (unifSpec + ThirdPartyOracleSpec) (PublicKey × RawToken × Nat)

/-- External issuer oracle: signs `externalPayloadV1 d ps` under `(extPk, extSk)`. -/
def thirdPartyIssuerImpl (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (extPk extSk : ByteArray) : QueryImpl ThirdPartyOracleSpec ProbComp where
  toFun q := (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2)

/-- Translate each third-party query `(d, ps)` into a signing-oracle query `externalPayloadV1 d ps`. -/
def thirdPartyTranslateImpl :
    QueryImpl ThirdPartyOracleSpec (OracleComp (unifSpec + (ByteArray →ₒ ByteArray))) where
  toFun q := signQuery (Payload.externalPayloadV1 q.1 q.2)

private lemma runWithSigningOracle_translateThirdParty
    (S : DeterministicSuite unifSpec) (extAlg : Algorithm) (extPk extSk : ByteArray)
    {α : Type} (oa : OracleComp (unifSpec + ThirdPartyOracleSpec) α) :
    (S.algOf extAlg).runWithSigningOracle extPk extSk
      (simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl) oa) =
    (fun (res : α × QueryLog ThirdPartyOracleSpec) =>
      (res.1, res.2.map fun e => ⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩)) <$>
      OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp [OracleComp.runWithLoggedOracle]
  | query_bind q k ih =>
      cases q with
      | inl n =>
          have hL : (S.algOf extAlg).runWithSigningOracle extPk extSk
              (simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl)
                (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n)))) =
              (·, []) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := by
            have hstep : simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl)
                (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n))) =
                liftProb (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl
            exact (congrArg ((S.algOf extAlg).runWithSigningOracle extPk extSk) hstep).trans
              (runWithSigningOracle_liftProb extPk extSk _)
          have hR : (simulateQ (unifSpec.passthrough +
              (thirdPartyIssuerImpl S extAlg extPk extSk).withLogging)
              (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n)))).run =
              (·, []) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl
          simp only [simulateQ_bind, runWithSigningOracle_bind, hL,
            OracleComp.runWithLoggedOracle, WriterT.run_bind] at ih ⊢
          rw [hR]
          simp only [ih, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.nil_append]
      | inr req =>
          have hL : (S.algOf extAlg).runWithSigningOracle extPk extSk
              (simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl)
                (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inr req)))) = (do
              let σ ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 req.1 req.2)
              pure (σ, [⟨Payload.externalPayloadV1 req.1 req.2, σ⟩])) := by
            simp [thirdPartyTranslateImpl, simulateQ_query]
          have hR : (simulateQ (unifSpec.passthrough +
              (thirdPartyIssuerImpl S extAlg extPk extSk).withLogging)
              (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inr req)))).run = (do
              let σ ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 req.1 req.2)
              pure (σ, [⟨req, σ⟩])) := by
            simp [thirdPartyIssuerImpl, simulateQ_query, QueryImpl.withLogging_apply, WriterT.run_bind]
          simp only [simulateQ_bind, runWithSigningOracle_bind, hL, ih,
            OracleComp.runWithLoggedOracle, WriterT.run_bind]
          rw [hR]
          simp [map_eq_bind_pure_comp]

/-- Winning condition for transplanting/forging a third-party block under `extPk` onto a fresh
    `(blockData, prevSig)` lineage (all blockData `\0PREVSIG`-free). -/
noncomputable def thirdPartyTransplantWin (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (extPk : ByteArray) (rootPk : PublicKey) (tok : RawToken) (blkIdx : Nat)
    (log : QueryLog ThirdPartyOracleSpec) : Bool :=
  decide (verifyChain S.toSignatureSuite rootPk tok true = .ok () ∧
    1 ≤ blkIdx ∧ blkIdx ≤ tok.blocks.size ∧
    (∃ ext, (blockAt tok blkIdx).externalSignature = some ext ∧
      ext.publicKey = ⟨extAlg, extPk⟩) ∧
    NoSublist (tagPrefixList "PREVSIG") (blockAt tok blkIdx).block.data.toList ∧
    (∀ e ∈ log, NoSublist (tagPrefixList "PREVSIG") e.1.1.data.toList) ∧
    (∀ ps, prevSigAt tok blkIdx = some ps → log.wasQueried ((blockAt tok blkIdx).block, ps) = false))

/-- Third-party non-transplantability experiment. -/
noncomputable def thirdPartyTransplantExperiment (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (adv : ThirdPartyAdversary) : ProbComp Bool := do
  let (extPk, extSk) ← (S.algOf extAlg).keygen
  let ((rootPk, tok, blkIdx), log) ←
    OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) (adv.main extPk)
  pure (thirdPartyTransplantWin S extAlg extPk rootPk tok blkIdx log)

/-- Third-party non-transplantability advantage. -/
noncomputable def thirdPartyTransplantAdvantage (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (adv : ThirdPartyAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (thirdPartyTransplantExperiment S extAlg adv) {true}

/-- Explicit black-box EUF-CMA reduction for third-party non-transplantability. -/
def thirdPartyReduction (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (adv : ThirdPartyAdversary) : SignatureAlg.UnforgeableAdversary (S.algOf extAlg) where
  main extPk := do
    let (_, tok, blkIdx) ← simulateQ (unifSpec.passthrough + thirdPartyTranslateImpl) (adv.main extPk)
    let blk := blockAt tok blkIdx
    let msg := match prevSigAt tok blkIdx with
      | some ps => Payload.externalPayloadV1 blk.block ps
      | none    => ByteArray.empty
    let sig := match blk.externalSignature with
      | some ext => ext.signature
      | none     => ByteArray.empty
    pure (msg, sig)

/-- **Third-Party Non-Transplantability**: replaying an `ExternalSignature` onto a token with a
    different `prevSig` (or forging a new third-party block) reduces directly to EUF-CMA under
    `external_pk`, via `\0PREVSIG\0` injectivity (`externalPayloadV1_injective`). -/
theorem third_party_non_transplantable
    (S : DeterministicSuite unifSpec) (extAlg : Algorithm) (adv : ThirdPartyAdversary) :
    thirdPartyTransplantAdvantage S extAlg adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (thirdPartyReduction S extAlg adv) := by
  let joint : ProbComp (ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec) := do
    let (extPk, extSk) ← (S.algOf extAlg).keygen
    let ((rootPk, tok, blkIdx), log) ←
      OracleComp.runWithLoggedOracle (thirdPartyIssuerImpl S extAlg extPk extSk) (adv.main extPk)
    pure (extPk, rootPk, tok, blkIdx, log)
  let f : ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec → Bool :=
    fun t => thirdPartyTransplantWin S extAlg t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  let g : ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec → Bool := fun t =>
    let tok := t.2.2.1
    let blkIdx := t.2.2.2.1
    let blk := blockAt tok blkIdx
    let msg := match prevSigAt tok blkIdx with
      | some ps => Payload.externalPayloadV1 blk.block ps
      | none    => ByteArray.empty
    let sig := match blk.externalSignature with
      | some ext => ext.signature
      | none     => ByteArray.empty
    let mappedLog : QueryLog (ByteArray →ₒ ByteArray) :=
      t.2.2.2.2.map fun e => ⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩
    !QueryLog.wasQueried mappedLog msg && S.verifyFn extAlg t.1 msg sig
  refine probComp_evalDist_le_of_joint _ _ joint f g
    (by congr 1; simp [thirdPartyTransplantExperiment, joint, f])
    (by
      congr 1
      unfold SignatureAlg.unforgeableExperiment thirdPartyReduction
      simp only [runWithSigningOracle_bind, runWithSigningOracle_translateThirdParty,
        runWithSigningOracle_pure, S.verify_eq, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, List.append_nil, joint, g]
      convert rfl) ?_
  rintro ⟨extPk, rootPk, tok, blkIdx, log⟩ _ hf
  have hwin : verifyChain S.toSignatureSuite rootPk tok true = .ok () ∧
      1 ≤ blkIdx ∧ blkIdx ≤ tok.blocks.size ∧
      (∃ ext, (blockAt tok blkIdx).externalSignature = some ext ∧ ext.publicKey = ⟨extAlg, extPk⟩) ∧
      NoSublist (tagPrefixList "PREVSIG") (blockAt tok blkIdx).block.data.toList ∧
      (∀ e ∈ log, NoSublist (tagPrefixList "PREVSIG") e.1.1.data.toList) ∧
      (∀ ps, prevSigAt tok blkIdx = some ps → log.wasQueried ((blockAt tok blkIdx).block, ps) = false) := by
    simpa [f, thirdPartyTransplantWin] using hf
  obtain ⟨hver, hge1, hle, ⟨ext, hext, hextPk⟩, hnsBlk, hnsLog, hfresh⟩ := hwin
  have hvalid := (verifyChain_ok_iff S rootPk tok true).mp hver
  obtain ⟨ps, hps, hev⟩ := hvalid.2.2.1 blkIdx hge1 hle ext hext
  rw [hextPk] at hev
  have hnotQ : QueryLog.wasQueried (log.map (fun e => (⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩ :
      (t : (ByteArray →ₒ ByteArray).Domain) × (ByteArray →ₒ ByteArray).Range t)))
      (Payload.externalPayloadV1 (blockAt tok blkIdx).block ps) = false := by
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨_, ⟨e, he_log, rfl⟩, heq_msg⟩ := hmem
    obtain ⟨hd, hp⟩ := externalPayloadV1_injective (hnsLog e he_log) hnsBlk heq_msg
    have hq_false := hfresh ps hps
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst] at hq_false
    have hmem' : ((blockAt tok blkIdx).block, ps) ∈ log.map (·.fst) :=
      List.mem_map.mpr ⟨e, he_log, by cases e with | mk q σ => cases q; simp at hd hp; subst hd; subst hp; rfl⟩
    exact (fun (inst : Decidable (((blockAt tok blkIdx).block, ps) ∈ log.map (·.fst)))
      (h : @decide _ inst = false) => @of_decide_eq_false _ inst h hmem') _ hq_false
  simp [g, hps, hext, hnotQ, hev]

/-- Guarded external issuer oracle: signs `externalPayloadV1 d ps` only when `allow3P (d, ps) = true`;
    otherwise returns `ByteArray.empty` without touching `extSk`. -/
def guardedThirdPartyIssuerImpl (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (extPk extSk : ByteArray) (allow3P : ByteArray × Signature → Bool) :
    QueryImpl ThirdPartyOracleSpec ProbComp where
  toFun q :=
    if allow3P q then (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 q.1 q.2)
    else pure ByteArray.empty

/-- Translate each `allow3P`-accepted third-party query `(d, ps)` into `signQuery (externalPayloadV1 d ps)`;
    rejected queries return `ByteArray.empty` locally. -/
def guardedThirdPartyTranslateImpl (allow3P : ByteArray × Signature → Bool) :
    QueryImpl ThirdPartyOracleSpec (OracleComp (unifSpec + (ByteArray →ₒ ByteArray))) where
  toFun q :=
    if allow3P q then signQuery (Payload.externalPayloadV1 q.1 q.2)
    else pure ByteArray.empty

/-- Running `guardedThirdPartyTranslateImpl` under `runWithSigningOracle` matches
    `runWithLoggedOracle (guardedThirdPartyIssuerImpl ...)`, logging only `allow3P`-accepted queries. -/
theorem runWithSigningOracle_translateGuardedThirdParty
    (S : DeterministicSuite unifSpec) (extAlg : Algorithm) (extPk extSk : ByteArray)
    (allow3P : ByteArray × Signature → Bool)
    {α : Type} (oa : OracleComp (unifSpec + ThirdPartyOracleSpec) α) :
    (S.algOf extAlg).runWithSigningOracle extPk extSk
      (simulateQ (unifSpec.passthrough + guardedThirdPartyTranslateImpl allow3P) oa) =
    (fun (res : α × QueryLog ThirdPartyOracleSpec) =>
      (res.1, (res.2.filter fun e => allow3P e.1).map
        fun e => ⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩)) <$>
      OracleComp.runWithLoggedOracle (guardedThirdPartyIssuerImpl S extAlg extPk extSk allow3P) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp [OracleComp.runWithLoggedOracle]
  | query_bind q k ih =>
      cases q with
      | inl n =>
          have hL : (S.algOf extAlg).runWithSigningOracle extPk extSk
              (simulateQ (unifSpec.passthrough + guardedThirdPartyTranslateImpl allow3P)
                (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n)))) =
              (·, []) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := by
            have hstep : simulateQ (unifSpec.passthrough + guardedThirdPartyTranslateImpl allow3P)
                (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n))) =
                liftProb (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl
            exact (congrArg ((S.algOf extAlg).runWithSigningOracle extPk extSk) hstep).trans
              (runWithSigningOracle_liftProb extPk extSk _)
          have hR : (simulateQ (unifSpec.passthrough +
              (guardedThirdPartyIssuerImpl S extAlg extPk extSk allow3P).withLogging)
              (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inl n)))).run =
              (·, []) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) := rfl
          simp only [simulateQ_bind, runWithSigningOracle_bind, hL,
            OracleComp.runWithLoggedOracle, WriterT.run_bind] at ih ⊢
          rw [hR]
          simp only [ih, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.nil_append]
      | inr req =>
          cases hallow : allow3P req with
          | false =>
              have hL : (S.algOf extAlg).runWithSigningOracle extPk extSk
                  (simulateQ (unifSpec.passthrough + guardedThirdPartyTranslateImpl allow3P)
                    (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inr req)))) =
                  pure (ByteArray.empty, []) := by
                simp [guardedThirdPartyTranslateImpl, hallow, simulateQ_query]
              have hR : (simulateQ (unifSpec.passthrough +
                  (guardedThirdPartyIssuerImpl S extAlg extPk extSk allow3P).withLogging)
                  (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inr req)))).run =
                  pure (ByteArray.empty, [⟨req, ByteArray.empty⟩]) := by
                simp [guardedThirdPartyIssuerImpl, hallow, simulateQ_query,
                  QueryImpl.withLogging_apply, WriterT.run_bind]
              simp only [simulateQ_bind, runWithSigningOracle_bind, hL, ih,
                OracleComp.runWithLoggedOracle, WriterT.run_bind]
              rw [hR]
              simp [map_eq_bind_pure_comp, hallow]
          | true =>
              have hL : (S.algOf extAlg).runWithSigningOracle extPk extSk
                  (simulateQ (unifSpec.passthrough + guardedThirdPartyTranslateImpl allow3P)
                    (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inr req)))) = (do
                  let σ ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 req.1 req.2)
                  pure (σ, [⟨Payload.externalPayloadV1 req.1 req.2, σ⟩])) := by
                simp [guardedThirdPartyTranslateImpl, hallow, simulateQ_query]
              have hR : (simulateQ (unifSpec.passthrough +
                  (guardedThirdPartyIssuerImpl S extAlg extPk extSk allow3P).withLogging)
                  (liftM (OracleSpec.query (spec := unifSpec + ThirdPartyOracleSpec) (Sum.inr req)))).run = (do
                  let σ ← (S.algOf extAlg).sign extPk extSk (Payload.externalPayloadV1 req.1 req.2)
                  pure (σ, [⟨req, σ⟩])) := by
                simp [guardedThirdPartyIssuerImpl, hallow, simulateQ_query,
                  QueryImpl.withLogging_apply, WriterT.run_bind]
              simp only [simulateQ_bind, runWithSigningOracle_bind, hL, ih,
                OracleComp.runWithLoggedOracle, WriterT.run_bind]
              rw [hR]
              simp [map_eq_bind_pure_comp, hallow]

/-- One-sided winning condition for transplanting/forging a third-party block under `extPk`
    against a guarded oracle: requires `\0PREVSIG` delimiter-freeness and no leading-zero extension
    only against `allow3P`-accepted oracle queries (no `NoSublist` hypothesis on the adversary block). -/
noncomputable def thirdPartyTransplantOneSidedWin (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (extPk : ByteArray) (allow3P : ByteArray × Signature → Bool)
    (rootPk : PublicKey) (tok : RawToken) (blkIdx : Nat)
    (log : QueryLog ThirdPartyOracleSpec) : Bool :=
  decide (verifyChain S.toSignatureSuite rootPk tok true = .ok () ∧
    1 ≤ blkIdx ∧ blkIdx ≤ tok.blocks.size ∧
    (∃ ext, (blockAt tok blkIdx).externalSignature = some ext ∧
      ext.publicKey = ⟨extAlg, extPk⟩) ∧
    (∀ e ∈ log, allow3P e.1 = true →
      NoSublist (tagPrefixList "PREVSIG") e.1.1.data.toList ∧
      ∀ rest, (blockAt tok blkIdx).block.data.toList ≠ e.1.1.data.toList ++ 0 :: rest) ∧
    (∀ ps, prevSigAt tok blkIdx = some ps →
      ∀ e ∈ log, allow3P e.1 = true → e.1 ≠ ((blockAt tok blkIdx).block, ps)))

/-- Guarded third-party non-transplantability experiment. -/
noncomputable def guardedThirdPartyTransplantExperiment (S : DeterministicSuite unifSpec)
    (extAlg : Algorithm) (allow3P : ByteArray × Signature → Bool)
    (adv : ThirdPartyAdversary) : ProbComp Bool := do
  let (extPk, extSk) ← (S.algOf extAlg).keygen
  let ((rootPk, tok, blkIdx), log) ←
    OracleComp.runWithLoggedOracle (guardedThirdPartyIssuerImpl S extAlg extPk extSk allow3P)
      (adv.main extPk)
  pure (thirdPartyTransplantOneSidedWin S extAlg extPk allow3P rootPk tok blkIdx log)

/-- Guarded third-party non-transplantability advantage. -/
noncomputable def guardedThirdPartyTransplantAdvantage (S : DeterministicSuite unifSpec)
    (extAlg : Algorithm) (allow3P : ByteArray × Signature → Bool)
    (adv : ThirdPartyAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist
    (guardedThirdPartyTransplantExperiment S extAlg allow3P adv) {true}

/-- Explicit black-box EUF-CMA reduction for the guarded third-party oracle. -/
def guardedThirdPartyReduction (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (allow3P : ByteArray × Signature → Bool) (adv : ThirdPartyAdversary) :
    SignatureAlg.UnforgeableAdversary (S.algOf extAlg) where
  main extPk := do
    let (_, tok, blkIdx) ←
      simulateQ (unifSpec.passthrough + guardedThirdPartyTranslateImpl allow3P) (adv.main extPk)
    let blk := blockAt tok blkIdx
    let msg := match prevSigAt tok blkIdx with
      | some ps => Payload.externalPayloadV1 blk.block ps
      | none    => ByteArray.empty
    let sig := match blk.externalSignature with
      | some ext => ext.signature
      | none     => ByteArray.empty
    pure (msg, sig)

/-- **One-Sided Third-Party Non-Transplantability**: against a guarded third-party signing oracle,
    transplanting or forging an `ExternalSignature` reduces directly to EUF-CMA under `external_pk`
    using `externalPayloadV1_injective_one_sided`, with no delimiter-freeness requirement on the
    adversary's forged block bytes. -/
theorem third_party_non_transplantable_one_sided
    (S : DeterministicSuite unifSpec) (extAlg : Algorithm)
    (allow3P : ByteArray × Signature → Bool) (adv : ThirdPartyAdversary) :
    guardedThirdPartyTransplantAdvantage S extAlg allow3P adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (guardedThirdPartyReduction S extAlg allow3P adv) := by
  let joint : ProbComp (ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec) := do
    let (extPk, extSk) ← (S.algOf extAlg).keygen
    let ((rootPk, tok, blkIdx), log) ←
      OracleComp.runWithLoggedOracle (guardedThirdPartyIssuerImpl S extAlg extPk extSk allow3P)
        (adv.main extPk)
    pure (extPk, rootPk, tok, blkIdx, log)
  let f : ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec → Bool :=
    fun t => thirdPartyTransplantOneSidedWin S extAlg t.1 allow3P t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  let g : ByteArray × PublicKey × RawToken × Nat × QueryLog ThirdPartyOracleSpec → Bool := fun t =>
    let tok := t.2.2.1
    let blkIdx := t.2.2.2.1
    let blk := blockAt tok blkIdx
    let msg := match prevSigAt tok blkIdx with
      | some ps => Payload.externalPayloadV1 blk.block ps
      | none    => ByteArray.empty
    let sig := match blk.externalSignature with
      | some ext => ext.signature
      | none     => ByteArray.empty
    let mappedLog : QueryLog (ByteArray →ₒ ByteArray) :=
      (t.2.2.2.2.filter fun e => allow3P e.1).map
        fun e => ⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩
    !QueryLog.wasQueried mappedLog msg && S.verifyFn extAlg t.1 msg sig
  refine probComp_evalDist_le_of_joint _ _ joint f g
    (by congr 1; simp [guardedThirdPartyTransplantExperiment, joint, f])
    (by
      congr 1
      unfold SignatureAlg.unforgeableExperiment guardedThirdPartyReduction
      simp only [runWithSigningOracle_bind, runWithSigningOracle_translateGuardedThirdParty,
        runWithSigningOracle_pure, S.verify_eq, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, List.append_nil, joint, g]
      convert rfl) ?_
  rintro ⟨extPk, rootPk, tok, blkIdx, log⟩ _ hf
  have hwin : verifyChain S.toSignatureSuite rootPk tok true = .ok () ∧
      1 ≤ blkIdx ∧ blkIdx ≤ tok.blocks.size ∧
      (∃ ext, (blockAt tok blkIdx).externalSignature = some ext ∧ ext.publicKey = ⟨extAlg, extPk⟩) ∧
      (∀ e ∈ log, allow3P e.1 = true →
        NoSublist (tagPrefixList "PREVSIG") e.1.1.data.toList ∧
        ∀ rest, (blockAt tok blkIdx).block.data.toList ≠ e.1.1.data.toList ++ 0 :: rest) ∧
      (∀ ps, prevSigAt tok blkIdx = some ps →
        ∀ e ∈ log, allow3P e.1 = true → e.1 ≠ ((blockAt tok blkIdx).block, ps)) := by
    simpa [f, thirdPartyTransplantOneSidedWin] using hf
  obtain ⟨hver, hge1, hle, ⟨ext, hext, hextPk⟩, hlogProp, hfresh⟩ := hwin
  have hvalid := (verifyChain_ok_iff S rootPk tok true).mp hver
  obtain ⟨ps, hps, hev⟩ := hvalid.2.2.1 blkIdx hge1 hle ext hext
  rw [hextPk] at hev
  have hnotQ : QueryLog.wasQueried
      ((log.filter fun e => allow3P e.1).map (fun e => (⟨Payload.externalPayloadV1 e.1.1 e.1.2, e.2⟩ :
        (t : (ByteArray →ₒ ByteArray).Domain) × (ByteArray →ₒ ByteArray).Range t)))
      (Payload.externalPayloadV1 (blockAt tok blkIdx).block ps) = false := by
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
    intro hmem
    simp only [List.mem_map, List.mem_filter] at hmem
    obtain ⟨_, ⟨e, ⟨he_log, he_allow⟩, rfl⟩, heq_msg⟩ := hmem
    obtain ⟨hns, hnoZ⟩ := hlogProp e he_log he_allow
    obtain ⟨hd, hp⟩ := externalPayloadV1_injective_one_sided hns hnoZ heq_msg.symm
    exact hfresh ps hps e he_log he_allow (by cases e with | mk q σ => cases q; simp at hd hp; subst hd; subst hp; rfl)
  simp [g, hps, hext, hnotQ, hev]

/-! ## 3. Attenuation Non-Stripping (`attenuation_non_stripping`) -/

/-- Replace `prefixTok.lastBlock.nextKey` with `⟨alg, pk⟩` and append block `i = prefixTok.blocks.size + 1`. -/
def makeAttenuatedTok (alg : Algorithm) (prefixTok : RawToken) (pk : ByteArray)
    (attData : ByteArray) (attNextKp : KeyPair) (attExtSig? : Option ExternalSignature)
    (attSig : Signature) : RawToken :=
  let pref := setLastNextKey alg prefixTok pk
  { pref with
    blocks := pref.blocks.push {
      block := attData, nextKey := attNextKp.publicKey, signature := attSig,
      externalSignature := attExtSig?, version := 1
    }
    proof := .nextSecret attNextKp.secretKey.bytes }

/-- Adversary attempting to strip attenuation block `i = prefixTok.blocks.size + 1 ≥ 1`
    (by truncating+sealing, truncating+unsealed, or replacing/splicing block `i`). -/
structure AttenuationStripAdversary where
  main (honestTok : RawToken) : ProbComp RawToken

/-- Winning condition for stripping attenuation block `i = prefixTok.blocks.size + 1 ≥ 1`. -/
noncomputable def attenuationStripWin (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (pk : ByteArray) (honestMsg : ByteArray)
    (tok' : RawToken) : Bool :=
  let i := prefixTok.blocks.size + 1
  decide (verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
    blockKey rootPk tok' i = ⟨alg, pk⟩ ∧
    ((tok'.blocks.size = prefixTok.blocks.size ∧
      match tok'.proof with
      | .finalSignature _ => tok'.lastBlock.block.size = 0 ∨ tok'.lastBlock.block.get! 0 ≠ 0
      | .nextSecret _     => True) ∨
     (i ≤ tok'.blocks.size ∧ blockPayloadAt tok' i ≠ .ok honestMsg)))

/-- Attenuation non-stripping experiment. -/
noncomputable def attenuationStripExperiment (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (adv : AttenuationStripAdversary) : ProbComp Bool := do
  let (pk, sk) ← (S.algOf alg).keygen
  let (nextPk, nextSk) ← (S.algOf nextAlg).keygen
  let nextKp : KeyPair := { publicKey := ⟨nextAlg, nextPk⟩, secretKey := ⟨nextAlg, nextSk⟩ }
  let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
    (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
  let attSig ← (S.algOf alg).sign pk sk honestMsg
  let tok' ← adv.main (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig)
  pure (attenuationStripWin S alg rootPk prefixTok pk honestMsg tok')

/-- Attenuation non-stripping advantage. -/
noncomputable def attenuationStripAdvantage (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (rootPk : PublicKey) (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (adv : AttenuationStripAdversary) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist
    (attenuationStripExperiment S alg rootPk prefixTok attData nextAlg attExtSig? adv) {true}

/-- Explicit black-box EUF-CMA reduction for attenuation non-stripping under block `i`'s signing key. -/
def attenuationStripReduction (S : DeterministicSuite unifSpec) (alg : Algorithm)
    (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature) (adv : AttenuationStripAdversary) :
    SignatureAlg.UnforgeableAdversary (S.algOf alg) where
  main pk := do
    let (nextPk, nextSk) ← liftProb (S.algOf nextAlg).keygen
    let nextKp : KeyPair := { publicKey := ⟨nextAlg, nextPk⟩, secretKey := ⟨nextAlg, nextSk⟩ }
    let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
      (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
    let attSig ← signQuery honestMsg
    let tok' ← liftProb (adv.main (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig))
    let i := prefixTok.blocks.size + 1
    if tok'.blocks.size = prefixTok.blocks.size then
      match tok'.proof with
      | .finalSignature finalSig =>
          pure (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature, finalSig)
      | .nextSecret sk' =>
          let freshMsg := Payload.sealPayload ByteArray.empty ⟨alg, pk⟩ ByteArray.empty
          let σ ← liftProb ((S.algOf alg).sign pk sk' freshMsg)
          pure (freshMsg, σ)
    else
      let msg := match blockPayloadAt tok' i with | .ok m => m | .error _ => ByteArray.empty
      pure (msg, (blockAt tok' i).signature)

/-- **Attenuation Non-Stripping**: dropping or replacing block `i ≥ 1` without its signing secret key
    reduces directly to EUF-CMA under block `i`'s signing key `pk_{i-1}` (`blockKey rootPk tok i`). -/
theorem attenuation_non_stripping
    (S : DeterministicSuite unifSpec) (alg : Algorithm) (rootPk : PublicKey)
    (prefixTok : RawToken) (attData : ByteArray) (nextAlg : Algorithm)
    (attExtSig? : Option ExternalSignature)
    (hSignFromSk : ∀ pk sk, S.publicOfSk alg sk = some pk →
      ∀ msg σ, σ ∈ support ((S.algOf alg).sign pk sk msg) → S.verifyFn alg pk msg σ = true)
    (adv : AttenuationStripAdversary) :
    attenuationStripAdvantage S alg rootPk prefixTok attData nextAlg attExtSig? adv ≤
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (attenuationStripReduction S alg prefixTok attData nextAlg attExtSig? adv) := by
  let extract : ByteArray → RawToken → ProbComp (ByteArray × ByteArray) := fun pk tok' =>
    if tok'.blocks.size = prefixTok.blocks.size then
      match tok'.proof with
      | .finalSignature finalSig =>
          pure (Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature, finalSig)
      | .nextSecret sk' => do
          let freshMsg := Payload.sealPayload ByteArray.empty ⟨alg, pk⟩ ByteArray.empty
          let σ ← (S.algOf alg).sign pk sk' freshMsg
          pure (freshMsg, σ)
    else
      let i := prefixTok.blocks.size + 1
      let msg := match blockPayloadAt tok' i with | .ok m => m | .error _ => ByteArray.empty
      pure (msg, (blockAt tok' i).signature)
  let joint : ProbComp (ByteArray × PublicKey × ByteArray × Signature × RawToken × (ByteArray × ByteArray)) := do
    let (pk, sk) ← (S.algOf alg).keygen
    let (nextPk, nextSk) ← (S.algOf nextAlg).keygen
    let nextKp : KeyPair := { publicKey := ⟨nextAlg, nextPk⟩, secretKey := ⟨nextAlg, nextSk⟩ }
    let honestMsg := Payload.blockPayloadV1 attData nextKp.publicKey
      (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature))
    let attSig ← (S.algOf alg).sign pk sk honestMsg
    let tok' ← adv.main (makeAttenuatedTok alg prefixTok pk attData nextKp attExtSig? attSig)
    let forge ← extract pk tok'
    pure (pk, nextKp.publicKey, honestMsg, attSig, tok', forge)
  let f : ByteArray × PublicKey × ByteArray × Signature × RawToken × (ByteArray × ByteArray) → Bool :=
    fun t => attenuationStripWin S alg rootPk prefixTok t.1 t.2.2.1 t.2.2.2.2.1
  let g : ByteArray × PublicKey × ByteArray × Signature × RawToken × (ByteArray × ByteArray) → Bool :=
    fun t =>
      !QueryLog.wasQueried ([⟨t.2.2.1, t.2.2.2.1⟩] : QueryLog (ByteArray →ₒ ByteArray)) t.2.2.2.2.2.1 &&
        S.verifyFn alg t.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2
  refine probComp_evalDist_le_of_joint _ _ joint f g
    (by
      refine congrArg (fun (μ : Measure Bool) => μ {true}) ?_
      unfold attenuationStripExperiment joint
      simp only [f, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨nextPk, nextSk⟩ _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun attSig _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun tok' _ => ?_
      exact (evalDist_bind_const (extract pk tok') _).symm)
    (by
      refine congrArg (fun c => 𝒟[c] {true}) ?_
      unfold SignatureAlg.unforgeableExperiment attenuationStripReduction
      simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
        runWithSigningOracle_signQuery, S.verify_eq, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind, List.nil_append, joint, g]
      congr 1; funext ⟨pk, sk⟩
      congr 1; funext ⟨nextPk, nextSk⟩
      congr 1; funext attSig
      congr 1; funext tok'
      by_cases hsz : tok'.blocks.size = prefixTok.blocks.size
      · simp only [extract, hsz, ↓reduceIte]
        cases tok'.proof with
        | finalSignature finalSig =>
            simp only [runWithSigningOracle_pure, pure_bind, List.append_nil]; convert rfl
        | nextSecret sk' =>
            simp only [runWithSigningOracle_bind, runWithSigningOracle_liftProb,
              runWithSigningOracle_pure, map_eq_bind_pure_comp, Function.comp_def,
              bind_assoc, pure_bind, List.append_nil]; convert rfl
      · simp only [extract, hsz, ↓reduceIte, runWithSigningOracle_pure, pure_bind, List.append_nil]
        convert rfl) ?_
  rintro ⟨pk, nextPk, honestMsg, attSig, tok', ⟨fMsg, fSig⟩⟩ hsupp hf
  have hinfo : honestMsg = Payload.blockPayloadV1 attData nextPk
        (some prefixTok.lastBlock.signature) (attExtSig?.map (·.signature)) ∧
      (fMsg, fSig) ∈ support (extract pk tok') := by
    unfold joint at hsupp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsupp
    rcases hsupp with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, _, _, _, _, fg', hfg', heq⟩
    cases heq; exact ⟨rfl, hfg'⟩
  obtain ⟨hMsgDef, hForgeSupp⟩ := hinfo
  let i := prefixTok.blocks.size + 1
  have hwin : verifyChain S.toSignatureSuite rootPk tok' true = .ok () ∧
      blockKey rootPk tok' i = ⟨alg, pk⟩ ∧
      ((tok'.blocks.size = prefixTok.blocks.size ∧
        match tok'.proof with
        | .finalSignature _ => tok'.lastBlock.block.size = 0 ∨ tok'.lastBlock.block.get! 0 ≠ 0
        | .nextSecret _     => True) ∨
       (i ≤ tok'.blocks.size ∧ blockPayloadAt tok' i ≠ .ok honestMsg)) := by
    simpa [f, attenuationStripWin, i] using hf
  obtain ⟨hver, hkey, hcases⟩ := hwin
  have hvalid := (verifyChain_ok_iff S rootPk tok' true).mp hver
  cases hcases with
  | inl htrunc =>
      obtain ⟨hsz, hprCond⟩ := htrunc
      have hlastKey : tok'.lastBlock.nextKey = ⟨alg, pk⟩ := by
        rw [lastBlock_eq_blockAt, hsz, ← blockKey_succ rootPk tok']; exact hkey
      cases hpr : tok'.proof with
      | finalSignature finalSig =>
          rw [hpr] at hprCond
          have hsealVer := hvalid.2.2.2
          rw [hpr, hlastKey] at hsealVer
          simp only [extract, hsz, ↓reduceIte, hpr, support_pure, Set.mem_singleton_iff] at hForgeSupp
          cases hForgeSupp
          have hne : honestMsg ≠ Payload.sealPayload tok'.lastBlock.block tok'.lastBlock.nextKey tok'.lastBlock.signature := by
            rw [hMsgDef]; exact (sealPayload_ne_blockPayloadV1 _ _ _ _ _ _ _ hprCond).symm
          have hnotQ := wasQueried_singleton_eq_false (σ := attSig) hne
          rw [hlastKey] at hnotQ ⊢
          simp [g, hnotQ, hsealVer]
      | nextSecret sk' =>
          have hskMatch := hvalid.2.2.2
          rw [hpr, hlastKey] at hskMatch
          simp only [extract, hsz, ↓reduceIte, hpr, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hForgeSupp
          obtain ⟨σ, hσ, heq⟩ := hForgeSupp
          cases heq
          have hne : honestMsg ≠ Payload.sealPayload ByteArray.empty ⟨alg, pk⟩ ByteArray.empty := by
            rw [hMsgDef]; exact (sealPayload_ne_blockPayloadV1 _ _ _ _ _ _ _ (Or.inl rfl)).symm
          have hnotQ := wasQueried_singleton_eq_false (σ := attSig) hne
          have hv := hSignFromSk pk sk' hskMatch _ fSig hσ
          simp [g, hnotQ, hv]
  | inr hrepl =>
      obtain ⟨hge, hneOk⟩ := hrepl
      have hszNe : tok'.blocks.size ≠ prefixTok.blocks.size := by omega
      simp only [extract, hszNe, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hForgeSupp
      cases hForgeSupp
      obtain ⟨msg, hmsg, hv⟩ := hvalid.2.1 i hge
      have hne : honestMsg ≠ msg := fun h => hneOk (by rw [hmsg, h])
      have hnotQ := wasQueried_singleton_eq_false (σ := attSig) hne
      rw [hkey] at hv
      dsimp only [i] at hmsg hv
      simp [g, hmsg, hnotQ, hv]

end BiscuitProofs.Crypto
