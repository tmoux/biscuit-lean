import Lean.Data.Json
import Biscuit
import BiscuitExtern

/-! Official Eclipse Biscuit v3.x conformance test runner (`samples/current/samples.json`). -/

open Lean (Json)
open Biscuit
open Biscuit.Crypto
open Biscuit.Datalog
open Biscuit.Datalog.Expr
open Biscuit.Datalog.Parser
open Biscuit.Format

/-- Host FFI callbacks required by `test035_ffi.bc`. -/
private def conformanceFfi : FfiTable :=
  FfiTable.empty
    |>.registerUnary "test" (fun
      | .bool b => .ok (.bool b)
      | _       => .error "test unary expects bool")
    |>.registerBinary "test" (fun
      | .string a, .string b =>
          .ok (.string (if a == b then "equal strings" else "different strings"))
      | _, _ => .error "test binary expects two strings")

private def getField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

private def getStr (j : Json) (k : String) : Except String String := do
  (← getField j k).getStr?

private def getNat (j : Json) (k : String) : Except String Nat := do
  (← getField j k).getNat?

private def getArr (j : Json) (k : String) : Except String (Array Json) := do
  (← getField j k).getArr?

private def parseOriginOpt (j : Json) : Except String Origin :=
  match j with
  | .null => .ok .authorizer
  | _ => do
      let n ← j.getNat?
      if n == 18446744073709551615 then .ok .authorizer
      else .ok (.block n)

private def sortStrings (xs : Array String) : Array String :=
  xs.qsort (· < ·)

private def normalizeOriginGroup (origins : Array Origin) (items : Array String) :
    Array Origin × Array String :=
  (canonicalizeOrigins origins, sortStrings items)

private def compareOriginArray (a b : Array Origin) : Ordering :=
  go 0
where
  go (i : Nat) : Ordering :=
    if h : i < a.size ∧ i < b.size then
      match compareOrigin a[i] b[i] with
      | .eq => go (i + 1)
      | ord => ord
    else
      compare a.size b.size
  termination_by a.size - i

private def sortFactGroups (gs : Array (Array Origin × Array String)) :
    Array (Array Origin × Array String) :=
  gs.qsort fun a b => compareOriginArray a.1 b.1 == .lt

/-- Collect actual world facts grouped by canonical origin set and sorted pretty-printed strings. -/
private def actualWorldFactGroups (auth : Authorizer) : Array (Array Origin × Array String) := Id.run do
  let mut groups : Array (Array Origin × Array String) := #[]
  for tf in auth.world.facts do
    let origs := canonicalizeOrigins tf.origins
    let s := printFact auth.symbols tf.fact
    match groups.findIdx? (fun g => g.1 == origs) with
    | some idx =>
        if h : idx < groups.size then
          let g := groups[idx]
          if !g.2.contains s then
            groups := groups.set idx (g.1, g.2.push s)
    | none =>
        groups := groups.push (origs, #[s])
  return sortFactGroups (groups.map fun (o, fs) => normalizeOriginGroup o fs)

private def parseExpectedFactGroups (worldJson : Json) :
    Except String (Array (Array Origin × Array String)) := do
  let arr ← getArr worldJson "facts"
  let mut groups : Array (Array Origin × Array String) := #[]
  for entry in arr do
    let origArr ← getArr entry "origin"
    let origs ← origArr.mapM parseOriginOpt
    let factArr ← getArr entry "facts"
    let facts ← factArr.mapM (·.getStr?)
    groups := groups.push (normalizeOriginGroup origs facts)
  return sortFactGroups groups

private def parseExpectedOriginListGroups (worldJson : Json) (field : String) :
    Except String (Array (Origin × Array String)) := do
  let arr ← getArr worldJson field
  let mut groups : Array (Origin × Array String) := #[]
  for entry in arr do
    let orig ← parseOriginOpt (← getField entry "origin")
    let itemArr ← getArr entry field
    let items ← itemArr.mapM (·.getStr?)
    groups := groups.push (orig, sortStrings items)
  return groups.qsort fun a b => compareOrigin a.1 b.1 == .lt

private def actualWorldRuleGroups (auth : Authorizer) : Array (Origin × Array String) := Id.run do
  let mut groups : Array (Origin × Array String) := #[]
  if !auth.rules.isEmpty then
    groups := groups.push (.authorizer, sortStrings (auth.rules.map (printRule auth.symbols)))
  for h : i in [0 : auth.tokenBlocks.size] do
    let blk := auth.tokenBlocks[i]
    if !blk.rules.isEmpty then
      groups := groups.push (.block i, sortStrings (blk.rules.map (printRule auth.symbols)))
  return groups.qsort fun a b => compareOrigin a.1 b.1 == .lt

private def actualWorldCheckGroups (auth : Authorizer) : Array (Origin × Array String) := Id.run do
  let mut groups : Array (Origin × Array String) := #[]
  if !auth.checks.isEmpty then
    groups := groups.push (.authorizer, sortStrings (auth.checks.map (printCheck auth.symbols)))
  for h : i in [0 : auth.tokenBlocks.size] do
    let blk := auth.tokenBlocks[i]
    if !blk.checks.isEmpty then
      groups := groups.push (.block i, sortStrings (blk.checks.map (printCheck auth.symbols)))
  return groups.qsort fun a b => compareOrigin a.1 b.1 == .lt

private def checkWorldMatches (auth : Authorizer) (worldJson : Json) : Except String Unit := do
  let expectedFacts ← parseExpectedFactGroups worldJson
  let actualFacts := actualWorldFactGroups auth
  if actualFacts != expectedFacts then
    throw s!"world facts mismatch:\n  expected: {repr expectedFacts}\n  actual:   {repr actualFacts}"
  let expectedRules ← parseExpectedOriginListGroups worldJson "rules"
  let actualRules := actualWorldRuleGroups auth
  if actualRules != expectedRules then
    throw s!"world rules mismatch:\n  expected: {repr expectedRules}\n  actual:   {repr actualRules}"
  let expectedChecks ← parseExpectedOriginListGroups worldJson "checks"
  let actualChecks := actualWorldCheckGroups auth
  if actualChecks != expectedChecks then
    throw s!"world checks mismatch:\n  expected: {repr expectedChecks}\n  actual:   {repr actualChecks}"
  let expectedPols ← (← getArr worldJson "policies").mapM (·.getStr?)
  let actualPols := auth.policies.map (printPolicy auth.symbols)
  if actualPols != expectedPols then
    throw s!"world policies mismatch:\n  expected: {repr expectedPols}\n  actual:   {repr actualPols}"

private def formatAuthErrorBrief (st : SymbolTable) : AuthError → String
  | .crypto e => s!"crypto({repr e})"
  | .decode e => s!"decode({repr e})"
  | .symbol e => s!"symbol({repr e})"
  | .parse e  => s!"parse({repr e})"
  | .unsupportedBlockVersion i v => s!"unsupportedBlockVersion({i}, {v})"
  | .invalidBlockFact i j e => s!"invalidBlockFact({i}, {j}, {repr e})"
  | .invalidBlockRule i j r e => s!"invalidBlockRule({i}, {j}, {printRule st r}, {repr e})"
  | .invalidBlockCheck i j e => s!"invalidBlockCheck({i}, {j}, {repr e})"
  | .invalidPolicy j e => s!"invalidPolicy({j}, {repr e})"
  | .invalidAuthorizerScope => "invalidAuthorizerScope"
  | .datalog e => s!"datalog({repr e})"
  | .unauthorized pol cs =>
      let cStrs := cs.toList.map fun c => s!"({repr c.origin}, {c.checkIndex}, {printCheck st c.check})"
      s!"unauthorized({repr pol}, {cStrs})"
  | .noMatchingPolicy cs =>
      let cStrs := cs.toList.map fun c => s!"({repr c.origin}, {c.checkIndex})"
      s!"noMatchingPolicy({cStrs})"

private def verifyExpectedCheck (st : SymbolTable) (expected : Json) (actual : FailedCheck) :
    Except String Unit := do
  let ty ← getStr expected "type"
  let val ← getField expected "value"
  let expectedId ← getNat val "check_id"
  let expectedRule ← getStr val "rule"
  match ty, actual.origin with
  | "authorizer", .authorizer =>
      if actual.checkIndex != expectedId then
        throw s!"authorizer check_id mismatch: expected {expectedId}, got {actual.checkIndex}"
  | "block", .block blkId =>
      let expectedBlk ← getNat val "block_id"
      if blkId != expectedBlk || actual.checkIndex != expectedId then
        throw s!"block check mismatch: expected ({expectedBlk}, {expectedId}), got ({blkId}, {actual.checkIndex})"
  | _, _ =>
      throw s!"check origin mismatch: expected {ty}, got {repr actual.origin}"
  let actualRule := printCheck st actual.check
  if actualRule != expectedRule then
    throw s!"failed check text mismatch:\n  expected: {expectedRule}\n  actual:   {actualRule}"

private def verifyExpectedResult (st : SymbolTable) (expected : Json) (decision : AuthDecision) :
    Except String Unit := do
  let resType ← getStr expected "type"
  match resType with
  | "ok" =>
      let expectedPolicy ← getNat expected "value"
      match decision with
      | .allow idx =>
          if idx != expectedPolicy then
            throw s!"expected allow({expectedPolicy}), got allow({idx})"
      | .deny err =>
          throw s!"expected allow({expectedPolicy}), got deny({formatAuthErrorBrief st err})"
  | "err" =>
      let errObj ← getField expected "value"
      let errType ← getStr errObj "type"
      let errVal ← getField errObj "value"
      match decision with
      | .allow idx =>
          throw s!"expected err({errType}), got allow({idx})"
      | .deny actualErr =>
          match errType with
          | "format" =>
              let fmtType ← getStr errVal "type"
              match fmtType, actualErr with
              | "signature", .crypto (.invalidSignature _)
              | "signature", .crypto (.invalidExternalSignature _)
              | "signature", .crypto .invalidFinalSignature
              | "signature", .crypto .keyPairMismatch => pure ()
              | "block_signature_deserialization_error", .crypto (.invalidSignatureFormat _ _) => pure ()
              | "unknown_symbol", .symbol (.unknownSymbol actualSym) =>
                  let expectedSym ← getNat errVal "value"
                  if actualSym.toNat != expectedSym then
                    throw s!"unknown_symbol mismatch: expected {expectedSym}, got {actualSym}"
              | _, _ =>
                  throw s!"format error mismatch: expected format.{fmtType}, got {formatAuthErrorBrief st actualErr}"
          | "failed_logic" =>
              let logicType ← getStr errVal "type"
              let logicVal ← getField errVal "value"
              match logicType, actualErr with
              | "invalid_block_rule", .invalidBlockRule _ ruleIdx r _ =>
                  let pair ← logicVal.getArr?
                  if let some expIdxJson := pair[0]? then
                    let expIdx ← expIdxJson.getNat?
                    if ruleIdx != expIdx then
                      throw s!"invalid_block_rule index mismatch: expected {expIdx}, got {ruleIdx}"
                  if let some expStrJson := pair[1]? then
                    let expRuleStr ← expStrJson.getStr?
                    let actRuleStr := printRule st r
                    if actRuleStr != expRuleStr then
                      throw s!"invalid_block_rule text mismatch:\n  expected: {expRuleStr}\n  actual:   {actRuleStr}"
              | "unauthorized", .unauthorized actualPol actualChecks =>
                  let polObj ← getField logicVal "policy"
                  let polType ← getStr polObj "type"
                  let polIdx ← getNat polObj "value"
                  match polType, actualPol with
                  | "allow", .allow i =>
                      if i != polIdx then throw s!"policy index mismatch: expected allow({polIdx}), got allow({i})"
                  | "deny", .deny i =>
                      if i != polIdx then throw s!"policy index mismatch: expected deny({polIdx}), got deny({i})"
                  | _, _ =>
                      throw s!"policy kind mismatch: expected {polType}({polIdx}), got {repr actualPol}"
                  let expChecks ← getArr logicVal "checks"
                  if actualChecks.size != expChecks.size then
                    throw s!"failed check count mismatch: expected {expChecks.size}, got {actualChecks.size} ({formatAuthErrorBrief st actualErr})"
                  for (exp, act) in expChecks.toList.zip actualChecks.toList do
                    verifyExpectedCheck st exp act
              | _, _ =>
                  throw s!"failed_logic mismatch: expected {logicType}, got {formatAuthErrorBrief st actualErr}"
          | "execution" =>
              let execType ← getStr errVal "type"
              match execType, actualErr with
              | "overflow", .datalog (.exprError .integerOverflow) => pure ()
              | "shadowed_variable", .datalog (.exprError (.shadowedVariable _)) => pure ()
              | "invalid_type", .datalog (.exprError (.typeMismatch _)) => pure ()
              | "division_by_zero", .datalog (.exprError .divisionByZero) => pure ()
              | "too_many_steps", .datalog .tooManySteps => pure ()
              | "too_many_facts", .datalog .tooManyFacts => pure ()
              | "too_many_iterations", .datalog .tooManyIterations => pure ()
              | "timeout", .datalog .timeout => pure ()
              | _, _ =>
                  throw s!"execution error mismatch: expected execution.{execType}, got {formatAuthErrorBrief st actualErr}"
          | other =>
              throw s!"unexpected expected-error type in samples.json: {other}"
  | other =>
      throw s!"unexpected result.type in samples.json: {other}"

private def runValidation (rootPk : PublicKey) (tokenBytes : ByteArray)
    (valName : String) (valJson : Json) : Except String Unit := do
  let authCode ← getStr valJson "authorizer_code"
  let expectedResult ← getField valJson "result"
  let expectedRevIds ← (← getArr valJson "revocation_ids").mapM (·.getStr?)
  let expectedWorld ← getField valJson "world"
  match parseToken BiscuitExtern.suite rootPk tokenBytes with
  | .error err =>
      if !expectedRevIds.isEmpty then
        throw s!"[{valName}] parseToken failed ({formatAuthErrorBrief {} err}), but expected {expectedRevIds.size} revocation_ids"
      if !expectedWorld.isNull then
        throw s!"[{valName}] parseToken failed ({formatAuthErrorBrief {} err}), but expected non-null world"
      verifyExpectedResult SymbolTable.empty expectedResult (.deny err)
  | .ok tok =>
      let actualRevIds := tok.revocationIds.map encodeHex
      if actualRevIds != expectedRevIds then
        throw s!"[{valName}] revocation_ids mismatch:\n  expected: {repr expectedRevIds}\n  actual:   {repr actualRevIds}"
      let auth0 := (Authorizer.empty.withLimits RunLimits.specDefault).withFfi conformanceFfi
      match auth0.addToken tok with
      | .error err =>
          verifyExpectedResult tok.symbols expectedResult (.deny err)
      | .ok auth1 =>
          let auth2 ← match auth1.addCode authCode with
            | .ok a    => .ok a
            | .error e => .error s!"[{valName}] addCode failed: {formatAuthErrorBrief auth1.symbols e}"
          let (finalAuth, decision) := auth2.evaluate
          verifyExpectedResult finalAuth.symbols expectedResult decision
          if !expectedWorld.isNull then
            checkWorldMatches finalAuth expectedWorld
          -- Verify AuthorizerSnapshot Protobuf round-trip preserves exact state
          let snapBytes := finalAuth.toSnapshotBytes
          match Authorizer.fromSnapshotBytes snapBytes with
          | .error e =>
              throw s!"[{valName}] snapshot round-trip decode failed: {formatAuthErrorBrief finalAuth.symbols e}"
          | .ok restored =>
              if restored.world != finalAuth.world || restored.symbols != finalAuth.symbols then
                throw s!"[{valName}] snapshot round-trip state mismatch"

/-- End-to-end token lifecycle smoke test (Ed25519 + P-256 + P-384, attenuation, 3P, seal, query, policies). -/
private def runLifecycleSmokeTest : IO Unit := do
  let suite := BiscuitExtern.suite
  for alg in [Algorithm.ed25519, Algorithm.secp256r1, Algorithm.secp384r1] do
    let rootKp ← match ← suite.keygen alg with
      | .ok kp   => pure kp
      | .error e => throw (IO.userError s!"keygen {repr alg} failed: {repr e}")
    let extKp ← match ← suite.keygen alg with
      | .ok kp   => pure kp
      | .error e => throw (IO.userError s!"ext keygen {repr alg} failed: {repr e}")
    let pkStr := printScope { publicKeys := #[extKp.publicKey] } (.publicKey 0)
    let authCode := s!"right(\"file1\", \"read\"); check if ext_ok(true) trusting {pkStr};"
    let tok0 ← match ← createToken suite rootKp.secretKey authCode with
      | .ok t    => pure t
      | .error e => throw (IO.userError s!"createToken {repr alg} failed: {formatAuthErrorBrief {} e}")
    let tok1 ← match ← attenuateToken suite tok0 "check if operation(\"read\");" with
      | .ok t    => pure t
      | .error e => throw (IO.userError s!"attenuateToken {repr alg} failed: {formatAuthErrorBrief {} e}")
    let req ← match createThirdPartyRequest tok1 with
      | .ok r    => pure r
      | .error e => throw (IO.userError s!"createThirdPartyRequest failed: {formatAuthErrorBrief {} e}")
    let contents ← match ← createThirdPartyBlock suite req extKp.secretKey "ext_ok(true);" with
      | .ok c    => pure c
      | .error e => throw (IO.userError s!"createThirdPartyBlock failed: {formatAuthErrorBrief {} e}")
    let tok2 ← match ← appendThirdPartyBlock suite tok1 contents (some extKp.publicKey) with
      | .ok t    => pure t
      | .error e => throw (IO.userError s!"appendThirdPartyBlock failed: {formatAuthErrorBrief {} e}")
    let tokSealed ← match ← sealToken suite tok2 with
      | .ok t    => pure t
      | .error e => throw (IO.userError s!"sealToken failed: {formatAuthErrorBrief {} e}")
    -- Sealed token must reject further attenuation and parseToken(allowSealed := false)
    match ← attenuateToken suite tokSealed "check if true;" with
    | .error (.crypto _) => pure ()
    | _ => throw (IO.userError s!"sealed token allowed attenuation for {repr alg}")
    let wire := tokSealed.toBytes
    match parseToken suite rootKp.publicKey wire (allowSealed := false) with
    | .error (.crypto _) => pure ()
    | _ => throw (IO.userError s!"allowSealed=false accepted sealed token for {repr alg}")
    -- Authorize sealed token and test query + AuthorizerPolicies + deny/noMatch policies
    let parsed ← match parseToken suite rootKp.publicKey wire with
      | .ok t    => pure t
      | .error e => throw (IO.userError s!"parseToken round-trip failed: {formatAuthErrorBrief {} e}")
    let polAuth ← match Authorizer.empty.addCode "operation(\"read\"); allow if right($f, \"read\");" with
      | .ok a    => pure a
      | .error e => throw (IO.userError s!"addCode failed: {formatAuthErrorBrief {} e}")
    let polBytes := polAuth.toPoliciesBytes
    let auth ← match Authorizer.empty.addToken parsed >>= (·.addPoliciesBytes polBytes) with
      | .ok a    => pure a
      | .error e => throw (IO.userError s!"addPoliciesBytes failed: {formatAuthErrorBrief {} e}")
    let (finalAuth, dec) := auth.evaluate
    match dec with
    | .allow 0 => pure ()
    | other =>
        let msg := match other with
          | .allow i => s!"allow({i})"
          | .deny e  => formatAuthErrorBrief finalAuth.symbols e
        throw (IO.userError s!"lifecycle authorize {repr alg} expected allow(0), got {msg}")
    match finalAuth.queryCode "res($f) <- right($f, \"read\")" with
    | .ok fs =>
        if fs.size != 1 then
          throw (IO.userError s!"lifecycle query expected 1 fact, got {fs.size}")
    | .error e =>
        throw (IO.userError s!"lifecycle query failed: {formatAuthErrorBrief finalAuth.symbols e}")
    -- Verify default-deny (no matching policy) and explicit deny policy
    match authorize suite rootKp.publicKey wire "operation(\"read\");" with
    | .deny (.noMatchingPolicy _) => pure ()
    | _ => throw (IO.userError s!"expected noMatchingPolicy for {repr alg}")
    match authorize suite rootKp.publicKey wire "operation(\"read\"); deny if true; allow if true;" with
    | .deny (.unauthorized (.deny 0) _) => pure ()
    | _ => throw (IO.userError s!"expected deny(0) for {repr alg}")
  -- Verify fromSnapshot defaults missing maxSteps to specDefault (1000)
  let snapNoMaxSteps : Protobuf.AuthorizerSnapshot := {
    Authorizer.empty.toSnapshot with
    limits := { maxFacts := 1000, maxIterations := 100, maxTimeMs := 1000, maxSteps := none }
  }
  match Authorizer.fromSnapshotBytes (Protobuf.encodeAuthorizerSnapshot snapNoMaxSteps) with
  | .ok restored =>
      if restored.limits.maxSteps != some RunLimits.defaultMaxSteps then
        throw (IO.userError s!"fromSnapshot expected default maxSteps={RunLimits.defaultMaxSteps}, got {repr restored.limits.maxSteps}")
  | .error e =>
      throw (IO.userError s!"fromSnapshot(maxSteps=none) failed: {formatAuthErrorBrief {} e}")
  -- Verify fromSnapshot rejects GeneratedFacts with empty origins (no universal authority escalation)
  let dummyFact : Fact := { predicate := { name := 0, terms := #[.integer 1] } }
  let baseSnap := Authorizer.empty.toSnapshot
  let snapEmptyOrigins : Protobuf.AuthorizerSnapshot := {
    baseSnap with
    world := { baseSnap.world with generatedFacts := #[{ origins := #[], facts := #[dummyFact] }] }
  }
  match Authorizer.fromSnapshot snapEmptyOrigins with
  | .error (.decode (.invalidOrigin _)) => pure ()
  | .error e =>
      throw (IO.userError s!"fromSnapshot(empty origins) expected invalidOrigin, got {formatAuthErrorBrief {} e}")
  | .ok _ =>
      throw (IO.userError "fromSnapshot(empty origins) unexpectedly succeeded")
  -- Verify fromSnapshot rejects GeneratedFacts with out-of-bounds block origin
  let snapOobOrigin : Protobuf.AuthorizerSnapshot := {
    baseSnap with
    world := { baseSnap.world with generatedFacts := #[{ origins := #[.block 5], facts := #[dummyFact] }] }
  }
  match Authorizer.fromSnapshot snapOobOrigin with
  | .error (.decode (.invalidOrigin _)) => pure ()
  | .error e =>
      throw (IO.userError s!"fromSnapshot(oob origin) expected invalidOrigin, got {formatAuthErrorBrief {} e}")
  | .ok _ =>
      throw (IO.userError "fromSnapshot(oob origin) unexpectedly succeeded")
  -- Verify Origin encoding/decoding rejects UInt32 overflow instead of truncating to block 0
  match Protobuf.encodeOriginChecked (.block UInt32.size) with
  | .error (.invalidOrigin _) => pure ()
  | .error e =>
      throw (IO.userError s!"encodeOriginChecked(UInt32.size) expected invalidOrigin, got {repr e}")
  | .ok bs =>
      throw (IO.userError s!"encodeOriginChecked(UInt32.size) unexpectedly encoded {bs.size} bytes")
  match Protobuf.decodeOrigin (Protobuf.encodeOrigin (.block UInt32.size)) with
  | .error _ => pure ()
  | .ok o =>
      throw (IO.userError s!"decodeOrigin(encodeOrigin (.block UInt32.size)) truncated to {repr o}")
  -- Verify rule-free Authorizer snapshot round-trip preserves worldConverged and authorize at tight maxSteps
  let rfInit := Authorizer.empty.withLimits { RunLimits.specDefault with maxSteps := some 4 }
  let rfAuth ← match rfInit.addCode "a(1); check if a(1); allow if a(1);" with
    | .ok a    => pure a
    | .error e => throw (IO.userError s!"rule-free addCode failed: {formatAuthErrorBrief {} e}")
  let (rfFinal, rfDec) := rfAuth.evaluate
  match rfDec with
  | .allow 0 => pure ()
  | _ => throw (IO.userError s!"rule-free evaluate expected allow(0)")
  if rfFinal.world.iterations != 0 then
    throw (IO.userError s!"rule-free evaluate expected iterations=0, got {rfFinal.world.iterations}")
  if rfFinal.world.steps != 2 then
    throw (IO.userError s!"rule-free evaluate expected steps=2, got {rfFinal.world.steps}")
  match Authorizer.fromSnapshotBytes rfFinal.toSnapshotBytes with
  | .error e =>
      throw (IO.userError s!"rule-free fromSnapshotBytes failed: {formatAuthErrorBrief rfFinal.symbols e}")
  | .ok restored =>
      if !restored.worldConverged then
        throw (IO.userError "rule-free snapshot round-trip expected worldConverged=true")
      if restored.world.steps != 2 then
        throw (IO.userError s!"rule-free snapshot round-trip expected steps=2, got {restored.world.steps}")
      match restored.authorize with
      | .allow 0 => pure ()
      | _ => throw (IO.userError "rule-free snapshot restored.authorize expected allow(0)")
  -- Verify query runs 0-body authorizer rules even when facts and tokenBlocks are empty
  let ruleOnlyAuth ← match Authorizer.empty.addCode "derived(42) <- true;" with
    | .ok a    => pure a
    | .error e => throw (IO.userError s!"ruleOnlyAuth addCode failed: {formatAuthErrorBrief {} e}")
  match ruleOnlyAuth.queryCode "out($x) <- derived($x)" with
  | .ok fs =>
      if fs.size != 1 then
        throw (IO.userError s!"0-body rule query expected 1 fact, got {fs.size}")
  | .error e =>
      throw (IO.userError s!"0-body rule query failed: {formatAuthErrorBrief ruleOnlyAuth.symbols e}")

def main (args : List String) : IO UInt32 := do
  let samplesDir : System.FilePath :=
    match args with
    | dir :: _ => dir
    | []       => "samples/current"
  let jsonPath := samplesDir / "samples.json"
  let content ← IO.FS.readFile jsonPath
  let root ← match Json.parse content with
    | .ok j    => pure j
    | .error e =>
        IO.eprintln s!"Failed to parse {jsonPath}: {e}"
        return 1
  let rootPkHex ← match getStr root "root_public_key" with
    | .ok s    => pure s
    | .error e => IO.eprintln s!"Missing root_public_key: {e}"; return 1
  let rootPkBytes ← match decodeHex rootPkHex with
    | .ok bs   => pure bs
    | .error e => IO.eprintln s!"Invalid root_public_key hex: {e}"; return 1
  let rootPk : PublicKey := { algorithm := .ed25519, bytes := rootPkBytes }
  let testcases ← match getArr root "testcases" with
    | .ok arr  => pure arr
    | .error e => IO.eprintln s!"Missing testcases: {e}"; return 1

  let mut tcPassed := 0
  let mut tcFailed := 0
  let mut valPassed := 0
  let mut valFailed := 0

  for tc in testcases do
    let filename ← match getStr tc "filename" with
      | .ok s    => pure s
      | .error e => IO.eprintln s!"Malformed testcase filename: {e}"; return 1
    let title := (getStr tc "title").toOption.getD ""
    let tokenBytes ← IO.FS.readBinFile (samplesDir / filename)
    let valsObj ← match getField tc "validations" with
      | .ok (.obj m) => pure m
      | .ok _        => IO.eprintln s!"{filename}: validations is not an object"; return 1
      | .error e     => IO.eprintln s!"{filename}: missing validations: {e}"; return 1
    let mut tcOk := true
    for (valName, valJson) in valsObj.toList do
      match runValidation rootPk tokenBytes valName valJson with
      | .ok () =>
          valPassed := valPassed + 1
      | .error msg =>
          valFailed := valFailed + 1
          tcOk := false
          IO.eprintln s!"FAIL {filename} ({title}) [{valName}]: {msg}"
    if tcOk then
      tcPassed := tcPassed + 1
    else
      tcFailed := tcFailed + 1

  IO.println s!"Conformance: {tcPassed}/{testcases.size} testcases passed ({valPassed}/{valPassed + valFailed} validations)"
  if tcFailed > 0 then
    return 1

  runLifecycleSmokeTest
  IO.println "Lifecycle smoke test (Ed25519 + secp256r1 + secp384r1, 3P, seal, policies, query): PASSED"
  return 0
