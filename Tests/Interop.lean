import Lean.Data.Json
import Biscuit
import BiscuitExtern

/-! Bidirectional interoperability test suite between `biscuit-lean` and `biscuit-cli` (`biscuit-rust`),
    plus full downstream library E2E tests across Ed25519, secp256r1, and secp384r1. -/

open Lean (Json)
open Biscuit
open Biscuit.Crypto
open Biscuit.Datalog
open Biscuit.Datalog.Expr
open Biscuit.Datalog.Parser
open Biscuit.Format
open Biscuit.Format.Protobuf

private def algName : Algorithm → String
  | .ed25519   => "ed25519"
  | .secp256r1 => "secp256r1"
  | .secp384r1 => "secp384r1"

private def formatCliPublicKey (pk : PublicKey) : String :=
  s!"{algName pk.algorithm}/{encodeHex pk.bytes}"

private def formatCliPrivateKey (sk : SecretKey) : String :=
  s!"{algName sk.algorithm}-private/{encodeHex sk.bytes}"

private def runProc (cmd : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := cmd, args := args }

private def runCliOk (biscuitBin : String) (args : Array String) (label : String) : IO String := do
  let out ← runProc biscuitBin args
  if out.exitCode != 0 then
    throw (IO.userError s!"[{label}] biscuit {args.toList} failed (exit {out.exitCode}):\nstdout: {out.stdout}\nstderr: {out.stderr}")
  return out.stdout

private def runCliFail (biscuitBin : String) (args : Array String) (label : String) : IO Unit := do
  let out ← runProc biscuitBin args
  if out.exitCode == 0 then
    throw (IO.userError s!"[{label}] expected biscuit {args.toList} to fail, but succeeded:\n{out.stdout}")

private def runCliCaptureBytes (biscuitBin : String) (args : Array String)
    (outPath : System.FilePath) (label : String) : IO ByteArray := do
  let shArgs := #["-c", s!"\"$@\" > \"{outPath}\"", "--", biscuitBin] ++ args
  let out ← runProc "sh" shArgs
  if out.exitCode != 0 then
    throw (IO.userError s!"[{label}] biscuit {args.toList} failed (exit {out.exitCode}):\nstderr: {out.stderr}")
  IO.FS.readBinFile outPath

private def expectOk {α ε : Type} (label : String) (res : Except ε α) (fmt : ε → String) : IO α :=
  match res with
  | .ok a    => pure a
  | .error e => throw (IO.userError s!"[{label}] unexpected error: {fmt e}")

private def fmtAuthErr (st : SymbolTable) : AuthError → String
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
  | .unauthorized pol cs => s!"unauthorized({repr pol}, {cs.size} checks)"
  | .noMatchingPolicy cs => s!"noMatchingPolicy({cs.size} checks)"

private def assertTrue (label : String) (cond : Bool) : IO Unit :=
  if cond then pure () else throw (IO.userError s!"ASSERTION FAILED: {label}")

private def parseJson (label : String) (s : String) : IO Json :=
  expectOk label (Json.parse s) id

private def parseRustInspectRevIds (j : Json) : Except String (Bool × Bool × Array String) := do
  let sigOk ← (← j.getObjVal? "signatures_check").getBool?
  let tok ← j.getObjVal? "token"
  let sealed ← (← tok.getObjVal? "sealed").getBool?
  let blocks ← (← tok.getObjVal? "blocks").getArr?
  let revIds ← blocks.mapM fun b => do (← b.getObjVal? "revocation_id").getStr?
  return (sigOk, sealed, revIds)

private def parseKeypairOutput (alg : Algorithm) (stdout : String) : IO KeyPair := do
  let mut skHex : Option String := none
  let mut pkHex : Option String := none
  let skPrefix := s!"Private key: {algName alg}-private/"
  let pkPrefix := s!"Public key: {algName alg}/"
  for line in stdout.splitOn "\n" do
    let l := line.trimAscii.toString
    if l.startsWith skPrefix then
      skHex := some (l.drop skPrefix.length).toString
    else if l.startsWith pkPrefix then
      pkHex := some (l.drop pkPrefix.length).toString
  let some skS := skHex
    | throw (IO.userError s!"could not parse private key from biscuit keypair output:\n{stdout}")
  let some pkS := pkHex
    | throw (IO.userError s!"could not parse public key from biscuit keypair output:\n{stdout}")
  let skBytes ← expectOk "decode sk hex" (decodeHex skS) id
  let pkBytes ← expectOk "decode pk hex" (decodeHex pkS) id
  pure {
    secretKey := { algorithm := alg, bytes := skBytes }
    publicKey := { algorithm := alg, bytes := pkBytes }
  }

/-! ### Part 1: Lean → Rust (`biscuit-cli`) -/

private def testLeanToRust (biscuitBin : String) (tmpDir : System.FilePath) (alg : Algorithm) : IO Unit := do
  let suite := BiscuitExtern.suite
  let tag := s!"lean->rust/{algName alg}"
  let rootKp ← expectOk s!"{tag} root keygen" (← suite.keygen alg) (reprStr ·)
  let extKp  ← expectOk s!"{tag} ext keygen"  (← suite.keygen alg) (reprStr ·)
  let extPkStr := formatCliPublicKey extKp.publicKey
  let rootPkStr := formatCliPublicKey rootKp.publicKey

  let authBlockCode :=
    s!"right(\"file1\", \"read\");\n" ++
    s!"allowed_ops(\{\"read\", \"write\"});\n" ++
    s!"check if ext_role(\"admin\") trusting {extPkStr};\n" ++
    s!"check if [1, 2, 3].all($x -> $x > 0), \{\"k\": 7}.get(\"k\") == 7;\n" ++
    s!"check if (true === 1).try_or(true);\n"
  let tok0 ← expectOk s!"{tag} createToken"
    (← createToken suite rootKp.secretKey authBlockCode (context := some "lean-auth")) (fmtAuthErr {})

  let attBlockCode :=
    "check if resource($r), $r.matches(\"file[0-9]+\");\n" ++
    "check all operation($op), allowed_ops($s), $s.contains($op);\n" ++
    "reject if revoked(true);\n"
  let tok1 ← expectOk s!"{tag} attenuateToken"
    (← attenuateToken suite tok0 attBlockCode) (fmtAuthErr {})

  let req ← expectOk s!"{tag} create3pReq" (createThirdPartyRequest tok1) (fmtAuthErr {})
  let contents ← expectOk s!"{tag} create3pBlock"
    (← createThirdPartyBlock suite req extKp.secretKey "ext_role(\"admin\"); check if resource(\"file1\");")
    (fmtAuthErr {})
  let tok2 ← expectOk s!"{tag} append3pBlock"
    (← appendThirdPartyBlock suite tok1 contents (some extKp.publicKey)) (fmtAuthErr {})

  -- Cross-attenuation: Rust attenuates the unsealed Lean token, then both Lean & Rust verify it
  let unsealedPath := tmpDir / s!"lean_unsealed_{algName alg}.bc"
  let rustAttPath  := tmpDir / s!"lean_plus_rust_att_{algName alg}.bc"
  IO.FS.writeBinFile unsealedPath tok2.toBytes
  let rustAttBytes ← runCliCaptureBytes biscuitBin
    #["attenuate", "--raw-input", "--raw-output", "--block", "check if operation(\"read\");", unsealedPath.toString]
    rustAttPath s!"{tag} rust attenuate"
  let parsedCross ← expectOk s!"{tag} parse rust-attenuated"
    (parseToken suite rootKp.publicKey rustAttBytes) (fmtAuthErr {})
  assertTrue s!"{tag} cross blockCount == 4" (parsedCross.blockCount == 4)
  match authorize suite rootKp.publicKey rustAttBytes "resource(\"file1\"); operation(\"read\"); allow if true;" with
  | .allow 0 => pure ()
  | other => throw (IO.userError s!"{tag} cross-attenuated allow failed: {other == .allow 0}")
  match authorize suite rootKp.publicKey rustAttBytes "resource(\"file1\"); operation(\"write\"); allow if true;" with
  | .deny (.unauthorized (.allow 0) _) => pure ()
  | _ => throw (IO.userError s!"{tag} cross-attenuated deny expected unauthorized")

  -- Seal in Lean and verify with biscuit-cli inspect + authorize + revocation_ids
  let tokSealed ← expectOk s!"{tag} sealToken" (← sealToken suite tok2) (fmtAuthErr {})
  let sealedPath := tmpDir / s!"lean_sealed_{algName alg}.bc"
  IO.FS.writeBinFile sealedPath tokSealed.toBytes

  let allowAuth := "resource(\"file1\"); operation(\"read\"); allow if right(\"file1\", \"read\");"
  let inspectOut ← runCliOk biscuitBin
    #["inspect", "--json", "--raw-input", "--max-time", "100ms",
      "--public-key", rootPkStr, "--authorize-with", allowAuth, sealedPath.toString]
    s!"{tag} rust inspect allow"
  let inspectJson ← parseJson s!"{tag} parse inspect json" inspectOut
  let (sigOk, isSealed, rustRevIds) ← expectOk s!"{tag} parse inspect fields" (parseRustInspectRevIds inspectJson) id
  assertTrue s!"{tag} rust signatures_check" sigOk
  assertTrue s!"{tag} rust sealed == true" isSealed
  let leanRevIds := tokSealed.revocationIds.map encodeHex
  assertTrue s!"{tag} rust revIds match Lean primary revIds"
    (rustRevIds.size == 3 && leanRevIds.extract 0 3 == rustRevIds)

  -- Negative authorization in both Rust and Lean (revoked(true) triggers reject if)
  let denyAuth := "resource(\"file1\"); operation(\"read\"); revoked(true); allow if true;"
  runCliFail biscuitBin
    #["inspect", "--json", "--raw-input", "--max-time", "100ms",
      "--public-key", rootPkStr, "--authorize-with", denyAuth, sealedPath.toString]
    s!"{tag} rust inspect deny"
  match authorize suite rootKp.publicKey tokSealed.toBytes denyAuth with
  | .deny (.unauthorized (.allow 0) cs) =>
      assertTrue s!"{tag} lean deny failed 1 check" (cs.size == 1)
  | _ => throw (IO.userError s!"{tag} lean deny mismatch")

  -- Snapshot Lean → Rust: export AuthorizerSnapshot from Lean and inspect + re-evaluate in biscuit-cli
  -- (Use a 2-block non-3P v3.3 token since biscuit-cli 0.6.0's inspect-snapshot rejects 3P snapshots with custom symbols.)
  let snapTok0 ← expectOk s!"{tag} snap createToken"
    (← createToken suite rootKp.secretKey
      "right(\"file1\", \"read\"); allowed_ops({\"read\", \"write\"}); check if [1, 2, 3].all($x -> $x > 0), {\"k\": 7}.get(\"k\") == 7; check if (true === 1).try_or(true);"
      (context := some "lean-snap")) (fmtAuthErr {})
  let snapTok1 ← expectOk s!"{tag} snap attenuateToken"
    (← attenuateToken suite snapTok0 attBlockCode) (fmtAuthErr {})
  let (snapAuth, snapDec) ← expectOk s!"{tag} snap authorizeWithState"
    (authorizeWithState suite rootKp.publicKey snapTok1.toBytes allowAuth) (fmtAuthErr {})
  assertTrue s!"{tag} snap lean allow == 0" (snapDec == .allow 0)
  let snapPath := tmpDir / s!"lean_snap_{algName alg}.bin"
  IO.FS.writeBinFile snapPath snapAuth.toSnapshotBytes
  let snapOut ← runCliOk biscuitBin
    #["inspect-snapshot", "--json", "--raw-input", "--max-time", "100ms", snapPath.toString]
    s!"{tag} rust inspect-snapshot"
  let _ ← parseJson s!"{tag} parse rust snapshot json" snapOut

  -- Also verify Lean's own AuthorizerSnapshot round-trip on the 3-block 3P sealed token
  let (finalAuth, dec) ← expectOk s!"{tag} authorizeWithState"
    (authorizeWithState suite rootKp.publicKey tokSealed.toBytes allowAuth) (fmtAuthErr {})
  assertTrue s!"{tag} lean allow == 0" (dec == .allow 0)
  let restored3p ← expectOk s!"{tag} lean 3p snapshot round-trip"
    (Authorizer.fromSnapshotBytes finalAuth.toSnapshotBytes) (fmtAuthErr {})
  assertTrue s!"{tag} lean 3p snapshot world eq" (restored3p.world == finalAuth.world)

/-! ### Part 2: Rust (`biscuit-cli`) → Lean (plus cross-3P & tamper tests) -/

private def testRustToLean (biscuitBin : String) (tmpDir : System.FilePath) (alg : Algorithm) : IO Unit := do
  let suite := BiscuitExtern.suite
  let tag := s!"rust->lean/{algName alg}"
  let rootKpOut ← runCliOk biscuitBin #["keypair", "--key-algorithm", algName alg] s!"{tag} root keypair"
  let extKpOut  ← runCliOk biscuitBin #["keypair", "--key-algorithm", algName alg] s!"{tag} ext keypair"
  let rootKp ← parseKeypairOutput alg rootKpOut
  let extKp  ← parseKeypairOutput alg extKpOut
  let rootSkStr := formatCliPrivateKey rootKp.secretKey
  let rootPkStr := formatCliPublicKey rootKp.publicKey
  let extSkStr  := formatCliPrivateKey extKp.secretKey
  let extPkStr  := formatCliPublicKey extKp.publicKey

  let authFile := tmpDir / s!"rust_auth_{algName alg}.dl"
  IO.FS.writeFile authFile
    (s!"right(\"doc42\", \"read\");\n" ++
     s!"check if ext_ok(true) trusting {extPkStr};\n")
  let tok0Path := tmpDir / s!"rust_tok0_{algName alg}.bc"
  let _ ← runCliCaptureBytes biscuitBin
    #["generate", "--raw", "--private-key", rootSkStr, authFile.toString]
    tok0Path s!"{tag} generate"

  let tok1Path := tmpDir / s!"rust_tok1_{algName alg}.bc"
  let _ ← runCliCaptureBytes biscuitBin
    #["attenuate", "--raw-input", "--raw-output", "--block",
      "check if resource($r), $r.starts_with(\"doc\"); reject if blocked(true);",
      tok0Path.toString]
    tok1Path s!"{tag} attenuate"

  let reqPath := tmpDir / s!"rust_req_{algName alg}.bin"
  let _ ← runCliCaptureBytes biscuitBin
    #["generate-third-party-block-request", "--raw-input", "--raw-output", tok1Path.toString]
    reqPath s!"{tag} gen 3p req"

  let blk3pPath := tmpDir / s!"rust_3p_{algName alg}.bin"
  let blk3pBytes ← runCliCaptureBytes biscuitBin
    #["generate-third-party-block", "--raw-input", "--raw-output",
      "--private-key", extSkStr, "--block", "ext_ok(true); check if operation(\"read\");",
      reqPath.toString]
    blk3pPath s!"{tag} gen 3p block"

  let tok2Path := tmpDir / s!"rust_tok2_{algName alg}.bc"
  let _ ← runCliCaptureBytes biscuitBin
    #["append-third-party-block", "--raw-input", "--raw-output",
      "--raw-block-contents", "--block-contents-file", blk3pPath.toString,
      tok1Path.toString]
    tok2Path s!"{tag} append 3p block"

  let sealedPath := tmpDir / s!"rust_sealed_{algName alg}.bc"
  let rustSealedBytes ← runCliCaptureBytes biscuitBin
    #["seal", "--raw-input", "--raw-output", tok2Path.toString]
    sealedPath s!"{tag} seal"

  -- Inspect in Rust and dump raw AuthorizerSnapshot + AuthorizerPolicies
  let allowAuth := "resource(\"doc42\"); operation(\"read\"); allow if right(\"doc42\", \"read\");"
  let rustSnapPath := tmpDir / s!"rust_snap_{algName alg}.bin"
  let rustPolsPath := tmpDir / s!"rust_pols_{algName alg}.bin"
  let inspectOut ← runCliOk biscuitBin
    #["inspect", "--json", "--raw-input", "--max-time", "100ms", "--public-key", rootPkStr,
      "--authorize-with", allowAuth,
      "--dump-snapshot-to", rustSnapPath.toString, "--dump-raw-snapshot",
      "--dump-policies-snapshot-to", rustPolsPath.toString, "--dump-raw-policies-snapshot",
      sealedPath.toString]
    s!"{tag} rust inspect + dump"
  let inspectJson ← parseJson s!"{tag} parse inspect json" inspectOut
  let (sigOk, isSealed, rustRevIds) ← expectOk s!"{tag} parse inspect fields" (parseRustInspectRevIds inspectJson) id
  assertTrue s!"{tag} rust sigOk" sigOk
  assertTrue s!"{tag} rust sealed" isSealed

  -- Parse & verify Rust's sealed token in Lean
  let tok ← expectOk s!"{tag} lean parseToken"
    (parseToken suite rootKp.publicKey rustSealedBytes) (fmtAuthErr {})
  assertTrue s!"{tag} lean isSealed" tok.isSealed
  assertTrue s!"{tag} lean blockCount == 3" (tok.blockCount == 3)
  let leanRevIds := tok.revocationIds.map encodeHex
  assertTrue s!"{tag} lean revIds match rust revIds"
    (rustRevIds.size == 3 && leanRevIds.extract 0 3 == rustRevIds)

  -- Authorize in Lean (allow & deny)
  match authorize suite rootKp.publicKey rustSealedBytes allowAuth with
  | .allow 0 => pure ()
  | _ => throw (IO.userError s!"{tag} lean allow expected allow(0)")
  match authorize suite rootKp.publicKey rustSealedBytes
      "resource(\"doc42\"); operation(\"read\"); blocked(true); allow if true;" with
  | .deny (.unauthorized (.allow 0) cs) =>
      assertTrue s!"{tag} lean reject-if failed 1 check" (cs.size == 1)
  | _ => throw (IO.userError s!"{tag} lean deny expected unauthorized")

  -- Rust → Lean AuthorizerSnapshot & AuthorizerPolicies interop
  let rustSnapBytes ← IO.FS.readBinFile rustSnapPath
  let restoredSnap ← expectOk s!"{tag} lean fromSnapshotBytes(rust)"
    (Authorizer.fromSnapshotBytes rustSnapBytes) (fmtAuthErr {})
  assertTrue s!"{tag} rust snapshot has 3 blocks" (restoredSnap.tokenBlocks.size == 3)
  assertTrue s!"{tag} rust snapshot re-encode round-trips"
    (Authorizer.fromSnapshotBytes restoredSnap.toSnapshotBytes |>.isOk)

  let rustPolsBytes ← IO.FS.readBinFile rustPolsPath
  let authFromPolsSnap ← expectOk s!"{tag} lean fromSnapshotBytes(rust policies snapshot)"
    (Authorizer.fromSnapshotBytes rustPolsBytes >>= (·.addToken tok)) (fmtAuthErr {})
  assertTrue s!"{tag} authorize via rust policies snapshot" (authFromPolsSnap.authorize == .allow 0)
  let polRoundTrip ← expectOk s!"{tag} lean AuthorizerPolicies round-trip"
    (Authorizer.empty.addToken tok >>= (·.addPoliciesBytes authFromPolsSnap.toPoliciesBytes)) (fmtAuthErr {})
  assertTrue s!"{tag} authorize via AuthorizerPolicies round-trip" (polRoundTrip.authorize == .allow 0)

  -- Rust → Lean version-feature compatibility: biscuit-cli emits v3 for arrays/maps/nested-null/.get/block-scopes
  -- and v4 for `!==`; verify Lean accepts and authorizes every such token.
  let compatAuthFile := tmpDir / s!"rust_compat_v3_{algName alg}.dl"
  IO.FS.writeFile compatAuthFile
    ("trusting authority;\n" ++
     "arr([1, 2]);\n" ++
     "arr_null([null]);\n" ++
     "mp({\"k\": 1});\n" ++
     "mp_null({\"k\": null});\n" ++
     "check if [1, 2].get(0) === 1;\n")
  let compatTok0Path := tmpDir / s!"rust_compat0_{algName alg}.bc"
  let _ ← runCliCaptureBytes biscuitBin
    #["generate", "--raw", "--private-key", rootSkStr, compatAuthFile.toString]
    compatTok0Path s!"{tag} compat v3 generate"
  let compatTok1Path := tmpDir / s!"rust_compat1_{algName alg}.bc"
  let compatBytes ← runCliCaptureBytes biscuitBin
    #["attenuate", "--raw-input", "--raw-output", "--block",
      "trusting previous; check if arr([1, 2]), [1] !== [2];",
      compatTok0Path.toString]
    compatTok1Path s!"{tag} compat v3/v4 attenuate"
  let compatTok ← expectOk s!"{tag} lean parseToken(rust compat v3/v4)"
    (parseToken suite rootKp.publicKey compatBytes) (fmtAuthErr {})
  let compatAuth ← expectOk s!"{tag} lean authorize setup(rust compat v3/v4)"
    (Authorizer.empty.addToken compatTok >>= (·.addCode "allow if arr([1, 2]), mp({\"k\": 1});")) (fmtAuthErr {})
  assertTrue s!"{tag} lean authorize(rust compat v3/v4)" (compatAuth.authorize == .allow 0)

  -- Negative tamper / strip / transplant / sealed checks on Rust's token
  let wrongKp ← expectOk s!"{tag} wrong keygen" (← suite.keygen alg) (reprStr ·)
  match parseToken suite wrongKp.publicKey rustSealedBytes with
  | .error (.crypto (.invalidSignature 0)) => pure ()
  | _ => throw (IO.userError s!"{tag} wrong root key must fail invalidSignature 0")

  match parseToken suite rootKp.publicKey rustSealedBytes (allowSealed := false) with
  | .error (.crypto _) => pure ()
  | _ => throw (IO.userError s!"{tag} allowSealed=false must reject Rust sealed token")

  match createThirdPartyRequest tok with
  | .error (.crypto _) => pure ()
  | _ => throw (IO.userError s!"{tag} createThirdPartyRequest must reject sealed token")

  -- Tamper with block 1 bytes inside RawToken
  let rawTampered : RawToken := {
    tok.raw with
    blocks := tok.raw.blocks.modify 0 fun sb =>
      { sb with block := sb.block.push 0x00 }
  }
  match parseToken suite rootKp.publicKey (encodeRawToken rawTampered) with
  | .error (.crypto (.invalidSignature 1)) => pure ()
  | _ => throw (IO.userError s!"{tag} tampered block 1 must fail invalidSignature 1")

  -- Strip block 2 (the 3rd-party block) from sealed token
  let rawStripped : RawToken := {
    tok.raw with
    blocks := tok.raw.blocks.pop
  }
  match parseToken suite rootKp.publicKey (encodeRawToken rawStripped) with
  | .error (.crypto .invalidFinalSignature) => pure ()
  | _ => throw (IO.userError s!"{tag} stripped block must fail invalidFinalSignature")

  -- Transplant Rust's 3rd-party block onto a different token's tail → invalidExternalSignature
  let otherTok ← expectOk s!"{tag} otherTok"
    (← createToken suite rootKp.secretKey "right(\"other\", \"read\");") (fmtAuthErr {})
  let rust3pContents ← expectOk s!"{tag} decode rust 3p contents"
    (decodeThirdPartyBlockContents blk3pBytes) (reprStr ·)
  match ← appendThirdPartyBlock suite otherTok rust3pContents (some extKp.publicKey) with
  | .error (.crypto (.invalidExternalSignature 1)) => pure ()
  | _ => throw (IO.userError s!"{tag} transplanted 3p block must fail invalidExternalSignature")

  -- Cross-3P round-trip: Lean creates token + request → Rust signs 3P block → Lean appends → both verify
  let leanTok ← expectOk s!"{tag} cross3p createToken"
    (← createToken suite rootKp.secretKey s!"right(\"x\", \"read\"); check if ext_ok(true) trusting {extPkStr};")
    (fmtAuthErr {})
  let leanReq ← expectOk s!"{tag} cross3p req" (createThirdPartyRequest leanTok) (fmtAuthErr {})
  let leanReqPath := tmpDir / s!"lean_3p_req_{algName alg}.bin"
  IO.FS.writeBinFile leanReqPath
    (encodeThirdPartyBlockRequest leanReq)
  let rustSigned3pPath := tmpDir / s!"rust_signed_3p_{algName alg}.bin"
  let rustSigned3pBytes ← runCliCaptureBytes biscuitBin
    #["generate-third-party-block", "--raw-input", "--raw-output",
      "--private-key", extSkStr, "--block", "ext_ok(true);", leanReqPath.toString]
    rustSigned3pPath s!"{tag} cross3p rust sign"
  let decoded3p ← expectOk s!"{tag} cross3p decode contents"
    (decodeThirdPartyBlockContents rustSigned3pBytes) (reprStr ·)
  let leanWithRust3p ← expectOk s!"{tag} cross3p lean append"
    (← appendThirdPartyBlock suite leanTok decoded3p (some extKp.publicKey)) (fmtAuthErr {})
  assertTrue s!"{tag} cross3p lean authorize"
    (authorize suite rootKp.publicKey leanWithRust3p.toBytes "allow if right(\"x\", \"read\");" == .allow 0)
  let cross3pPath := tmpDir / s!"lean_with_rust_3p_{algName alg}.bc"
  IO.FS.writeBinFile cross3pPath leanWithRust3p.toBytes
  let _ ← runCliOk biscuitBin
    #["inspect", "--json", "--raw-input", "--max-time", "100ms", "--public-key", rootPkStr,
      "--authorize-with", "allow if right(\"x\", \"read\");", cross3pPath.toString]
    s!"{tag} cross3p rust verify"

/-! ### Part 3: Downstream Library E2E Test (all 3 algorithms, Params, FFI, RunLimits) -/

private def testLibraryE2E : IO Unit := do
  let suite := BiscuitExtern.suite
  let ffi : FfiTable :=
    FfiTable.empty
      |>.registerUnary "is_even" (fun
        | .integer n => .ok (.bool (n % 2 == 0))
        | _          => .error "expected int")
      |>.registerBinary "concat_dash" (fun
        | .string a, .string b => .ok (.string s!"{a}-{b}")
        | _, _                 => .error "expected strings")

  for alg in [Algorithm.ed25519, Algorithm.secp256r1, Algorithm.secp384r1] do
    let rootKp ← expectOk s!"e2e/{algName alg} root" (← suite.keygen alg) (reprStr ·)
    let extKp  ← expectOk s!"e2e/{algName alg} ext"  (← suite.keygen alg) (reprStr ·)
    let authParams : Params := {
      terms := #[("res", .string "secret.txt"), ("num", .integer 42)]
      publicKeys := #[("ext", extKp.publicKey)]
    }
    let tok0 ← expectOk s!"e2e/{algName alg} create"
      (← createToken suite rootKp.secretKey
        "right({res}, \"read\"); level({num}); check if badge(\"ok\") trusting {ext};"
        (params := authParams) (context := some "ctx-0") (rootKeyId := some 7))
      (fmtAuthErr {})
    assertTrue s!"e2e/{algName alg} rootKeyId == some 7" (tok0.raw.rootKeyId == some 7)

    let tok1 ← expectOk s!"e2e/{algName alg} attenuate"
      (← attenuateToken suite tok0
        "check if level($n), $n.extern::is_even(); check if \"a\".extern::concat_dash(\"b\") == \"a-b\";")
      (fmtAuthErr {})
    let req ← expectOk s!"e2e/{algName alg} 3p req" (createThirdPartyRequest tok1) (fmtAuthErr {})
    let c3p ← expectOk s!"e2e/{algName alg} 3p block"
      (← createThirdPartyBlock suite req extKp.secretKey "badge(\"ok\");") (fmtAuthErr {})
    let tok2 ← expectOk s!"e2e/{algName alg} 3p append"
      (← appendThirdPartyBlock suite tok1 c3p (some extKp.publicKey)) (fmtAuthErr {})
    let tokS ← expectOk s!"e2e/{algName alg} seal" (← sealToken suite tok2) (fmtAuthErr {})

    let parsed ← expectOk s!"e2e/{algName alg} parse"
      (parseToken suite rootKp.publicKey tokS.toBytes) (fmtAuthErr {})
    let auth0 := (Authorizer.empty.withLimits RunLimits.specDefault).withFfi ffi
    let auth1 ← expectOk s!"e2e/{algName alg} addToken" (auth0.addToken parsed) (fmtAuthErr {})
    let auth ← expectOk s!"e2e/{algName alg} addCode"
      (auth1.addCode "allow if right({target}, \"read\");" { terms := #[("target", .string "secret.txt")] })
      (fmtAuthErr auth1.symbols)
    let (finalAuth, dec) := auth.evaluate
    assertTrue s!"e2e/{algName alg} authorize allow(0)" (dec == .allow 0)
    let qFacts ← expectOk s!"e2e/{algName alg} queryCode"
      (finalAuth.queryCode "found($r, $n) <- right($r, \"read\"), level($n)")
      (fmtAuthErr finalAuth.symbols)
    assertTrue s!"e2e/{algName alg} query returned 1 fact" (qFacts.size == 1)

    -- Verify ECDSA revocationIds include both raw and malleated forms (6 total for 3-block ECDSA)
    let revCount := parsed.revocationIds.size
    match alg with
    | .ed25519 => assertTrue "ed25519 3-block revIds == 3" (revCount == 3)
    | .secp256r1 | .secp384r1 => assertTrue s!"{algName alg} 3-block revIds == 6" (revCount == 6)

  -- RunLimits enforcement (maxFacts, maxIterations, maxSteps)
  let tinyFactsAuth ← expectOk "tinyFacts"
    ((Authorizer.empty.withLimits { maxFacts := 2, maxIterations := 10, maxTimeMs := 1000, maxSteps := some 1000 })
      |>.addCode "a(1); a(2); b($x) <- a($x); allow if true;") (fmtAuthErr {})
  assertTrue "maxFacts enforced" (tinyFactsAuth.authorize == .deny (.datalog .tooManyFacts))

  let tinyIterAuth ← expectOk "tinyIter"
    ((Authorizer.empty.withLimits { maxFacts := 100, maxIterations := 1, maxTimeMs := 1000, maxSteps := some 1000 })
      |>.addCode "a(0); b($x) <- a($x); c($x) <- b($x); allow if true;")
      (fmtAuthErr {})
  assertTrue "maxIterations enforced" (tinyIterAuth.authorize == .deny (.datalog .tooManyIterations))

  let tinyStepAuth ← expectOk "tinySteps"
    ((Authorizer.empty.withLimits { maxFacts := 100, maxIterations := 100, maxTimeMs := 1000, maxSteps := some 1 })
      |>.addCode "a(1); a(2); a(3); check if a($x), $x == 3; allow if true;") (fmtAuthErr {})
  assertTrue "maxSteps enforced" (tinyStepAuth.authorize == .deny (.datalog .tooManySteps))

/-! ### Part 4: Security, Parser, Validation, FFI & Stateful Authorizer Regressions -/

private def testRegressions : IO Unit := do
  let suite := BiscuitExtern.suite

  -- 1. C FFI boundary error paths (wrong lengths, malformed DER, off-curve SEC1, clean error queue)
  for alg in [Algorithm.ed25519, Algorithm.secp256r1, Algorithm.secp384r1] do
    let badSk : SecretKey := { algorithm := alg, bytes := ByteArray.mk #[1, 2, 3] }
    assertTrue s!"ffi/{algName alg} short sk rejected" (suite.publicFromSk badSk |>.isOk |>.not)
    let badPk : PublicKey := { algorithm := alg, bytes := ByteArray.mk #[1, 2, 3] }
    assertTrue s!"ffi/{algName alg} short pk verify rejected"
      (suite.verify badPk "msg".toUTF8 (ByteArray.mk #[0, 1]) |>.isOk |>.not)
    let kp ← expectOk s!"ffi/{algName alg} keygen" (← suite.keygen alg) (reprStr ·)
    let sig ← expectOk s!"ffi/{algName alg} sign" (← suite.sign kp.secretKey "hello".toUTF8) (reprStr ·)
    -- Wrong message returns `.ok false` and leaves OpenSSL error queue clean
    assertTrue s!"ffi/{algName alg} wrong msg == ok false"
      (match suite.verify kp.publicKey "wrong".toUTF8 sig with | .ok false => true | _ => false)
    assertTrue s!"ffi/{algName alg} valid verify still ok true after failure"
      (match suite.verify kp.publicKey "hello".toUTF8 sig with | .ok true => true | _ => false)
    let h256 := suite.sha256 "hello".toUTF8
    assertTrue s!"ffi/{algName alg} sha256 non-zero after verify failure"
      (h256.size == 32 && h256.data.any (· != 0))
    match alg with
    | .ed25519 => pure ()
    | .secp256r1 | .secp384r1 =>
        let badDer := ByteArray.mk #[0x30, 0x03, 0x02, 0x01, 0x00]
        assertTrue s!"ffi/{algName alg} malformed DER rejected"
          (match suite.verify kp.publicKey "hello".toUTF8 badDer with | .ok true => false | _ => true)
        -- 0x02 followed by all 0xFF bytes is out of field range (invalid/off-curve SEC1 point)
        let badSec1 := ByteArray.mk ((0x02 : UInt8) :: List.replicate (alg.publicKeySize - 1) (0xFF : UInt8)).toArray
        assertTrue s!"ffi/{algName alg} off-curve SEC1 rejected"
          (suite.verify { algorithm := alg, bytes := badSec1 } "hello".toUTF8 sig |>.isOk |>.not)

  -- 2. Parser & AST edge cases (Biscuit v3.3 alignment)
  for okCode in ["_foo(1);", ":foo(1);", ":(1);", "a({\"k\":true});", "a({\"k\":1});",
      "a(\"x\\ny\");", "a(2024-01-01T00:00:00Z);"] do
    assertTrue s!"parser accepts [{okCode}]" (parseBlock okCode |>.isOk)
  for badCode in ["a(hex:);", "a(hex:01_02);", "a(hex:gg);", "a({[1], [2]});",
      "a({1, \"x\"});", "a({{1}});", "a(\"x\\ry\");", "a(\"x\\ty\");", "a(\"x\\0y\");",
      "a(10000-01-01T00:00:00Z);", "b($y) <- a($x);", "check if a($x), $z == 1;"] do
    assertTrue s!"parser rejects [{badCode}]" (parseBlock badCode |>.isOk |>.not)
  -- Direct parseDateRange bounds safety on truncated inputs
  assertTrue "parseDateRange rejects truncated tz"
    (parseDateRange "2024-01-01T00:00:00+".toUTF8 0 20 |>.isOk |>.not)
  assertTrue "parseDateRange rejects 5-digit year"
    (parseDateRange "10000-01-01T00:00:00Z".toUTF8 0 21 |>.isOk |>.not)
  -- printFact escapes newline cleanly so it round-trips through parseFact
  let (nlFact, nlSt) ← expectOk "parseFact newline" (parseFact "a(\"line1\\nline2\")") (reprStr ·)
  let nlPrinted := printFact nlSt nlFact
  assertTrue "printFact escapes newline" (nlPrinted == "a(\"line1\\nline2\")")
  assertTrue "parseFact round-trips escaped newline" (parseFact nlPrinted |>.isOk)
  -- Wire-level Term.validate enforces set homogeneity and forbids arrays inside sets
  assertTrue "Term.validate rejects array in set"
    (match Term.validate (.set #[.array #[.integer 1]]) with | .error .arrayInSet => true | _ => false)
  assertTrue "Term.validate rejects heterogeneous set"
    (match Term.validate (.set #[.integer 1, .string 0]) with | .error .heterogeneousSet => true | _ => false)
  -- Authorizer rejects top-level `trusting previous;`
  assertTrue "parseAuthorizer rejects top-level trusting previous"
    (parseAuthorizer "trusting previous; allow if true;" |>.isOk |>.not)

  -- 3. Construction, policies, snapshot validation & block version-feature gating
  let rootKp ← expectOk "reg keygen" (← suite.keygen .secp384r1) (reprStr ·)
  let extKp  ← expectOk "reg ext keygen" (← suite.keygen .secp384r1) (reprStr ·)
  assertTrue "createToken rejects invalid version 2"
    ((← createToken suite rootKp.secretKey "a(1);" (version := some 2)) |>.isOk |>.not)
  assertTrue "createToken rejects v3 block with v6 reject-if"
    ((← createToken suite rootKp.secretKey "reject if a(1);" (version := some 3)) |>.isOk |>.not)
  assertTrue "createToken rejects v3 block with v4 check-all"
    ((← createToken suite rootKp.secretKey "check all a(1);" (version := some 3)) |>.isOk |>.not)
  let tok0 ← expectOk "reg createToken v3"
    (← createToken suite rootKp.secretKey "a(1);" (version := some 3)) (fmtAuthErr {})
  let req0 ← expectOk "reg 3p req" (createThirdPartyRequest tok0) (fmtAuthErr {})
  assertTrue "createThirdPartyBlock rejects v4"
    ((← createThirdPartyBlock suite req0 extKp.secretKey "b(1);" (version := some 4)) |>.isOk |>.not)
  let badSymParams : Params := { terms := #[("bad", .term (.string 999999))] }
  assertTrue "createToken rejects unknown symbol ref"
    (match ← createToken suite rootKp.secretKey "f({bad});" (params := badSymParams) with
     | .error (.symbol (.unknownSymbol 999999)) => true | _ => false)
  assertTrue "attenuateToken rejects unknown symbol ref"
    (match ← attenuateToken suite tok0 "f({bad});" (params := badSymParams) with
     | .error (.symbol (.unknownSymbol 999999)) => true | _ => false)
  assertTrue "createThirdPartyBlock rejects unknown symbol ref"
    (match ← createThirdPartyBlock suite req0 extKp.secretKey "f({bad});" (params := badSymParams) with
     | .error (.symbol (.unknownSymbol 999999)) => true | _ => false)
  -- Snapshot rejects duplicate/default-overlapping symbols and authorizer `previous` scope
  let badSnapDup : Protobuf.AuthorizerSnapshot := {
    Authorizer.empty.toSnapshot with
    world := { Authorizer.empty.toSnapshot.world with symbols := #["read"] }
  }
  assertTrue "fromSnapshot rejects default-table overlap symbol"
    (Authorizer.fromSnapshot badSnapDup |>.isOk |>.not)
  let badSnapPrev : Protobuf.AuthorizerSnapshot := {
    Authorizer.empty.toSnapshot with
    world := {
      Authorizer.empty.toSnapshot.world with
      authorizerBlock := { Authorizer.empty.toSnapshot.world.authorizerBlock with scope := #[.previous] }
    }
  }
  assertTrue "fromSnapshot rejects authorizer previous scope"
    (match Authorizer.fromSnapshot badSnapPrev with | .error .invalidAuthorizerScope => true | _ => false)

  -- 4. Stateful Authorizer mutations reset stale world & converged snapshot re-evaluation
  let mutAuth0 ← expectOk "mutAuth0" (Authorizer.empty.addCode "a(1); allow if a(1);") (fmtAuthErr {})
  let (mutAuth1, dec1) := mutAuth0.evaluate
  assertTrue "mutAuth1 allow(0)" (dec1 == .allow 0)
  let mutAuth2 ← expectOk "mutAuth2 addCode" (mutAuth1.addCode "extra(42);") (fmtAuthErr mutAuth1.symbols)
  let qExtra ← expectOk "mutAuth2 query sees newly added fact"
    (mutAuth2.queryCode "out($x) <- extra($x)") (fmtAuthErr mutAuth2.symbols)
  assertTrue "mutAuth2 query returned extra(42)" (qExtra.size == 1)

  -- Converged snapshot at exact iteration cap (2 iterations for 1 rule: pass 1 derives `b(1)`, pass 2 reaches fixpoint)
  -- re-evaluates cleanly without re-running rules and failing `.tooManyIterations`.
  let tightAuth ← expectOk "tightAuth"
    ((Authorizer.empty.withLimits { maxFacts := 100, maxIterations := 2, maxTimeMs := 1000, maxSteps := some 1000 })
      |>.addCode "a(1); b($x) <- a($x); allow if b(1);") (fmtAuthErr {})
  let (tightDone, tightDec) := tightAuth.evaluate
  assertTrue "tightAuth allow(0)" (tightDec == .allow 0)
  assertTrue "tightAuth reached exact iteration cap (2)" (tightDone.world.iterations == 2)
  let tightRestored ← expectOk "tightRestored"
    (Authorizer.fromSnapshotBytes tightDone.toSnapshotBytes) (fmtAuthErr {})
  assertTrue "tightRestored marked worldConverged = true" tightRestored.worldConverged
  assertTrue "converged snapshot re-evaluates cleanly at exact maxIterations=2"
    (tightRestored.authorize == .allow 0)

  -- 5. secp384r1 negative tamper, strip, transplant & block-0 external signature checks
  let tok384_0 ← expectOk "384 create"
    (← createToken suite rootKp.secretKey "right(\"doc\", \"read\");") (fmtAuthErr {})
  let tok384_1 ← expectOk "384 attenuate"
    (← attenuateToken suite tok384_0 "check if operation(\"read\");") (fmtAuthErr {})
  let req384 ← expectOk "384 3p req" (createThirdPartyRequest tok384_1) (fmtAuthErr {})
  let c384 ← expectOk "384 3p create"
    (← createThirdPartyBlock suite req384 extKp.secretKey "ext_verified(true);") (fmtAuthErr {})
  let tok384_2 ← expectOk "384 3p append"
    (← appendThirdPartyBlock suite tok384_1 c384 (some extKp.publicKey)) (fmtAuthErr {})
  let tok384_S ← expectOk "384 seal" (← sealToken suite tok384_2) (fmtAuthErr {})
  -- Tamper authority block bytes
  let tampered384 : RawToken := {
    tok384_S.raw with
    authority := { tok384_S.raw.authority with block := tok384_S.raw.authority.block.push 0x00 }
  }
  assertTrue "384 tampered authority fails invalidSignature 0"
    (match parseToken suite rootKp.publicKey (encodeRawToken tampered384) with
     | .error (.crypto (.invalidSignature 0)) => true | _ => false)
  -- Strip attenuation blocks (sealed & unsealed)
  let stripped384 : RawToken := { tok384_S.raw with blocks := #[] }
  assertTrue "384 stripped sealed token fails"
    (parseToken suite rootKp.publicKey (encodeRawToken stripped384) |>.isOk |>.not)
  let strippedUnsealed : RawToken := { tok384_2.raw with blocks := #[] }
  assertTrue "384 stripped unsealed token fails keyPairMismatch"
    (match parseToken suite rootKp.publicKey (encodeRawToken strippedUnsealed) with
     | .error (.crypto .keyPairMismatch) => true | _ => false)
  -- Transplant 3P block onto a different token lineage
  let otherTok384 ← expectOk "384 other token"
    (← createToken suite rootKp.secretKey "right(\"other\", \"read\");") (fmtAuthErr {})
  assertTrue "384 3P transplant onto different lineage fails"
    ((← appendThirdPartyBlock suite otherTok384 c384 (some extKp.publicKey)) |>.isOk |>.not)
  -- Block 0 with external signature fails with `.authorityCannotHaveExternalSignature`
  let authExt384 : RawToken := {
    tok384_0.raw with
    authority := { tok384_0.raw.authority with externalSignature := some c384.externalSignature }
  }
  assertTrue "384 block-0 externalSignature fails authorityCannotHaveExternalSignature"
    (match verifyChain suite rootKp.publicKey authExt384 with
     | .error .authorityCannotHaveExternalSignature => true | _ => false)

  -- 6. Auto-computed minimal block versions when `version` is omitted
  let tokAuto3 ← expectOk "auto v3"
    (← createToken suite rootKp.secretKey "a(1);") (fmtAuthErr {})
  assertTrue "auto v3 for a(1);" (tokAuto3.blocks[0]?.bind (·.version) == some 3)
  let tokAuto4a ← expectOk "auto v4 check all"
    (← createToken suite rootKp.secretKey "check all a(1);") (fmtAuthErr {})
  assertTrue "auto v4 for check all a(1);" (tokAuto4a.blocks[0]?.bind (·.version) == some 4)
  let tokAuto4b ← expectOk "auto v4 !=="
    (← createToken suite rootKp.secretKey "check if 1 !== 2;") (fmtAuthErr {})
  assertTrue "auto v4 for check if 1 !== 2;" (tokAuto4b.blocks[0]?.bind (·.version) == some 4)
  let tokAuto5a ← expectOk "auto v5 =="
    (← createToken suite rootKp.secretKey "check if 1 == \"a\";") (fmtAuthErr {})
  assertTrue "auto v5 for check if 1 == \"a\";" (tokAuto5a.blocks[0]?.bind (·.version) == some 5)
  let reqAuto ← expectOk "auto 3p req" (createThirdPartyRequest tokAuto3) (fmtAuthErr {})
  let c3pAuto ← expectOk "auto v5 3p block"
    (← createThirdPartyBlock suite reqAuto extKp.secretKey "b(1);") (fmtAuthErr {})
  let blk3pAuto ← expectOk "decode auto v5 3p block" (decodeBlock c3pAuto.payload) (reprStr ·)
  assertTrue "auto v5 for 3p block b(1);" (blk3pAuto.version == some 5)
  let tokAuto6a ← expectOk "auto v6 reject if"
    (← createToken suite rootKp.secretKey "reject if a(1);") (fmtAuthErr {})
  assertTrue "auto v6 for reject if a(1);" (tokAuto6a.blocks[0]?.bind (·.version) == some 6)
  let tokAuto6b ← expectOk "auto v6 null"
    (← createToken suite rootKp.secretKey "a(null);") (fmtAuthErr {})
  assertTrue "auto v6 for a(null);" (tokAuto6b.blocks[0]?.bind (·.version) == some 6)
  let tokExplicit6 ← expectOk "explicit some 6"
    (← createToken suite rootKp.secretKey "a(1);" (version := some 6)) (fmtAuthErr {})
  assertTrue "explicit version := some 6 stamps some 6" (tokExplicit6.blocks[0]?.bind (·.version) == some 6)
  assertTrue "explicit version := 2 still rejected"
    ((← createToken suite rootKp.secretKey "a(1);" (version := some 2)) |>.isOk |>.not)
  assertTrue "under-versioned explicit version := 3 on reject if still rejected"
    ((← createToken suite rootKp.secretKey "reject if a(1);" (version := some 3)) |>.isOk |>.not)

  -- 7. Wall-clock timeout enforcement & executionTime accounting via Authorizer.*IO
  let zeroTimeAuth ← expectOk "zeroTimeAuth"
    ((Authorizer.empty.withLimits { maxFacts := 100, maxIterations := 100, maxTimeMs := 0, maxSteps := some 1000 })
      |>.addCode "a(1); allow if a(1);") (fmtAuthErr {})
  assertTrue "maxTimeMs=0 authorizeIO returns timeout"
    ((← zeroTimeAuth.authorizeIO) == .deny (.datalog .timeout))
  assertTrue "maxTimeMs=0 queryCodeIO returns timeout"
    (match ← zeroTimeAuth.queryCodeIO "out($x) <- a($x)" with
     | .error (.datalog .timeout) => true | _ => false)

  let numFacts := String.intercalate " " ((List.range 30).map fun i => s!"num({i});")
  let cartesianCode :=
    numFacts ++ " check if num($a), num($b), num($c), num($d), $a + $b + $c + $d == 999; allow if true;"
  let cartesianAuth ← expectOk "cartesianAuth"
    ((Authorizer.empty.withLimits { maxFacts := 100000, maxIterations := 100, maxTimeMs := 1, maxSteps := none })
      |>.addCode cartesianCode) (fmtAuthErr {})
  let t0 ← IO.monoNanosNow
  let cartesianDec ← cartesianAuth.authorizeIO
  let t1 ← IO.monoNanosNow
  let elapsedMs := (t1 - t0) / 1000000
  IO.println s!"  [info] Cartesian 4-way join timeout elapsed: {elapsedMs}ms"
  assertTrue "Cartesian join authorizeIO returns timeout"
    (cartesianDec == .deny (.datalog .timeout))
  assertTrue s!"Cartesian join aborted promptly ({elapsedMs}ms < 1000ms)"
    (elapsedMs < 1000)

  let timedAuth ← expectOk "timedAuth"
    ((Authorizer.empty.withLimits { maxFacts := 100, maxIterations := 100, maxTimeMs := 1000, maxSteps := some 1000 })
      |>.addCode "a(1); a(2); b($x) <- a($x); allow if b(2);") (fmtAuthErr {})
  let (doneAuth, timedDec) ← timedAuth.evaluateIO
  assertTrue "timedAuth evaluateIO allow(0)" (timedDec == .allow 0)
  assertTrue s!"timedAuth executionTime > 0 (got {doneAuth.executionTime}ns)"
    (doneAuth.executionTime > 0)
  let timedRestored ← expectOk "timedRestored snapshot"
    (Authorizer.fromSnapshotBytes doneAuth.toSnapshotBytes) (fmtAuthErr {})
  assertTrue "executionTime round-trips through snapshot"
    (timedRestored.executionTime == doneAuth.executionTime)

def main (args : List String) : IO UInt32 := do
  let biscuitBin :=
    match args with
    | bin :: _ => bin
    | []       => "biscuit"
  let tmpDir : System.FilePath := "/tmp/biscuit_lean_interop"
  IO.FS.createDirAll tmpDir
  for alg in [Algorithm.ed25519, Algorithm.secp256r1] do
    testLeanToRust biscuitBin tmpDir alg
    IO.println s!"  [PASS] Lean -> Rust ({algName alg}): create, attenuate, 3P, cross-attenuate, seal, revIds, allow/deny, snapshot"
    testRustToLean biscuitBin tmpDir alg
    IO.println s!"  [PASS] Rust -> Lean ({algName alg}): keypair, generate, attenuate, 3P, seal, revIds, allow/deny, snapshot/policies, tamper/strip/transplant, cross-3P"
  testLibraryE2E
  IO.println "  [PASS] Library E2E (Ed25519 + secp256r1 + secp384r1, Params, FFI, query, RunLimits)"
  testRegressions
  IO.println "  [PASS] Regressions (FFI boundaries, v3.3 parser/AST, validation/version gating, stateful Authorizer/snapshots, secp384r1 tamper/strip/transplant)"
  IO.println "ALL INTEROP & E2E TESTS PASSED!"
  return 0
