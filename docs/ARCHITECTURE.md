# Architecture

`biscuit-lean` implements and verifies the Eclipse Biscuit v3.x specification ([spec/schema.proto](../spec/schema.proto)).

## Libraries

| Library | Contents | Dependencies |
| :--- | :--- | :--- |
| **`Biscuit`** | Wire codec, payload framing, signature chain, symbol tables, Datalog v3.3 engine, `lasp`-compiled parser, `Authorizer`. | Lean `Init`/`Std`, `Regex`, `lasp` |
| **`BiscuitProofs`** | Signature-chain reductions, codec round-trip/prefix soundness, payload injectivity, Datalog monotonicity & symbol invariance, end-to-end theorem. | `Biscuit`, `VCVio`, `Mathlib` |
| **`BiscuitExtern`** | Native FFI bindings (`libsodium` Ed25519, `OpenSSL` ECDSA P-256/P-384 & SHA-256). | `Biscuit` |

`Biscuit` and `BiscuitProofs` do not import `BiscuitExtern`.

## Module Dependency Graph

```text
BiscuitProofs/EndToEnd.lean                       Tests/Conformance.lean & Tests/Interop.lean
  ▲                                                 ▲
  ├── BiscuitProofs/Crypto/ChainSecurity            ├── Biscuit/Authorizer.lean
  │     ├── VerifySpec / PayloadInjectivity         │     ├── Biscuit/Crypto/Chain.lean
  │     └── SingleBlockSecurity / MultiBlockSecurity│     │     ├── Biscuit/Crypto/Payload.lean
  ├── BiscuitProofs/Format/CodecSoundness           │     │     └── Biscuit/Crypto/Interface.lean ◄─ BiscuitExtern/*
  │     ├── WirePrimitives / MessageRoundtrip       │     ├── Biscuit/Format/Protobuf/*
  │     └── SymbolTableSoundness                    │     ├── Biscuit/Format/SymbolTable.lean
  └── BiscuitProofs/Datalog/                        │     └── Biscuit/Datalog/World.lean
        ├── Common / ExprSoundness                  │           ├── Biscuit/Datalog/Ast.lean
        ├── WorldIsolation / Monotonicity           │           ├── Biscuit/Datalog/Expr.lean (Regex)
        └── SymbolInvariance                        │           └── Biscuit/Datalog/Parser.lean (lasp)
```

## Cryptography (`Biscuit/Crypto/`)

### Algorithms & `SignatureSuite`
Blocks in a single token may mix algorithms (`Algorithm.ed25519 = 0`, `secp256r1 = 1`, `secp384r1 = 2`).
All token operations take a `SignatureSuite m` (`keygen`, `publicFromSk`, `sign`, `verify`, `sha256`).
For ECDSA, `verify` must accept both low-`s` and high-`s` signatures per `SPECIFICATIONS.md`.

In `BiscuitProofs/Crypto/ChainSecurity.lean`, each algorithm instance maps to `VCVio`'s `SignatureAlg` to state EUF-CMA (`unforgeableAdvantage`), SUF-CMA (`strongUnforgeableAdvantage`), and `SameMessageBinding` (capturing ECDSA malleability vs. Ed25519). `DeterministicSuite` (`BiscuitProofs/Crypto/VerifySpec.lean`) models `publicOfSk` as a partial function (`Algorithm → ByteArray → Option ByteArray`) with `keygen_pk`, `public_pk_len`, `verify_pk_len`, and `verify_sig_valid` invariants.

### Signed Payloads (`Biscuit/Crypto/Payload.lean`)
- **v1 block (authority, `i = 0`):**
  `\0BLOCK\0 ‖ \0VERSION\0 ‖ le32(1) ‖ \0PAYLOAD\0 ‖ data_0 ‖ \0ALGORITHM\0 ‖ le32(alg_1) ‖ \0NEXTKEY\0 ‖ pk_1`
- **v1 block (attenuation, `i = n+1`):**
  same prefix + `\0PREVSIG\0 ‖ sig_n` + (optional `\0EXTERNALSIG\0 ‖ ext_sig`)
- **v1 external signature:**
  `\0EXTERNAL\0 ‖ \0VERSION\0 ‖ le32(1) ‖ \0PAYLOAD\0 ‖ data_{n+1} ‖ \0PREVSIG\0 ‖ sig_n`
- **v0 block (legacy):**
  `data_i ‖ le32(alg_{i+1}) ‖ pk_{i+1}` (with `prev_sig` omitted; legacy third-party blocks require v1)
- **Sealing:**
  `data_n ‖ le32(alg_{n+1}) ‖ pk_{n+1} ‖ sig_n`

## Format & Symbol Tables (`Biscuit/Format/`)

- **`Protobuf/{Wire,Token,Datalog,Block}.lean`**: Proto2 binary encoder/decoder for all messages in `spec/schema.proto`. `SignedBlock.block` is kept as raw `ByteArray` so signatures are verified over the exact wire bytes before Datalog decoding. `Origin` encoding provides `Origin.fitsUInt32`, `encodeOriginChecked` (returning `DecodeError.invalidOrigin` on `id ≥ 2^32`), and overflow-safe `encodeOrigin` (emitting the `2^32` sentinel varint on `id ≥ 2^32` so `decodeOrigin` rejects it with `DecodeError.malformedVarint` instead of truncating to `.block 0`).
- **`SymbolTable.lean`**: Spec default symbols occupy indices `0..1023`; block-defined symbols start at `1024`. Third-party blocks use isolated local symbol tables.

## Datalog v3.3 & Authorizer (`Biscuit/Datalog/`, `Biscuit/Authorizer.lean`)

- **`Ast.lean`**: `Term` (`variable`, `integer`, `string`, `date`, `bytes`, `bool`, `set`, `null`, `array`, `map`), `Predicate`, `Fact`, `Rule`, `Check` (`one`/`all`/`reject`), `Policy` (`allow`/`deny`), `Scope` (`authority`/`previous`/`publicKey`), `Origin`, `RunLimits`.
- **`Expr.lean`**: Stack evaluator for all 5 unary ops, 30 binary ops (checked `Int64` arithmetic, heterogeneous equality, lazy boolean ops, `all`/`any`/`get`/`tryOr`, `regex` via `pandaman64/lean-regex`), and `OpClosure`.
- **`World.lean`**: Origin-tagged fixed-point rule closure bounded by `RunLimits` (`maxFacts`, `maxIterations`, `maxSteps`, `maxTimeMs`). Derived facts carry `Origin(head) = ⋃ Origin(premises) ∪ {rule_block}`. The pure `World` evaluator enforces deterministic fact/iteration/step budgets for proofs; the `World.*IO` entry points (`runRulesIO`, `evalCheckIO`, `evalChecksIO`, `evalPoliciesIO`, `queryIO`) additionally enforce wall-clock `RunLimits.maxTimeMs` via `IO.monoNanosNow` (`RunError.timeout`).
- **`Authorizer.lean`**: Pipeline:
  1. Verify signature chain (including rejecting external signatures on block 0), external signatures, and tail `Proof` (`nextSecret` or `finalSignature`).
  2. Decode blocks, validate block versions against used v3–v6 features, and validate symbol tables & ASTs.
  3. Run origin-scoped fixed-point closure.
  4. Evaluate all checks (`one`, `all`, `reject`) under their resolved scopes.
  5. Evaluate sequential `allow`/`deny` policies (default deny).

  Token builders (`createToken`, `attenuateToken`, `createThirdPartyBlock`) take `version : Option UInt32 := none`, defaulting to `minVersionForBlock` (minimal v3–v6 version for the block's features), and guard block counts with `< UInt32.size`. `Authorizer.{run,evaluate,authorize,query,queryCode}IO` and `Biscuit.authorize{WithState,}IO` execute via `World.*IO` to enforce `maxTimeMs` and populate `Authorizer.executionTime`. `Authorizer.fromSnapshot` checks `w.blocks.size < UInt32.size`, validates `GeneratedFacts.origins` (non-empty and each `.block k < w.blocks.size`), and sets `worldConverged` for rule-free snapshots containing all base facts within `maxFacts`.

## Verification Targets (`BiscuitProofs/`)

1. **`Crypto/` (`VerifySpec`, `PayloadInjectivity`, `SingleBlockSecurity`, `MultiBlockSecurity`, `ChainSecurity`)**:
   - Verification specs & invariants (`VerifySpec.lean`): `DeterministicSuite.verify_sig_valid`, `ChainValid.authority_nextKey_size`, `ChainValid.nextKey_size`, and `ChainValid.signature_valid`.
   - Chain unforgeability (block-payload forgery, sealed truncation, and unsealed `.nextSecret` truncation): $\text{Adv}_{\text{Forge}}(\mathcal{A}) \le (L+1)\cdot \text{Adv}_{\text{EUF-CMA}}(\mathcal{B}(\mathcal{A}))$.
   - Attenuation non-stripping (removing or replacing block $i \ge 1$ reduces to EUF-CMA under $pk_{i-1}$).
   - Third-party non-transplantability (replaying an `ExternalSignature` onto another lineage reduces to EUF-CMA via `\0PREVSIG\0`), including one-sided `third_party_non_transplantable_one_sided` (`SingleBlockSecurity.lean`) without delimiter-freeness on adversarial block bytes.
   - Seal immutability (extending a sealed token reduces to EUF-CMA under $pk_n$).
   - Payload injectivity & signature prefix-freeness (`PayloadInjectivity.lean`): v0/v1/external/seal domain separation, unconditional block-0 `blockPayloadV1_auth_injective` (eliminating `hnoAlg`), `validateSignature_no_proper_prefix`, one-sided `blockPayloadV1_injective_att_noExt` (removing `NoSublist` on signatures and adversarial blocks), one-sided `externalPayloadV1_injective_one_sided`, and computable sublist equivalence `hasSublistBool_eq_false_iff`.
   - Prefix extraction & adaptive multi-token minting oracles (`MultiBlockSecurity.lean`):
     - `chain_no_forge_extracts_prefix` (inductive `(L + 1)`-block extraction of `(block, nextKey, externalSignature = none)` without `NoSublist` on signatures or adversarial blocks) and `findFirstUnqueriedExtBlock_spec`.
     - Model 1 (unbounded adaptive root minting + guarded third-party oracle): `adaptive_root_mint_bound` (`1×`), `adaptive_root_mint_and_tp_bound` (`1× + 1×`), and `adaptive_root_mint_and_tp_unforgeable` (`1× + 1×`).
     - Model 2 (`Q`-query adaptive `(L + 1)`-block chain minting with exposed `.nextSecret` tail keys + guarded third-party oracle): `adaptive_multiblock_mint_bound` (`(1 + Q * L)×`), `adaptive_multiblock_mint_and_tp_bound` (`(1 + Q * L)× + 1×`), and `adaptive_multiblock_mint_and_tp_unforgeable` (`(1 + Q * L)× + 1×`).
2. **`Format/` (`WirePrimitives`, `MessageRoundtrip`, `SymbolTableSoundness`, `CodecSoundness`)**:
   - Proto2 scalar/tag/bytes round-trip, token/wire wrapper message round-trip (`PublicKey`, `ExternalSignature`, `Proof`, `SignedBlock`, `RawToken`, `Scope`, `MapKey`, `OpUnary`, `OpBinary`, `ThirdPartyBlockContents`), `Origin` round-trip and overflow-rejection soundness in `MessageRoundtrip` (`origin_roundtrip`, `decodeOrigin_encodeOrigin_overflow` returning `DecodeError.malformedVarint`, `decodeOrigin_encodeOrigin_eq`), `decodeBlock` self-delimitation (`decodeBlock_first_byte_ne_zero`, `decodeBlock_not_append_zero`), and third-party symbol-table isolation.
3. **`Datalog/` (`Common`, `ExprSoundness`, `WorldIsolation`, `Monotonicity`, `SymbolInvariance`)**:
   - Expression determinism/termination/step-monotonicity, fixed-point provenance soundness, fact non-escalation (block $k \ge 1$ cannot derive facts with `Origin ⊆ {0, Authorizer}`), multi-block attenuation monotonicity, and `SymbolTable` append-only invariance (`authorizesScoped_symbolTable_eq`).
   - `(L + 1)`-block prefix isolation, monotonicity, and full scope invariance:
     - `Common.lean`: `prefixSlice`, `IsPrefixOrigin`, `IsPrefixTrusted`, `IsPrefixScoped`.
     - `WorldIsolation.lean`: `runSingleRule_prefix_shift`.
     - `Monotonicity.lean`: `fact_non_escalation_prefix`, `runRules_prefix_scope_isolation`, `attenuation_monotonicity_prefix`.
     - `SymbolInvariance.lean`: `SymbolTableExtendsFull`, `ScopePkOk`, `ScopeNoSuffixMatch`, `ExtKeysExtendsPrefix`, `resolveTrustedOrigins_isPrefixScoped`, `resolveTrustedOrigins_prefix_eq`, `authorizesScoped_prefix_symbolTable_eq`.
4. **`EndToEnd.lean`**:
   - Composes raw-byte `Biscuit.parseToken → Authorizer.addToken → Authorizer.authorize` end-to-end across raw-byte chain unforgeability, seal immutability, third-party binding, attenuation non-stripping, and `biscuit_end_to_end_attenuation_monotonicity`.
   - The original single-block `biscuit_end_to_end_authorization_unforgeable` (`1×`, `AuthorizerAuthorityScoped`) is preserved intact.
   - Tier 2 unified end-to-end theorems (using `AuthorizerResolved` with `AuthorizerNoPublicKeyScopes` / `AuthorizerPublicKeyScopesIn`):
     - `biscuit_prefix_end_to_end_authorization_unforgeable`: `(L + 1)×`, unconditional `rawBytesAuthEscalationWin`, arbitrary `.authority`/`.previous` scopes across `auth0` and blocks `0..L`.
     - `biscuit_adaptive_root_mint_end_to_end_unforgeable`: `1× + 1×`, `noQueriedSuffixExt 0`, arbitrary `.authority`/`.previous`/`.publicKey {extPk}` scopes.
     - `biscuit_adaptive_root_mint_no_tp_end_to_end_unforgeable`: tight unbounded `1×`, unconditional `rawBytesAuthEscalationWin`, arbitrary `.authority`/`.previous` scopes.
     - `biscuit_unified_multiblock_oracle_end_to_end_unforgeable`: `(1 + Q * L)× + 1×`, `noQueriedSuffixExt L`, `Q`-query adaptive `(L + 1)`-block chain minting with exposed `.nextSecret` tail keys + guarded third-party oracle, arbitrary `.authority`/`.previous`/`.publicKey {extPk}` scopes.
     - `biscuit_adaptive_multiblock_no_tp_end_to_end_unforgeable`: `(1 + Q * L)×`, unconditional `rawBytesAuthEscalationWin`, arbitrary `.authority`/`.previous` scopes.

## Formal Verification Status & Gaps

### Verification Snapshot
- **Build (`--wfail`)**: `Biscuit`, `BiscuitExtern`, `BiscuitProofs`, `biscuit_conformance`, `biscuit_interop` build cleanly with 0 errors and 0 warnings (6,173 jobs).
- **Conformance**: `41/41` official `samples.json` testcases (`54/54` validations) + lifecycle smoke test passing.
- **Interop (`biscuit-cli`)**: `6/6` bidirectional and regression suites passing.
- **Axiom Audit (`Lean.collectAxioms`)**: `447/447` public `BiscuitProofs.*` namespace theorems, `597/597` public theorems in `BiscuitProofs` modules (14 modules with declarations; `ChainSecurity.lean` is a pure re-export), `692/692` public theorems in `Biscuit` modules, and `1289/1289` combined (`3001/3001` including private theorems) depend solely on `[propext, Classical.choice, Quot.sound]`; zero `sorry`/`admit`/`axiom` occurrences in `BiscuitProofs/`.

### Resolved Gaps (Tier 2)
- **Single-token exposure**: resolved by Model 1 (unbounded adaptive root minting) and Model 2 (`Q`-query adaptive `(L + 1)`-block chain minting with exposed `.nextSecret` tail keys).
- **`(L + 1)`-block non-stripping composition**: resolved by `chain_no_forge_extracts_prefix`, `attenuation_monotonicity_prefix`, and `authorizesScoped_prefix_symbolTable_eq` (with no `\0ALGORITHM` restriction on block `0` and no `NoSublist` hypothesis on adversarial blocks or signatures).
- **`hscoped` (`AuthorizerAuthorityScoped`)**: replaced in Tier 2 theorems by `AuthorizerResolved` + `AuthorizerNoPublicKeyScopes` (or `AuthorizerPublicKeyScopesIn`), permitting arbitrary `.authority`/`.previous` scopes (and `.publicKey {extPk}` scopes in third-party oracle theorems).

### Remaining Scope Limits & Gaps
- **Honest attenuation block delimiter-freeness**: `hnoAlg` requires `NoSublist (tagPrefixList "ALGORITHM")` on honest attenuation blocks `1..L` (decidably checkable via `hasSublistBool`).
- **Admitted third-party oracle queries**: `hadm3P` requires `NoSublist (tagPrefixList "PREVSIG")` and valid Protobuf block decoding on honest admitted 3P oracle inputs.
- **Explicitly co-signed 3P suffix blocks**: `biscuit_adaptive_root_mint_end_to_end_unforgeable` and `biscuit_unified_multiblock_oracle_end_to_end_unforgeable` include `noQueriedSuffixExt 0` / `noQueriedSuffixExt L` to distinguish unauthorized escalation from tokens carrying a legally queried `extPk` signature on a suffix block; the no-3P theorems remain unconditional over `rawBytesAuthEscalationWin`.
- **Single-algorithm chains**: Tier 2 composed end-to-end theorems fix a single `alg` across first-party blocks (and `extAlg` for the third-party key); mixed-algorithm chains and legacy v0 blocks are not covered by the composed E2E theorems.
- **Partial codec round-trip coverage**: `Format/` verifies core wire/wrapper/origin round-trips and `decodeBlock` self-delimitation, but not full round-trip completeness across every Datalog AST message variant.
- **Unverified API surfaces**: `BiscuitExtern` C FFI (`libsodium`/`OpenSSL`), `World.*IO` / `Authorizer.*IO` wall-clock timeout wrappers (`IO.monoNanosNow`), `Authorizer.fromSnapshot`, `lasp` parser internals, and `pandaman64/lean-regex`.
- **TCB**: Lean 4 kernel/compiler, `VCVio`/`Mathlib` definitions, `libsodium`, `OpenSSL`, C FFI glue, and OS/runtime.
