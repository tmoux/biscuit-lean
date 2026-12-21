# Architecture

`biscuit-lean` implements and verifies the Eclipse Biscuit v3.x specification ([spec/schema.proto](../spec/schema.proto)).

## Libraries

| Library | Contents | Dependencies |
| :--- | :--- | :--- |
| **`Biscuit`** | Wire codec, payload framing, signature chain, symbol tables, Datalog v3.3 engine, `Authorizer`. | Lean `Init`/`Std`, `Regex` |
| **`BiscuitProofs`** | Signature-chain reductions, codec round-trip/injectivity, Datalog monotonicity, end-to-end theorem. | `Biscuit`, `VCVio`, `PolyFun`, `Mathlib` |
| **`BiscuitExtern`** | Native FFI bindings (`libsodium` Ed25519, `OpenSSL` ECDSA P-256/P-384 & SHA-256). | `Biscuit` |

`Biscuit` and `BiscuitProofs` do not import `BiscuitExtern`.

## Module Dependency Graph

```text
BiscuitProofs/EndToEnd.lean                 Tests/Conformance.lean
  ▲                                           ▲
  ├── BiscuitProofs/Crypto/ChainSecurity      ├── Biscuit/Authorizer.lean
  ├── BiscuitProofs/Format/CodecSoundness     │     ├── Biscuit/Crypto/Chain.lean
  └── BiscuitProofs/Datalog/Monotonicity      │     │     ├── Biscuit/Crypto/Payload.lean
                                              │     │     └── Biscuit/Crypto/Interface.lean ◄─ BiscuitExtern/*
                                              │     ├── Biscuit/Format/Protobuf.lean
                                              │     ├── Biscuit/Format/SymbolTable.lean
                                              │     └── Biscuit/Datalog/World.lean
                                              │           ├── Biscuit/Datalog/Ast.lean
                                              │           ├── Biscuit/Datalog/Expr.lean (Regex)
                                              │           └── Biscuit/Datalog/Parser.lean
```

## Cryptography (`Biscuit/Crypto/`)

### Algorithms & `SignatureSuite`
Blocks in a single token may mix algorithms (`Algorithm.ed25519 = 0`, `secp256r1 = 1`, `secp384r1 = 2`).
All token operations take a `SignatureSuite m` (`keygen`, `publicFromSk`, `sign`, `verify`, `sha256`).
For ECDSA, `verify` must accept both low-`s` and high-`s` signatures per `SPECIFICATIONS.md`.

In `BiscuitProofs/Crypto/ChainSecurity.lean`, each algorithm instance maps to `VCVio`'s `SignatureAlg` to state EUF-CMA (`unforgeableAdvantage`), SUF-CMA (`strongUnforgeableAdvantage`), and `SameMessageBinding` (capturing ECDSA malleability vs. Ed25519).

### Signed Payloads (`Biscuit/Crypto/Payload.lean`)
- **v1 block (authority, `i = 0`):**
  `\0BLOCK\0 ‖ \0VERSION\0 ‖ le32(1) ‖ \0PAYLOAD\0 ‖ data_0 ‖ \0ALGORITHM\0 ‖ le32(alg_1) ‖ \0NEXTKEY\0 ‖ pk_1`
- **v1 block (attenuation, `i = n+1`):**
  same prefix + `\0PREVSIG\0 ‖ sig_n` + (optional `\0EXTERNALSIG\0 ‖ ext_sig`)
- **v1 external signature:**
  `\0EXTERNAL\0 ‖ \0VERSION\0 ‖ le32(1) ‖ \0PAYLOAD\0 ‖ data_{n+1} ‖ \0PREVSIG\0 ‖ sig_n`
- **v0 block (legacy):**
  `data_i ‖ (ext_sig_i?) ‖ pk_{i+1} ‖ le32(alg_{i+1})`
- **Sealing:**
  `data_n ‖ le32(alg_{n+1}) ‖ pk_{n+1} ‖ sig_n`

## Format & Symbol Tables (`Biscuit/Format/`)

- **`Protobuf.lean`**: Proto2 binary encoder/decoder for all messages in `spec/schema.proto`. `SignedBlock.block` is kept as raw `ByteArray` so signatures are verified over the exact wire bytes before Datalog decoding.
- **`SymbolTable.lean`**: Spec default symbols occupy indices `0..1023`; block-defined symbols start at `1024`. Third-party blocks use isolated local symbol tables.

## Datalog v3.3 & Authorizer (`Biscuit/Datalog/`, `Biscuit/Authorizer.lean`)

- **`Ast.lean`**: `Term` (`variable`, `integer`, `string`, `date`, `bytes`, `bool`, `set`, `null`, `array`, `map`), `Predicate`, `Fact`, `Rule`, `Check` (`one`/`all`/`reject`), `Policy` (`allow`/`deny`), `Scope` (`authority`/`previous`/`publicKey`), `Origin`, `RunLimits`.
- **`Expr.lean`**: Stack evaluator for all 5 unary ops, 30 binary ops (checked `Int64` arithmetic, heterogeneous equality, lazy boolean ops, `all`/`any`/`get`/`tryOr`, `regex` via `pandaman64/lean-regex`), and `OpClosure`.
- **`World.lean`**: Origin-tagged fixed-point rule closure bounded by `RunLimits` (`maxFacts`, `maxIterations`, `maxTimeMs`, `maxSteps`). Derived facts carry `Origin(head) = ⋃ Origin(premises) ∪ {rule_block}`.
- **`Authorizer.lean`**: Pipeline:
  1. Verify signature chain, external signatures, and tail `Proof` (`nextSecret` or `finalSignature`).
  2. Decode blocks and symbol tables.
  3. Run origin-scoped fixed-point closure.
  4. Evaluate all checks (`one`, `all`, `reject`) under their resolved scopes.
  5. Evaluate sequential `allow`/`deny` policies (default deny).

## Verification Targets (`BiscuitProofs/`)

1. **`Crypto/ChainSecurity.lean`**:
   - Chain unforgeability: $\text{Adv}_{\text{Forge}}(\mathcal{A}) \le (L+1)\cdot \text{Adv}_{\text{EUF-CMA}}(\mathcal{B}(\mathcal{A}))$.
   - Attenuation non-stripping (removing block $i \ge 1$ reduces to EUF-CMA under $pk_{i-1}$).
   - Third-party non-transplantability (replaying an `ExternalSignature` onto another lineage reduces to EUF-CMA via `\0PREVSIG\0`).
   - Seal immutability (extending a sealed token reduces to EUF-CMA under $pk_n$).
2. **`Format/CodecSoundness.lean`**:
   - Protobuf round-trip (`decode (encode x) = .ok x`), v1 payload domain-separation injectivity, and 3rd-party symbol-table isolation.
3. **`Datalog/Monotonicity.lean`**:
   - Expression determinism/termination, fixed-point termination/provenance soundness, fact non-escalation (block $k \ge 1$ cannot derive facts with `Origin ⊆ {0, Authorizer}`), and attenuation monotonicity (`authorize auth (T ++ [B]) = .allow _ → ∃ i, authorize auth T = .allow i`).
4. **`EndToEnd.lean`**:
   - Composes (1)–(3) over raw serialized bytes accepted by `Authorizer`.
