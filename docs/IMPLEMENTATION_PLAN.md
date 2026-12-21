# Implementation Plan

## Phase 0 — Setup *(Done)*
- `flake.nix` (Lean 4.36.0 linked to `elan`, `libsodium`, `openssl`), `lean-toolchain`, `lakefile.lean` (`VCVio`, `Regex`, `lasp`), vendored `spec/schema.proto`, and module skeletons.

## Phase 1 — Wire Codec, Symbol Tables & Crypto FFI
- **`Biscuit/Crypto/Interface.lean`**: Key/signature format validation (32-byte Ed25519; 33/49-byte compressed SEC1 `02`/`03` P-256/P-384).
- **`Biscuit/Format/Protobuf.lean`**: Full Proto2 wire primitives and encoders/decoders for every message in `spec/schema.proto` (including recursion/size limits).
- **`Biscuit/Format/SymbolTable.lean`**: Complete default v2/v3 symbol table and isolated 3rd-party table handling.
- **`BiscuitExtern/{Sodium,OpenSSL}.lean` + `c/biscuit_crypto_ffi.c`**: `libsodium` Ed25519 and `OpenSSL` ECDSA P-256/P-384 + SHA-256 bindings.
- **Checks**: Protobuf round-trip proofs in `CodecSoundness.lean`; RFC 8032 & SEC1 test vectors; parse all `samples/current/*.bc` tokens.

## Phase 2 — Token Chain, Third-Party Blocks & Sealing
- **`Biscuit/Crypto/Payload.lean`**: Finalize v0/v1/external/sealing payload framing.
- **`Biscuit/Crypto/Chain.lean`**: Implement `createAuthority`, `appendBlock`, `createThirdPartyRequest`, `createThirdPartyBlock`, `appendThirdPartyBlock`, `seal`, `revocationIds`, and full `verifyChain` rules (no external sig on authority; v1 sig & Datalog v5+ for 3rd-party blocks).
- **Checks**: v1 payload injectivity & chain completeness proofs; verify signatures on all `samples/current/samples.json` tokens.

## Phase 3 — Datalog v3.3 Engine & Authorizer
- **`Biscuit/Datalog/Ast.lean`**: Well-formedness validation (bound head variables; no variables in facts/sets).
- **`Biscuit/Datalog/Expr.lean`**: Stack VM for all 5 unary ops, 30 binary ops (including `Regex`), and `OpClosure`.
- **`Biscuit/Datalog/World.lean`**: Origin-tagged fixed-point rule closure with `RunLimits` (`maxFacts`, `maxIterations`, `maxTimeMs`, `maxSteps`) and `Scope` resolution.
- **`Biscuit/Datalog/Parser.lean`**: Biscuit Datalog text parser and pretty-printer.
- **`Biscuit/Authorizer.lean`**: `fromToken`, `addFact`/`addRule`/`addCheck`/`addPolicy`, `authorize`, `query`, `toSnapshot`/`fromSnapshot`.
- **Checks**: Pass 100% of `eclipse-biscuit/biscuit` `samples/current/samples.json` via `Tests/Conformance.lean`.

## Phase 4 — Cryptographic Proofs (`BiscuitProofs/Crypto/ChainSecurity.lean`)
- Bridge `SignatureSuite` to `VCVio.SignatureAlg`.
- Prove `chain_euf_cma_unforgeable`, `attenuation_non_stripping`, `third_party_non_transplantable`, and `seal_immutability`.

## Phase 5 — Codec & Datalog Proofs
- **`BiscuitProofs/Format/CodecSoundness.lean`**: Complete Protobuf round-trip, payload non-malleability, and 3rd-party symbol isolation theorems.
- **`BiscuitProofs/Datalog/Monotonicity.lean`**: Expression determinism/termination, fixed-point provenance soundness, fact non-escalation, and attenuation monotonicity.

## Phase 6 — End-to-End Theorem & Hardening
- **`BiscuitProofs/EndToEnd.lean`**: Compose crypto, codec, and Datalog theorems over raw wire bytes.
- Add axiom/import audit script and differential testing against `biscuit-rust`.
