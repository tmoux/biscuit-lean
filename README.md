# `biscuit-lean`

Lean 4 implementation and formal verification of [Eclipse Biscuit](https://github.com/eclipse-biscuit/biscuit) (v3.x).

## Structure

- **`Biscuit`** — Protobuf codec ([spec/schema.proto](spec/schema.proto)), v0/v1 signature payload framing, signature chain & sealing, third-party blocks, symbol tables, Datalog v3.3 AST/VM/fixed-point engine/parser, and `Authorizer`.
- **`BiscuitProofs`** — Security reductions (`VCVio`), codec soundness, and Datalog monotonicity proofs.
- **`BiscuitExtern`** — C FFI bindings to `libsodium` (Ed25519) and `OpenSSL` (ECDSA `secp256r1`/`secp384r1`, SHA-256).
- **`Tests/Conformance.lean`** — Runner for Eclipse Biscuit's `samples.json` conformance suite.

## Docs

- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md)
- [docs/IMPLEMENTATION_PLAN.md](docs/IMPLEMENTATION_PLAN.md)

## Build

```bash
nix develop
lake update
lake exe cache get
lake build Biscuit
```
