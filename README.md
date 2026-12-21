# `biscuit-lean`

Lean 4 implementation and formal verification of [Eclipse Biscuit](https://github.com/eclipse-biscuit/biscuit) (v3.x).

## Structure

- **`Biscuit`** — Proto2 codec ([spec/schema.proto](spec/schema.proto)), v0/v1/external/sealing payload framing, signature chain & revocation IDs, symbol tables, Datalog v3.3 AST/VM (`Regex`), `lasp`-backed lexer & LL(1) parser, and `Authorizer` (with snapshots & policies).
- **`BiscuitProofs`** — Formal proofs: `CodecSoundness`, `PayloadInjectivity`, `ChainSecurity` (`VCVio` EUF-CMA/SUF-CMA reductions), `Monotonicity` (origin provenance, fact non-escalation, attenuation monotonicity), and `EndToEnd`.
- **`BiscuitExtern`** — C FFI bindings to `libsodium` (Ed25519) and `OpenSSL` (ECDSA `secp256r1`/`secp384r1`, SHA-256).
- **`Tests/Conformance.lean`** (`biscuit_conformance`) — Runner for Eclipse Biscuit's official `samples.json` suite.
- **`Tests/Interop.lean`** (`biscuit_interop`) — Bidirectional interoperability suite against Rust `biscuit-cli` plus downstream library E2E tests.

## Docs

- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md)
- [docs/IMPLEMENTATION_PLAN.md](docs/IMPLEMENTATION_PLAN.md)

## Setup & Build

Enter the Nix development shell (provides Lean `4.36.0` linked into `elan`, `libsodium`, and `openssl`):

```bash
nix develop
```

Fetch dependencies and prebuilt Mathlib `.olean` cache (needed only when building `BiscuitProofs`):

```bash
lake update
lake exe cache get
```

Build targets:

```bash
# Core Biscuit library
lake build Biscuit

# Native Ed25519 / ECDSA FFI backend
lake build BiscuitExtern

# Full formal verification suite (VCVio + Mathlib)
lake build BiscuitProofs

# Test executables
lake build biscuit_conformance biscuit_interop
```

## Running Tests

### Official Eclipse Biscuit Conformance Suite (`samples.json`)

Clone or fetch `samples/current` from [`eclipse-biscuit/biscuit`](https://github.com/eclipse-biscuit/biscuit) and pass its path:

```bash
./.lake/build/bin/biscuit_conformance /path/to/biscuit/samples/current
```

### Bidirectional Interoperability (`biscuit-lean` ↔ Rust `biscuit-cli`)

Requires [`biscuit-cli`](https://github.com/eclipse-biscuit/biscuit-cli) (`biscuit` on `PATH` or passed explicitly):

```bash
./.lake/build/bin/biscuit_interop $(which biscuit)
```

## Using as a Library

Add to your `lakefile.lean`:

```lean
require biscuit from git "https://github.com/<owner>/biscuit-lean" -- or local path "../biscuit-lean"
```

Link `libsodium` and `OpenSSL` in your package (`moreLinkArgs := #["-lsodium", "-lcrypto"]`), then import `Biscuit` and `BiscuitExtern`:

```lean
import Biscuit
import BiscuitExtern

def example : IO Unit := do
  let .ok rootKp ← BiscuitExtern.suite.keygen .ed25519 | return
  let .ok tok ← Biscuit.createToken BiscuitExtern.suite rootKp.secretKey
      "user(\"alice\"); right(\"/file.txt\", \"read\");" | return
  let .ok tok ← Biscuit.attenuateToken BiscuitExtern.suite tok
      "check if operation(\"read\");" | return
  let decision := Biscuit.authorize BiscuitExtern.suite rootKp.publicKey tok.toBytes
      "resource(\"/file.txt\"); operation(\"read\"); allow if resource($r), operation($op), right($r, $op);"
  IO.println (repr decision)
```
