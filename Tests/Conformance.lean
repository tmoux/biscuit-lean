import Biscuit
import BiscuitExtern

/-! Runner for Eclipse Biscuit's `samples/current/samples.json` conformance suite. -/

def main : IO Unit := do
  IO.println "=== biscuit-lean conformance harness ==="
  IO.println s!"  Ed25519 backend : {BiscuitExtern.Sodium.backendName}"
  IO.println s!"  ECDSA backend   : {BiscuitExtern.OpenSSL.backendName}"
  IO.println "  Status          : Project scaffold initialized (Phase 0). Ready for Phase 1."
