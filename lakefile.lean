import Lake
open Lake DSL

package «biscuit» where
  version := v!"0.1.0"
  moreLinkArgs := #["-lsodium", "-lcrypto"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require VCVio from git
  "https://github.com/Verified-zkEVM/VCVio" @ "f245a817ec6f5b1ad38ac024786bdaedcb8cdfac"

require Regex from git
  "https://github.com/pandaman64/lean-regex" @ "7527bc804ca12c9d8ec466518ba76c7ab41afd36" / "regex"

require lasp from git
  "https://github.com/tmoux/lasp" @ "3bad58ab63c36548e0e11e52b0aac0b111508850"

@[default_target]
lean_lib «Biscuit»

lean_lib «BiscuitProofs»

target biscuit_crypto_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "biscuit_crypto_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "biscuit_crypto_ffi.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-Wall", "-Wextra"]
  buildO oFile srcJob weakArgs traceArgs "cc"

extern_lib libbiscuit_crypto pkg := do
  let ffiO ← biscuit_crypto_ffi.o.fetch
  let name := nameToStaticLib "biscuit_crypto"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

lean_lib «BiscuitExtern» where
  precompileModules := true

lean_exe «biscuit_conformance» where
  root := `Tests.Conformance

lean_exe «biscuit_interop» where
  root := `Tests.Interop
