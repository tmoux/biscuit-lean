{
  description = "Eclipse Biscuit (v3.x) in Lean 4";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};

      # Official Lean 4.36.0 binary (replace with `pkgs.lean4` once nixpkgs bumps from 4.35.0)
      lean4 = pkgs.stdenv.mkDerivation {
        pname = "lean4";
        version = "4.36.0";
        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst";
          hash = "sha256-K3qx7YuS0uar+vQTRII7UQBk28nAJgysc+tJarLepus=";
        };
        nativeBuildInputs = [ pkgs.zstd pkgs.autoPatchelfHook pkgs.makeWrapper ];
        buildInputs = [ pkgs.stdenv.cc.cc.lib pkgs.zlib ];
        dontStrip = true;
        appendRunpaths = [ "$ORIGIN/../lib/lean" ];
        installPhase = ''
          cp bin/leantar $TMPDIR/leantar.orig
          mkdir -p $out && cp -r ./* $out/
          wrapProgram $out/bin/lake  --set-default LEAN_CC "${pkgs.stdenv.cc}/bin/cc" --suffix LIBRARY_PATH : "$out/lib"
          wrapProgram $out/bin/leanc --set-default LEAN_CC "${pkgs.stdenv.cc}/bin/cc" --add-flags "-L$out/lib"
        '';
        postPhases = [ "restoreLeantarPhase" ];
        restoreLeantarPhase = ''
          cp -f $TMPDIR/leantar.orig $out/bin/leantar
        '';
      };
    in {
      devShells.${system}.default = pkgs.mkShell {
        packages = [ lean4 pkgs.elan pkgs.pkg-config pkgs.gcc pkgs.libsodium pkgs.openssl pkgs.biscuit-cli ];
        shellHook = ''
          if [ "$(readlink -f "$HOME/.elan/toolchains/nix-local" 2>/dev/null || true)" != "${lean4}" ]; then
            elan toolchain uninstall nix-local >/dev/null 2>&1 || true
            elan toolchain link nix-local ${lean4}
          fi
          elan override set nix-local >/dev/null 2>&1 || true
        '';
      };
    };
}
