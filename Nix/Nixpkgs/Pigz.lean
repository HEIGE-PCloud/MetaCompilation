module

public import Nixpkgs.Package

open Nix
namespace Nixpkgs

/-- The caller selects the zlib implementation and output. -/
@[expose] public def pigz (tools : StdEnv) (zlib : Output) : Plan Output := do
  let version := "2.8"
  let archive := s!"pigz-{version}.tar.gz"
  let src ← fetchurl archive s!"https://distfiles.macports.org/pigz/{archive}"
    ⟨.sha256, "64crTw4fDr5Zyfe9jFBsQgSJO6aoSS3jHfQW8NUXD9A=", by decide⟩
  tools.mkDerivation {
    pname := "pigz"
    version
    src
    buildInputs := [zlib]
    env := [
      ("makeFlags", "CC=cc"),
      ("doCheck", "1"),
      ("checkPhase", r#"runHook preCheck
        ./pigz -c pigz.c | ./pigz -dc | cmp pigz.c -
        runHook postCheck"#),
      ("installPhase", r#"runHook preInstall
        install -Dm755 pigz "$out/bin/pigz"
        ln -s pigz "$out/bin/unpigz"
        install -Dm644 pigz.1 "$out/share/man/man1/pigz.1"
        ln -s pigz.1 "$out/share/man/man1/unpigz.1"
        runHook postInstall"#)
    ]
  }

end Nixpkgs
