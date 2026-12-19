module

public import Nixpkgs.Package

open Nix
namespace Nixpkgs

/-- Build zlib with its headers and libraries in a single output. -/
@[expose] public def zlib (tools : StdEnv) : Plan Output := do
  let version := "1.4"
  let archive := s!"zlib-{version}.tar.gz"
  let src ← fetchurl archive s!"https://github.com/madler/zlib/releases/download/v{version}/{archive}"
    ⟨.sha256, "At0Vl4NnenScBK290CtVuKK8x+BU9Rt2tUkZmpFq1YQ=", by decide⟩
  tools.mkDerivation {
    pname := "zlib"
    version
    src
    env := ("doCheck", "1") :: ("configureFlags", "--shared") ::
      if tools.system.endsWith "-darwin" then [
        ("postPatch", r#"substituteInPlace configure \
          --replace-fail '/usr/bin/libtool' 'ar' \
          --replace-fail 'AR="libtool"' 'AR="ar"' \
          --replace-fail 'ARFLAGS="-o"' 'ARFLAGS="-r"' "#)
      ] else []
  }

end Nixpkgs
