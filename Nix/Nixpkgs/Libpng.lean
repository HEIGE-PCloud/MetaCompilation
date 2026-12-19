module

public import Nixpkgs.Package

open Nix
namespace Nixpkgs

@[expose] public def libpng (tools : StdEnv) (zlib : Output) : Plan Output := do
  let version := "1.6.59"
  let archive := s!"libpng-{version}.tar.xz"
  let src ← fetchurl archive s!"https://downloads.sourceforge.net/libpng/{archive}"
    ⟨.sha256, "2A3So4o3+APLm2rHsUvW503cO2VHgKg4C9+TUj/bQ4k=", by decide⟩
  tools.mkDerivation {
    pname := "libpng"
    version
    src
    buildInputs := [zlib]
    env := [("doCheck", "1")]
  }

end Nixpkgs
