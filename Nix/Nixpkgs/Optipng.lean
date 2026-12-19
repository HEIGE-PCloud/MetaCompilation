module

public import Nixpkgs.Package

open Nix
namespace Nixpkgs

/-- Use the supplied libraries in place of the copies bundled with OptiPNG. -/
@[expose] public def optipng (tools : StdEnv) (zlib libpng : Output) : Plan Output := do
  let version := "7.9.1"
  let archive := s!"optipng-{version}.tar.gz"
  let src ← fetchurl archive s!"https://downloads.sourceforge.net/optipng/{archive}"
    ⟨.sha256, "wleb5YwsZtrp1jFU7cs9Qn/vZMsA7Ar/B5ydFW7Ebyk=", by decide⟩
  tools.mkDerivation {
    pname := "optipng"
    version
    src
    buildInputs := [libpng, zlib]
    env := [
      ("dontDisableStatic", "1"),
      ("preConfigure", "export LD=$CC"),
      ("configureFlags", "--with-system-zlib --with-system-libpng")
    ]
  }

end Nixpkgs
