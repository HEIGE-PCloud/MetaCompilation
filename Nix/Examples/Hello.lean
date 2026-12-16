module

public import Nix.Package

open Nix
namespace Nix.Examples

/-- Pin and Darwin link flag from Nixpkgs' GNU Hello 2.12.1 recipe. -/
@[expose] public def hello (tools : StdEnv) : Plan Output := do
  let version := "2.12.1"
  let archive := s!"hello-{version}.tar.gz"
  let src ← fetchurl archive s!"https://ftp.gnu.org/gnu/hello/{archive}"
    ⟨.sha256, "jZkUKv2SV28wsM18tCqNxoCZmLxdYH2Idh9RLibH2yA=", by decide⟩
  tools.mkDerivation {
    pname := "hello"
    version
    src
    env := ("doCheck", "1") ::
      if tools.system.endsWith "-darwin" then [("NIX_LDFLAGS", "-liconv")] else []
  }

end Nix.Examples
