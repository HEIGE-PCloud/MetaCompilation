module

public import Nixpkgs.Package
public import Nixpkgs.Interop
public import Nixpkgs.Hello
public import Nixpkgs.Compression
public import Nixpkgs.Graph

namespace Nixpkgs

/-- Default package wiring. Node lookup is independent of recipe execution. -/
@[expose] public def packages (tools : StdEnv) : Graph
  | "hello" => some (.leaf fun _ => hello tools)
  | "zlib" => some (.leaf fun _ => zlib tools)
  | "pigz" => some (.one "zlib" (pigz tools))
  | "libpng" => some (.one "zlib" (libpng tools))
  | "optipng" => some (.two "zlib" "libpng" (optipng tools))
  | _ => none

end Nixpkgs
