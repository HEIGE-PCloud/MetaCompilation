module

public import Nixpkgs.Pigz
public import Nixpkgs.Libpng
public import Nixpkgs.Optipng
public import Nixpkgs.Zlib

@[expose] public section

open Nix
namespace Nixpkgs

/-- The zlib choice is shared. The libpng choice stays open until a caller
selects OptiPNG, so replacing the libpng plan also reaches its consumer. -/
structure Compression where
  pigz : Plan Output
  libpng : Plan Output
  mkOptipng : Output → Plan Output

def compression (tools : StdEnv) (lib : Output) : Compression where
  pigz := pigz tools lib
  libpng := libpng tools lib
  mkOptipng := optipng tools lib

namespace Compression

def optipng (pkgs : Compression) : Plan Output :=
  pkgs.libpng >>= pkgs.mkOptipng

/-- Use the default zlib once for any selection of packages. -/
def withZlib (tools : StdEnv) (select : Compression → Plan α) : Plan α := do
  let lib ← zlib tools
  select (compression tools lib)

theorem optipng_update_pigz (pkgs : Compression) (other : Plan Output) :
    ({ pkgs with pigz := other } : Compression).optipng = pkgs.optipng := rfl

theorem optipng_import_libpng (pkgs : Compression) (png : Output) :
    ({ pkgs with libpng := pure png } : Compression).optipng = pkgs.mkOptipng png := rfl

end Compression
end Nixpkgs
