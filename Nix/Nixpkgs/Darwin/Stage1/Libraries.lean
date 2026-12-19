module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1

private def Archive.iconv : Archive := ⟨"libiconv-1.19.tar.gz",
  ["mirror://gnu/libiconv/libiconv-1.19.tar.gz"],
  ⟨.sha256, "iN2WqMBGTsoUT8eRrmDNMc2O54Mh5nOX4l/AlcShmqY=", by decide⟩⟩

private def Archive.gmp : Archive := ⟨"gmp-6.3.0.tar.bz2",
  ["mirror://gnu/gmp/gmp-6.3.0.tar.bz2",
   "ftp://ftp.gmplib.org/pub/gmp-6.3.0/gmp-6.3.0.tar.bz2"],
  ⟨.sha256, "rCghGnz7YJuuLiyNYFjWbI/pZDT3QM9v4uR7AA0cIMs=", by decide⟩⟩

namespace Context
public section

def libiconv (c : Context) (update : Output) : Plan Output := do
  c.build "libiconv" "1.19" (← Archive.iconv.fetch c.fetchEnv) [
    ("configureFlags", strings ["--disable-static", "--enable-shared"]),
    ("hardeningDisable", strings []), ("nativeBuildInputs", paths [update]),
    ("postBuild", .str ""), ("postPatch", .str ""),
    ("setupHooks", sourcePaths [c.src.role, c.files.iconvHook])] (env := mainProgram "iconv")

def gmp (c : Context) (m4 : Output) : Plan Output := do
  c.build "gmp-with-cxx" "6.3.0" (← Archive.gmp.fetch c.fetchEnv) [
    ("configureFlags", strings ["--with-pic", "CFLAGS=-std=c99", "--enable-cxx", "--disable-fat",
      "--build=arm64-apple-darwin", "CPPFLAGS=-fexceptions", "ABI=64"]),
    ("depsBuildBuild", paths [c.host.cc]), ("doCheck", flag true),
    ("dontDisableStatic", flag false), ("nativeBuildInputs", paths [m4])] ["out", "dev", "info"]

end
end Context
end Nixpkgs.Darwin.Stage1
