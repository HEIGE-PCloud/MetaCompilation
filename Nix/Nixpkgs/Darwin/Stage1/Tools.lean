module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1

private def Archive.m4 : Archive := ⟨"m4-1.4.21.tar.bz2",
  ["mirror://gnu/m4/m4-1.4.21.tar.bz2"],
  ⟨.sha256, "3Eh+EdLwyeAVVbsa8mvk6umD7I8HJnRlBbQycYbrIfw=", by decide⟩⟩

private def Archive.pkgconf : Archive := ⟨"pkgconf-3.0.10.tar.gz",
  ["https://github.com/pkgconf/pkgconf/archive/refs/tags/pkgconf-3.0.10.tar.gz"],
  ⟨.sha256, "EYGKJfJzATLzslisi+ToL4O52wOhqZpsKc0BuU/J0xA=", by decide⟩⟩

private def Archive.sed : Archive := ⟨"sed-4.10.tar.xz",
  ["mirror://gnu/sed/sed-4.10.tar.xz"],
  ⟨.sha256, "uOchgrLslqNXTimYxHt6qmTMIM4ADY6awxPMB87PKMc=", by decide⟩⟩

private def Archive.file : Archive := ⟨"file-5.48.tar.gz",
  ["https://astron.com/pub/file/file-5.48.tar.gz",
   "https://distfiles.macports.org/file/file-5.48.tar.gz"],
  ⟨.sha256, "7RRlaIOyOjZLQFfAVZXZMlLam8Rz0wEGUZUZ0NoUEoM=", by decide⟩⟩

namespace Context
public section

def gnum4 (c : Context) : Plan Output := do
  c.build "gnum4" "1.4.21" (← Archive.m4.fetch c.fetchEnv) (hardening "format" ++ [
    ("configureFlags", .array [.str (nix!"--with-syscmd-shell={shell c.boot.tools}")]),
    ("postPatch", patchUname)]) (env := mainProgram "m4")

def pkgconf (c : Context) : Plan Output := do
  c.build "pkgconf-lite" "3.0.10" (← Archive.pkgconf.fetch c.fetchEnv) [
    ("makeFlags", strings ["SYSTEM_LIBDIR=/no-system-libdir", "SYSTEM_INCLUDEDIR=/no-system-includedir",
      "PKG_DEFAULT_PATH=/no-pkg-default-path"]), ("makefile", .str "Makefile.lite"),
    ("installPhase", .str (include_str "../phases/pkgconf-install-phase.sh"))] (env := mainProgram "pkgconf")

def gnused (c : Context) (update perl : Output) : Plan Output := do
  c.build "gnused" "4.10" (← Archive.sed.fetch c.fetchEnv) [
    ("nativeBuildInputs", paths [update, perl]), ("preConfigure", .str "patchShebangs ./build-aux/help2man")]
    ["out", "info"] (mainProgram "sed") (parallel := false)

def file (c : Context) (update versionCheck z : Output) : Plan Output := do
  c.build "file" "5.48" (← Archive.file.fetch c.fetchEnv) [
    ("buildInputs", .array [.str (z.ref "dev")]), ("doCheck", flag true), ("doInstallCheck", flag true),
    ("makeFlags", strings []), ("nativeBuildInputs", paths [update, versionCheck]),
    ("postPatch", .str (include_str "../phases/file-post-patch.sh"))]
    ["out", "dev", "man"] (mainProgram "file")

end
end Context
end Nixpkgs.Darwin.Stage1
