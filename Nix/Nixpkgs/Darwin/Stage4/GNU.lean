module

public import Nixpkgs.Darwin.Stage4.Environment

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Stage4
public section

def diffutils (c : Context) (files : Files) (update xz core : Output) : Plan Output := do
  let version := "3.12"
  let archive := Archive.gnu "diffutils" version "xz"
    ⟨.sha256, "fIt/n8hgkUH96pzs6FJJ0whiQ5H/Yd7a9Sj8szdyff0=", by decide⟩
  c.build "diffutils" version (← archive.fetch c.fetchEnv) [
    ("patches", sourcePaths files.diff), ("nativeBuildInputs", .array [.str update, .str (xz.ref "bin")]),
    ("buildInputs", inputs [core]), ("postPatch", .str "sed -i 's:gnulib-tests::g' Makefile.in\n"),
    ("configureFlags", .array [.str (nix!"PR_PROGRAM={core}/bin/pr")]), ("doCheck", flag true)]
    ["out", "info"]

def gzip (c : Context) (files : Files) (update bash : Output) : Plan Output := do
  let version := "1.15"
  let archive := Archive.gnu "gzip" version "xz"
    ⟨.sha256, "mqDMeA3sFWuCgoRIM7NCq3ywjCXSzZoYac3Q3zHe/0g=", by decide⟩
  let fixup := r##"sed -i '1{;/#!\/bin\/sh/aPATH="'$out'/bin:$PATH"
}' $out/bin/*
"##
  c.build "gzip" version (← archive.fetch c.fetchEnv) [
    ("patches", sourcePaths files.gzip), ("nativeBuildInputs", inputs [update]),
    ("buildInputs", inputs [bash]), ("preFixup", .str fixup),
    ("makeFlags", strings ["SHELL=/bin/sh", "GREP=grep", "ZLESS_MAN=zless.1", "ZLESS_PROG=zless"])]
    ["out", "man", "info"] (mainProgram "gzip")

def patch (c : Context) (autoreconf ed : Output) : Plan Output := do
  let version := "2.8.1"
  let archive := Archive.gnu "patch" version "xz"
    ⟨.sha256, "MkDHlZxTR8jtNH48QgHAM3v0JA1c8J1oiJ5Y7qujDhc=", by decide⟩
  c.build "patch" version (← archive.fetch c.fetchEnv) [
    ("postPatch", .str "sed -E -i -e '/bad-filenames/d' tests/Makefile.am\n"),
    ("nativeBuildInputs", inputs [autoreconf, ed]), ("doCheck", flag true)]
    (env := mainProgram "patch") (parallel := false)

def tar (c : Context) (files : Files) (autoreconf check gettext : Output) : Plan Output := do
  let version := "1.35"
  let archive := Archive.gnu "tar" version "xz"
    ⟨.sha256, "TWL/NzQux67XSFNTI5MMfPlKz3HDWRiCsmp+pQ8+3BY=", by decide⟩
  c.build "gnutar" version (← archive.fetch c.fetchEnv) [
    ("patches", sourcePaths files.tar),
    ("postPatch", .str "substituteInPlace src/system.c --replace-fail '_(' 'N_('\n"),
    ("nativeBuildInputs", inputs [autoreconf, check]), ("buildInputs", inputs [gettext]),
    ("doCheck", flag true), ("doInstallCheck", flag true)] ["out", "info"]
    (mainProgram "tar" ++ [("FORCE_UNSAFE_CONFIGURE", .str "")])

def awk (c : Context) (files : Files) (autoreconf texinfo locale : Output) : Plan Output := do
  let version := "5.4.1"
  let archive := Archive.gnu "gawk" version "xz"
    ⟨.sha256, "B/b3NCt/6+QxP8LCVCrZPWT+IK2HFyABCfEFqCb1/Tc=", by decide⟩
  let install := r#"rm "$out"/bin/gawkbug
rm "$out"/bin/gawk-*
ln -s gawk.1 "${!outputMan}"/share/man/man1/awk.1
"#
  c.build "gawk" version (← archive.fetch c.fetchEnv) [
    ("patches", sourcePaths [files.awk]), ("nativeBuildInputs", inputs [autoreconf, texinfo]),
    ("buildInputs", inputs [locale]), ("configureFlags", strings ["--without-readline"]),
    ("makeFlags", strings ["AR=ar"]), ("postInstall", .str install)] ["out", "info", "man"]
    (mainProgram "gawk" ++ [("NIX_CFLAGS_COMPILE", .str "-Wno-implicit-function-declaration")])

def make (c : Context) (files : Files) (autoreconf pkgConfig texinfo check : Output) : Plan Output := do
  let version := "4.4.1"
  let archive := Archive.gnu "make" version "gz"
    ⟨.sha256, "3Rb7HWe/q3mnL16DkHNcSePo5wtJRaFasfgd23hlj7M=", by decide⟩
  let install := r#"install -Dm644 make.html \
  --target-directory="$doc"/share/doc/"$pname"-"$version"
"#
  c.build "gnumake" version (← archive.fetch c.fetchEnv) [
    ("patches", sourcePaths files.make), ("nativeBuildInputs", inputs [autoreconf, pkgConfig, texinfo, check]),
    ("postBuild", .str "makeinfo --html --no-split doc/make.texi\n"),
    ("postInstall", .str install), ("separateDebugInfo", flag true),
    ("doCheck", flag true), ("doInstallCheck", flag true)] ["out", "man", "info", "doc"]
    (mainProgram "make") (parallel := false)

end
end Nixpkgs.Darwin.Stage4
