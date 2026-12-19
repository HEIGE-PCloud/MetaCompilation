module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1.Context
public section

def gettext (c : Context) (update bash iconv : Output) : Plan Output := do
  let version := "1.0"
  let archive := Archive.gnu "gettext" version "gz"
    ⟨.sha256, "hdmbecmBpASHTALgNCF2z3XHaY4rUf5BAxz2Um2XTxo=", by decide⟩
  c.build "gettext" version (← archive.fetch c.fetchEnv) [
    ("patches", sourcePaths c.files.gettextPatches),
    ("configureFlags", strings ["--disable-csharp"]),
    ("makeFlags", strings ["CFLAGS=-D_FORTIFY_SOURCE=0"]),
    ("postPatch", .str (include_str "../phases/gettext-post-patch.sh")),
    ("nativeBuildInputs", inputs [update]), ("buildInputs", inputs [bash, iconv]),
    ("setupHooks", sourcePaths [c.src.role, c.files.gettextHook]),
    ("enableParallelChecking", flag false)] ["out", "man", "doc", "info"]
    [("gettextNeedsLdflags", flag true), ("am_cv_func_iconv_works", .str "yes")]

def texinfo (c : Context) (update bash intl perl : Output) : Plan Output := do
  let version := "7.3"
  let archive := Archive.gnu "texinfo" version "xz"
    ⟨.sha256, "UfdOsPUc+phzuFJk391dRuiVfslbiPD7di9j2eFkxy4=", by decide⟩
  c.build "texinfo" version (← archive.fetch c.fetchEnv) [
    ("postPatch", .str "patchShebangs tta/maintain/regenerate_commands_perl_info.pl\n"),
    ("depsBuildBuild", inputs [c.host.cc, perl]),
    ("nativeBuildInputs", inputs [update]), ("buildInputs", inputs [bash, intl]),
    ("configureFlags", .array [.str (nix!"PERL={perl}/bin/perl")]),
    ("installFlags", strings ["TEXMF=$(out)/texmf-dist"]),
    ("installTargets", strings ["install", "install-tex"]), ("postFixup", .str "")]
    (env := mainProgram "texi2any" ++ [("XFAIL_TESTS", .str "")])

def autoconf (c : Context) (m4 perl texinfo : Output) : Plan Output := do
  let version := "2.73"
  let archive := Archive.gnu "autoconf" version "xz"
    ⟨.sha256, "n9ZyschCX6wvpn+gR3uZCYcmi5D/NtXwFtrle+DWtS4=", by decide⟩
  c.build "autoconf" version (← archive.fetch c.fetchEnv) [
    ("nativeBuildInputs", inputs [m4, perl, texinfo]), ("buildInputs", inputs [m4]),
    ("postBuild", .str "\n    make html\n  "), ("postInstall", .str "\n    make install-html\n  "),
    ("doCheck", flag true), ("dontPatchShebangs", flag true),
    ("preCheck", .str "export TESTSUITEFLAGS=\"-j$NIX_BUILD_CORES\"\n")] ["out", "doc"]

def automake (c : Context) (update autoconf perl : Output) : Plan Output := do
  let version := "1.19"
  let archive := Archive.gnu "automake" version "xz"
    ⟨.sha256, "4+LC46vzeJgTjbW2wdHcNckWDFl4vnlH0sdBcFJR1EU=", by decide⟩
  c.build "automake" version (← archive.fetch c.fetchEnv) [
    ("nativeBuildInputs", inputs [update, autoconf, perl]), ("buildInputs", inputs [autoconf]),
    ("setupHook", .str c.files.automakeHook), ("dontPatchShebangs", flag true)]

def libtool (c : Context) (update m4 file bash : Output) : Plan Output := do
  let version := "2.6.2"
  let archive := Archive.gnu "libtool" version "gz"
    ⟨.sha256, "JK2zqprgNccPq6NEr1fXMhXriSgQRa9sfM0wd1H4sL8=", by decide⟩
  let patch := nix!"substituteInPlace libtoolize.in       --replace '#! /usr/bin/env sh' '#!{bash}/bin/bash'\n# avoid help2man run after 'libtoolize.in' update\ntouch doc/libtoolize.1\n"
  c.build "libtool" version (← archive.fetch c.fetchEnv) [
    ("nativeBuildInputs", inputs [update, m4, file]),
    ("propagatedBuildInputs", inputs [m4, file]),
    ("postPatch", .str patch), ("dontPatchShebangs", flag true), ("dontFixLibtool", flag true)]
    ["out", "lib"] (mainProgram "libtool" ++ [("FILECMD", .str (nix!"{file}/bin/file"))])

end
end Nixpkgs.Darwin.Stage1.Context
