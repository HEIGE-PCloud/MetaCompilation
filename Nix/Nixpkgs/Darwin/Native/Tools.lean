module

public import Nixpkgs.Darwin.PkgConfig

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Native
public section

structure Files where
  darwin : StorePath
  install : StorePath
  which : StorePath
  readline : List StorePath
  patchOld : StorePath
  patchNew : StorePath
  patchCommon : StorePath
  bmake : List StorePath
  bmakeHook : StorePath
  perlBuilder : StorePath
  signing : StorePath
  nuke : StorePath
  remove : StorePath

def Files.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m Files := do
  let darwin f := add ("os-specific/darwin/by-name/" ++ f)
  let patch f := add ("tools/text/patchutils/" ++ f)
  return {
    darwin := ← darwin "da/DarwinTools/sw_vers-CFPriv.patch"
    install := ← add "by-name/in/installShellFiles/setup-hook.sh"
    which := ← add "by-name/wh/which/gcc15.patch"
    readline := ← ["link-against-ncurses.patch", "no-arch_only-8.2.patch"].mapM
      fun f => add ("development/libraries/readline/" ++ f)
    patchOld := ← patch "drop-comments.patch"
    patchNew := ← patch "Make-grepdiff1-test-case-pcre-aware.patch"
    patchCommon := ← patch "getenv-signature.patch"
    bmake := ← ["002-dont-test-while-installing.diff", "003-fix-unexport-env-test.diff",
      "004-unconditional-ksh-test.diff"].mapM fun f => add ("by-name/bm/bmake/" ++ f)
    bmakeHook := ← add "by-name/bm/bmake/setup-hook.sh"
    perlBuilder := ← add "development/perl-modules/generic/builder.sh"
    signing := ← darwin "si/signingUtils/utils.sh"
    nuke := ← add "build-support/nuke-references/nuke-refs"
    remove := ← add "build-support/remove-references-to/remove-references-to" }

def darwinTools (c : Context) (files : Files) : Plan Output := do
  let url := "https://web.archive.org/web/20180408044816/https://opensource.apple.com/tarballs/DarwinTools/DarwinTools-1.tar.gz"
  let src ← c.fetchEnv.fetch "DarwinTools-1.tar.gz" [url] ⟨.sha256, "Fzo5QhLd3kZHVFKhJe7xzV6bmRz5nAsG2mNLkAqVBEI=", by decide⟩
  c.env.legacy "DarwinTools-1" [
    ("pname", "DarwinTools"), ("version", "1"), ("src", src), ("patches", files.darwin),
    ("configurePhase", "export SRCROOT=.\nexport SYMROOT=.\nexport DSTROOT=$out\n"),
    ("makeFlags", "CC=cc STRIP=strip"), ("postInstall", "mv $out/usr/* $out\nrmdir $out/usr\n")]

def which (c : Context) (files : Files) : Plan Output := do
  let src ← (Archive.gnu "which" "2.25" "gz" ⟨.sha256, "HLg+T3AuYLghGrXsTCr7qxsd7IAglFan0vr3WE7SJeo=", by decide⟩).fetch c.fetchEnv
  c.build "which" "2.25" src [("patches", sourcePaths [files.which])] ["out", "info", "man"] (mainProgram "which")

def readline (c : Context) (files : Files) (update nc : Output) : Plan Output := do
  let src ← (Archive.gnu "readline" "8.3" "gz" ⟨.sha256, "/lODIERngozUle6NHTwDen66E4nCK8agQfYnl2+QYcw=", by decide⟩).fetch c.fetchEnv
  let pins : List (String × Hash) := [
    ("001", ⟨.sha256, "IfCgMQbb5pczfNJccOsO26or221ZW0X4MoXN01ushN4=", by decide⟩),
    ("002", ⟨.sha256, "4nNkOWup9t6/fLqvGmaeKyhUJBrgf37KdMqKi6DJdHI=", by decide⟩),
    ("003", ⟨.sha256, "ct7hNgHOOPZ0brFSOZmafFb44f9eseyBU6HyE+Ss2yk=", by decide⟩)]
  let upstream ← pins.mapM fun (nr, hash) =>
    let name := "readline83-" ++ nr
    c.fetchEnv.fetch name ["mirror://gnu/readline/readline-8.3-patches/" ++ name] hash (legacyHash := true)
  let patches := files.readline.map (fun (p : StorePath) => Attr.str p) ++ upstream.map (fun (p : Output) => Attr.str p)
  c.build "readline" s!"8.3p{pins.length}" src [
    ("nativeBuildInputs", inputs [update]), ("propagatedBuildInputs", inputs [nc]),
    ("patchFlags", strings ["-p0"]), ("patches", .array patches),
    ("upstreamPatches", paths upstream), ("postInstall", .str "")]
    ["out", "dev", "man", "doc", "info"] (parallel := false)

def makeWrapper (e : BuildEnv) (bash die : Output) :=
  e.setupHook "make-shell-wrapper-hook" e.src.makeWrapper [("shell", shell bash)] [die]

/-- The bootstrap patch normalizer must work before Python is available. -/
def patchutils (c : Context) (files : Files) (wrapper perl bash : Output)
    (python : Option Output := none) : Plan Output := do
  let (version, hash, patch) : String × Hash × StorePath := match python with
    | none => ("0.3.3", ⟨.sha256, "kfToRRsu/KxdQMlm5CwXWANFDw3pTJJr/swSyQBwrTw=", by decide⟩, files.patchOld)
    | some _ => ("0.4.2", ⟨.sha256, "iHWwll/jPeYriQ9s15O+f6/kGk5VLtv2QfH+1eu/Re0=", by decide⟩, files.patchNew)
  let name := s!"patchutils-{version}.tar.xz"
  let src ← c.fetchEnv.fetch name ["https://cyberelk.net/tim/data/patchutils/stable/" ++ name] hash
    (legacyHash := python.isNone)
  let compat := if python.isSome then "" else r#"find tests -type f -name 'run-test' \
  -exec sed -i '{}' -e 's|/bin/echo|echo|g' \;
"#
  c.build "patchutils" version src (hardening "format" ++ [
    ("patches", sourcePaths [patch, files.patchCommon]), ("nativeBuildInputs", inputs [wrapper]),
    ("buildInputs", inputs ([perl, bash] ++ python.toList)), ("doCheck", flag python.isSome),
    ("preConfigure", .str (nix!"export PERL={perl}/bin/perl\n")),
    ("postInstall", .str (include_str "../phases/patchutils-install.sh")),
    ("preCheck", .str ("patchShebangs tests\nchmod +x scripts/*\n" ++ compat))]) (parallel := false)

def cpio (c : Context) (tool ac texinfo : Output) : Plan Output := do
  let src ← (Archive.gnu "cpio" "2.15" "bz2" ⟨.sha256, "k3YQuXwymh7JJoVT+3gAN7z/8Nz/6XJevE/ZwaqQdds=", by decide⟩).fetch c.fetchEnv
  let patch (nr rev : String) (hash : Hash) (exclude : List String) :=
    c.fetchEnv.fetchPatch tool ("https://git.savannah.gnu.org/cgit/cpio.git/patch/?id=" ++ rev)
      hash s!"CVE-2026-{nr}.patch" (excludes := exclude)
  let p1 ← patch "66484" "e2b9cbdd3354d2b1569b7390d1bc15c1930559ad"
    ⟨.sha256, "WjphVpMaI/ePg8MTZx+vvilKzpRAAzhAFwCwrbsPLRE=", by decide⟩ []
  let p2 ← patch "66485" "3cd514031371d8aeeaf2048aa10103e02831aaa9"
    ⟨.sha256, "YDlROEYYlZERNzzlx1cQD29gV5IrU01aVcZ/sKpWrRo=", by decide⟩ []
  let p3 ← patch "66486" "2ff9600c9ef32e88759843cdbde74c8db5ae9b30"
    ⟨.sha256, "qi9/9xhKnIyPpji63RgzbnnHZsJgwRnQVMaMiLxQipk=", by decide⟩ ["NEWS"]
  c.build "cpio" "2.15" src [
    ("patches", paths [p1, p2, p3]), ("postPatch", .str (include_str "../phases/cpio-post-patch.sh")),
    ("nativeBuildInputs", inputs [ac, texinfo]), ("separateDebugInfo", flag true),
    ("configureFlags", strings ["CFLAGS=-std=gnu17"]), ("preConfigure", .str "")]
    (env := mainProgram "cpio")

def help2man (c : Context) (files : Files) (perl intl : Output) : Plan Output := do
  let gettext ← c.fetchEnv.fetch "gettext-1.07.tar.gz" ["mirror://cpan/authors/id/P/PV/PVANDRY/gettext-1.07.tar.gz"]
    ⟨.sha256, "kJ1HlUaX58BCGPlykVt4e9EkTXXjvQFiC8Fn1bvEnBU=", by decide⟩
  let locale ← c.env.legacy "perl5.42.3-gettext-1.07" [
    ("pname", "gettext"), ("version", "1.07"), ("src", gettext), ("LANG", "C"),
    ("nativeBuildInputs", perl), ("buildInputs", nix!"{intl} {perl}"), ("fullperl", perl),
    ("AUTOMATED_TESTING", "1"), ("PERL_AUTOINSTALL", "--skipdeps"), ("PERL_USE_UNSAFE_INC", "1"),
    ("postPatch", "patchShebangs ."), ("doCheck", "1"), ("checkTarget", "test"),
    ("enableParallelBuilding", "")] ["devdoc"] files.perlBuilder true
  let src ← (Archive.gnu "help2man" "1.49.3" "xz" ⟨.sha256, "TX5P3vLspq/geiaCFRzqeHgeCk6PliIULZ9wwIOi/U8=", by decide⟩).fetch c.fetchEnv
  let install := phase r#"mv $out/bin/help2man $out/bin/.help2man-wrapped
cat > $out/bin/help2man <<EOF
#! $SHELL -e
export PERL5LIB=\${PERL5LIB:+:}@gettext@/lib/perl5/site_perl

exec -a \$0 $out/bin/.help2man-wrapped "\$@"
EOF
chmod +x $out/bin/help2man
"# [("gettext", locale)]
  c.build "help2man" "1.49.3" src [
    ("nativeBuildInputs", inputs [intl, perl, locale]), ("buildInputs", inputs [locale, intl]),
    ("configureFlags", strings ["--enable-nls"]), ("postInstall", .str install)] (env := mainProgram "help2man")

def flex (c : Context) (ac help bison m4 : Output) : Plan Output := do
  let src ← c.fetchEnv.fetch "flex-2.6.4.tar.gz" ["https://github.com/westes/flex/releases/download/v2.6.4/flex-2.6.4.tar.gz"]
    ⟨.sha256, "6HquAyvwfCb4WsDtMlCZjDdiHZX4vXSLMfFbM8Re6ZU=", by decide⟩
  let glibc ← c.fetchEnv.fetch "glibc-2.26.patch" ["https://raw.githubusercontent.com/lede-project/source/0fb14a2b1ab2f82ce63f4437b062229d73d90516/tools/flex/patches/200-build-AC_USE_SYSTEM_EXTENSIONS-in-configure.ac.patch"]
    ⟨.sha256, "eSDA0hIIfQbXx0DP1dTQU2uIqBxIXjbB6O+E134g91Y=", by decide⟩
  let gcc ← c.fetchEnv.fetch "gcc-15.patch" ["https://github.com/westes/flex/commit/bf254c75b1e0d2641ebbd7fc85fb183f36a62ea7.patch"]
    ⟨.sha256, "Bnv23M2K1Qf7pEaEz0ueSNzTCdjMTDiMm+H7JaxUISs=", by decide⟩
  c.build "flex" "2.6.4" src [
    ("patches", paths [glibc, gcc]), ("postPatch", .str "patchShebangs tests\n"),
    ("depsBuildBuild", inputs [c.host.cc]), ("nativeBuildInputs", inputs [ac, help]),
    ("buildInputs", inputs [bison]), ("propagatedBuildInputs", inputs [m4]),
    ("preConfigure", .str ""), ("postConfigure", .str "sed -i Makefile -e 's/-no-undefined//;'\n"),
    ("dontDisableStatic", flag false), ("postInstall", .str "ln -s $out/bin/flex $out/bin/lex\n")] (parallel := false)

def bmake (c : Context) (files : Files) (ac ed flex lzip texinfo readline nc tz : Output) : Plan Output := do
  let getSrc ← c.fetchEnv.fetch "getopt-1.1.6.tar.gz" ["https://frodo.looijaard.name/system/files/software/getopt/getopt-1.1.6.tar.gz"]
    ⟨.sha256, "0L8dxkKpk+c4ihzd+5QJvtN1wh1SeAVszKOgrNCdxf4=", by decide⟩ (legacyHash := true)
  let getopt ← c.build "getopt" "1.1.6" getSrc [
    ("makeFlags", strings ["WITHOUT_GETTEXT=1", "LIBCGETOPT=0", "prefix=" ++ outPlaceholder, "CC:=$(CC)"])]
    ["out"] (mainProgram "getopt" ++ [("NIX_CFLAGS_COMPILE", .str "-D__GNU_LIBRARY__")]) false
  let bcSrc ← (Archive.gnu "bc" "1.08.2" "lz" ⟨.sha256, "eeMeAiqEsx3YCYFQY9S46lkLQJY3pSxQ7J9Cwr8zJxE=", by decide⟩).fetch c.fetchEnv
  let bc ← c.env.legacy "bc-1.08.2" [
    ("pname", "bc"), ("version", "1.08.2"), ("src", bcSrc), ("NIX_MAIN_PROGRAM", "bc"),
    ("doCheck", "1"), ("depsBuildBuild", c.host.cc), ("configureFlags", "--with-readline"),
    ("nativeBuildInputs", nix!"{ac} {ed} {flex} {lzip} {texinfo} {readline.ref "dev"} {nc.ref "dev"}"),
    ("buildInputs", nix!"{readline.ref "dev"} {flex}")] (strict := true)
  let src ← c.fetchEnv.fetch "bmake-20260313.tar.gz" ["https://www.crufty.net/ftp/pub/sjg/bmake-20260313.tar.gz"]
    ⟨.sha256, "dsjzzULuBc/7R7zIElbj1edCb00I5zN4i0WYXe30+XU=", by decide⟩
  c.build "bmake" "20260313" src [
    ("patches", sourcePaths files.bmake), ("nativeBuildInputs", inputs [getopt, bc, tz]),
    ("configureFlags", strings ["--without-makefile"]), ("doCheck", flag true), ("postPatch", .str ""),
    ("buildPhase", .str "runHook preBuild\n\n./boot-strap --prefix=$out -o . op=build\n\nrunHook postBuild\n"),
    ("checkPhase", .str "runHook preCheck\n\n./boot-strap -o . op=test\n\nrunHook postCheck\n"),
    ("installPhase", .str (include_str "../phases/bmake-install.sh")), ("setupHook", .str files.bmakeHook)]
    ["out", "man"] (mainProgram "bmake" ++ [
      ("BROKEN_TESTS", .str "cmd-interrupt directive-export directive-export-gmake opt-keep-going-indirect varmod-localtime")]) false

end
end Nixpkgs.Darwin.Native
