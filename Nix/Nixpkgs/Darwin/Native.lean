module

public import Nixpkgs.Darwin.Native.Signing
public import Nixpkgs.Darwin.Native.SQLite
public import Nixpkgs.Darwin.Native.Kyua
public import Nixpkgs.Darwin.Python
public import Nixpkgs.Darwin.LLVM
public import Nixpkgs.Darwin.SDK

open Nix
namespace Nixpkgs.Darwin
public section

/-- Files shared by the native build tools and the two compiler builds.
The text importer handles toFile inputs such as Xcode property lists. -/
structure BootstrapFiles where
  shared : Stage1.Files
  native : Native.Files
  sqlite : Native.SQLite.Files
  kyua : Native.Kyua.Files
  python : Python.Files
  apple : Apple.Files
  sdk : SDK.Files
  llvm : LLVM.Files

def BootstrapFiles.collect {m : Type → Type} [Monad m] (add : String → m StorePath)
    (text : String → String → m StorePath) : m BootstrapFiles := do
  return {
    shared := ← Stage1.Files.collect add
    native := ← Native.Files.collect add
    sqlite := ← Native.SQLite.Files.collect add
    kyua := ← Native.Kyua.Files.collect add text
    python := ← Python.Files.collect add
    apple := ← Apple.Files.collect add
    sdk := ← SDK.Files.collect text
    llvm := ← LLVM.Files.collect add }

namespace Native

/-- Stage 1 builds the programs used to rebuild LLVM. Keep them separate
from libraries that have to be rebuilt with the new compiler. -/
structure Packages where
  transition : Transition
  tools : Apple.Inputs
  apple : Apple.Results
  python : Python.Results
  sdkSources : SDK.Sources
  sdk : Output
  minimal : Output
  cc : Output
  libc : Output
  core : Output
  grep : Output
  jq : Output
  ffi : Output
  openssl : Output
  pkg : Output
  atf : Output
  bmake : Output
  which : Output
  autoconf : Output
  automake : Output
  m4 : Output
  texinfo : Output

def Packages.inherited (p : Packages) : List (String × Output) :=
  [("autoconf", p.autoconf), ("automake", p.automake), ("libtool", p.tools.libtool),
   ("gnum4", p.m4), ("perl", p.tools.perl), ("texinfo", p.texinfo)]

def ncurses (c : Stage1.Context) (update pkg : Output) : Plan Output := do
  let version := "6.6"
  let name := s!"ncurses-{version}.tar.gz"
  let urls := ["invisible-island.net", "invisible-mirror.net"].map
    fun site => s!"https://{site}/archives/ncurses/{name}"
  let src ← c.fetchEnv.fetch name urls ⟨.sha256, "NVtMu+2ICwOBoExGYXt2VuNiWF1S6c+Epn4gCbdJ/xE=", by decide⟩
  let configure := Stage1.configureBuildHost ["--with-shared", "--enable-pc-files", "--enable-symlinks",
    "--with-manpage-format=normal", "--disable-stripping", "--with-versioned-syms", "--without-debug",
    "cf_cv_type_of_bool=bool"]
  let install := phase (include_str "phases/ncurses-post-install.sh") [("abi", "6")]
  c.build "ncurses" version src (configure ++ [
    ("nativeBuildInputs", Stage1.inputs [update, pkg]), ("setOutputFlags", flag false),
    ("separateDebugInfo", flag false), ("postPatch", .str "sed -i '1i #include <stdbool.h>' include/curses.h.in\n"),
    ("preConfigure", .str (include_str "phases/ncurses-pre-configure.sh")),
    ("postInstall", .str install)]) ["out", "dev", "man"]

def plan (dir : StoreDir) (src : Sources) (files : BootstrapFiles) (wrapperFiles : PkgConfig.Files)
    (boot : Bootstrap) : Except String (Plan (Except String Packages)) := do
  let some bootLib := boot.clang.select? "lib" | throw "bootstrap Clang is missing its lib output"
  let early := Stage1.packages dir src files.shared boot
  let names := ["stdenvNoCC", "bashNonInteractive", "file", "updateAutotoolsGnuConfigScriptsHook",
    "pcre2", "coreutils", "zlib", "bison", "pkgconf-lite", "autoconf", "automake", "libtool",
    "gnum4", "perl", "texinfo", "autoreconfHook", "dieHook", "makeBinaryWrapper", "bzip2", "xz",
    "libffi", "openssl", "tzdata", "findutils", "ed", "lzip", "gettext", "libpng", "unifdef", "gnused"]
  let tools ← (early.select (names.map Target.mk)).plan
  return do
    let [env, bash, file, update, pcre, core, zlib, bison, pkgconf, autoconf, automake, libtool,
         m4, perl, texinfo, ac, die, binary, bzip2, xz, ffi, openssl, tz, find, ed, lzip, intl, png,
         unifdef, gnused] ← tools | return .error "unexpected stage-1 selection"
    let c : Stage1.Context := {src, files := files.shared, boot}
    let e : BuildEnv := ⟨src, boot.tools, env⟩
    let f := files.native
    let expand ← c.env.expandParams
    let pkg ← PkgConfig.wrap e wrapperFiles pkgconf expand true
    let wrapper ← makeWrapper e bash die
    let nc ← ncurses c update pkg
    let line ← readline c f update nc
    let flex ← flex c ac (← help2man c f perl intl) bison m4
    let bmake ← bmake c f ac ed flex lzip texinfo line nc tz
    let patch ← patchutils c f wrapper perl bash
    let (unzip, sqlite) ← SQLite.plan c files.sqlite ac bash tz patch bzip2 zlib
    let atf ← Kyua.plan c e files.kyua ac pkg binary line sqlite
    let (nuke, jq) ← Signing.plan dir c e f ac bison pkg openssl perl tz
    let install ← e.setupHook "install-shell-files" f.install
    let python ← Python.plan dir c e files.python {
      bash, bzip2, ffi, ncurses := nc, xz, openssl, sqlite, zlib, tzdata := tz, readline := line
      nukeRefs := nuke, pkgConfig := pkg, findutils := find, makeWrapper := wrapper
      makeBinaryWrapper := binary, perl, coreutils := core, installShellFiles := install }
    let base ← Apple.foundation c e files.apple python.meson python.ninja openssl atf pkg
    let inputs : Apple.Inputs := {
      bash, libtool, perl, autoreconfHook := ac, unzip, unifdef, gnused, python := python.python
      bison, flex, ncurses := nc, patchutils := ← patchutils c f wrapper perl bash (some python.python)
      darwinTools := ← darwinTools c f, binutils := boot.binutils, makeBinaryWrapper := binary
      libpng := png, zlib, bzip2, xz }
    let apple ← Apple.plan dir c c e files.apple base inputs none
    let sdkSources ← SDK.fetch c.fetchEnv (← cpio c patch ac texinfo) apple.pbzx
    let ctx ← SDK.prepare e sdkSources jq boot.llvm
    let binutils ← e.binutils boot.clang boot.llvm wrapper
    let sdk ← SDK.full ctx files.sdk apple apple.cups nc binutils boot.tools
    let minimal ← SDK.minimal ctx
    let grep ← Stage3.grep c files.apple.stage3 update pcre apple.iconv bash none
    let config ← c.env.gnuConfig boot.guess boot.sub bash
    let loc ← Stage3.locale c.fetchEnv e apple.adv bmake
    let libc ← e.libSystem
    let wrappers : BuildEnv.WrapperTools := ⟨core, grep, "boot", bash⟩
    let bin ← e.wrapBinutils sdk expand libc binutils wrappers
    let cc ← e.wrapClang sdk expand libc bin boot.clang bootLib boot.libcxx boot.rt wrappers
    return .ok {
      transition := ⟨bash, file, loc, update, config⟩, tools := inputs, apple, python, sdkSources,
      sdk, minimal, cc, libc, core, grep, jq, ffi, openssl, pkg, atf, bmake,
      which := ← which c f, autoconf, automake, m4, texinfo }

end Native
end
end Nixpkgs.Darwin
