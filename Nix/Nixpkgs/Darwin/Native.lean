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
  sdk : Ref
  minimal : Ref
  cc : Ref
  libc : Ref
  core : Ref
  grep : Ref
  jq : Ref
  ffi : Ref
  openssl : Ref
  pkg : Ref
  atf : Ref
  bmake : Ref
  which : Ref
  autoconf : Ref
  automake : Ref
  m4 : Ref
  texinfo : Ref

def ncurses (c : Stage1.Context) (update pkg : Ref) : Define Ref := do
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

def define (dir : StoreDir) (src : Sources) (files : BootstrapFiles) (wrapperFiles : PkgConfig.Files)
    (boot : BootRefs) : Define Packages := do
  let c : Stage1.Context := {src, files := files.shared, boot}
  let t ← Stage1.define c dir
  let e : BuildEnv := ⟨src, boot.tools, t.env⟩
  let f := files.native
  let expand ← c.env.expandParams
  let pkg ← PkgConfig.wrap e wrapperFiles t.pkgconf expand true
  let wrapper ← makeWrapper e t.bash t.die
  let nc ← ncurses c t.update pkg
  let line ← readline c f t.update nc
  let flex ← flex c t.ac (← help2man c f t.perl t.intl) t.bison t.m4
  let bmake ← bmake c f t.ac t.ed flex t.lzip t.texinfo line nc t.tz
  let patch ← patchutils c f wrapper t.perl t.bash
  let (unzip, sqlite) ← SQLite.define c files.sqlite t.ac t.bash t.tz patch t.bzip2 t.zlib
  let atf ← Kyua.define c e files.kyua t.ac pkg t.binary line sqlite
  let (nuke, jq) ← Signing.define dir c e f t.ac t.bison pkg t.openssl t.perl t.tz
  let install ← e.setupHook "install-shell-files" f.install
  let python ← Python.define dir c e files.python {
    bash := t.bash, bzip2 := t.bzip2, ffi := t.ffi, ncurses := nc, xz := t.xz, openssl := t.openssl
    sqlite, zlib := t.zlib, tzdata := t.tz, readline := line, nukeRefs := nuke, pkgConfig := pkg
    findutils := t.find, makeWrapper := wrapper, makeBinaryWrapper := t.binary
    perl := t.perl, coreutils := t.core, installShellFiles := install }
  let base ← Apple.foundation c e files.apple python.meson python.ninja t.openssl atf pkg
  let inputs : Apple.Inputs := {
    bash := t.bash, libtool := t.libtool, perl := t.perl, autoreconfHook := t.ac, unzip
    unifdef := t.unifdef, gnused := t.gnused, python := python.python, bison := t.bison, flex
    ncurses := nc, patchutils := ← patchutils c f wrapper t.perl t.bash (some python.python)
    darwinTools := ← darwinTools c f, binutils := boot.binutils, makeBinaryWrapper := t.binary
    libpng := t.png, zlib := t.zlib, bzip2 := t.bzip2, xz := t.xz }
  let apple ← Apple.define c c e files.apple base inputs none
  let sdkSources ← SDK.fetch c.fetchEnv (← cpio c patch t.ac t.texinfo) apple.pbzx
  let ctx ← SDK.prepare e sdkSources jq boot.llvm
  let binutils ← e.binutils boot.clang boot.llvm wrapper
  let sdk ← SDK.full ctx files.sdk apple apple.cups nc binutils boot.tools
  let minimal ← Define.named "minimalSDK" (SDK.minimal ctx)
  let grep ← Stage3.grep c files.apple.stage3 t.update t.pcre apple.iconv t.bash none
  let config ← Define.named "runtimeConfig" (c.env.gnuConfig boot.guess boot.sub t.bash)
  let loc ← Stage3.locale c.fetchEnv e apple.adv bmake
  let libc ← e.libSystem
  let wrappers : BuildEnv.WrapperTools := ⟨t.core, grep, "boot", t.bash⟩
  let bin ← e.wrapBinutils sdk expand libc binutils wrappers
  let cc ← e.wrapClang sdk expand libc bin boot.clang (boot.clang.ref "lib") boot.libcxx boot.rt wrappers
  return {
    transition := ⟨t.bash, t.file, loc, t.update, config⟩, tools := inputs, apple, python, sdkSources,
    sdk, minimal, cc, libc, core := t.core, grep, jq, ffi := t.ffi, openssl := t.openssl, pkg, atf, bmake,
    which := ← which c f, autoconf := t.autoconf, automake := t.automake, m4 := t.m4, texinfo := t.texinfo }

end Native
end
end Nixpkgs.Darwin
