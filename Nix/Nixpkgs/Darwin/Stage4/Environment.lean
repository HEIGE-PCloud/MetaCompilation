module

public import Nixpkgs.Darwin.Stage3.Environment
public import Nixpkgs.Darwin.PkgConfig

open Nix
namespace Nixpkgs.Darwin.Stage4
public section

abbrev Previous := Stage3.Packages

structure Files where
  diff : List StorePath
  awk : StorePath
  tar : List StorePath
  gzip : List StorePath
  make : List StorePath
  pkgConfig : List StorePath
  pkgWrapper : PkgConfig.Files
  lld : List StorePath

def Files.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m Files := do
  let files (dir : String) (names : List String) := names.mapM fun n => add (dir ++ "/" ++ n)
  return {
    diff := ← files "by-name/di/diffutils" ["gnulib-float-h-tests-port-to-C23-PowerPC-GCC.patch",
      "musl-llvm.patch"]
    awk := ← add "tools/text/gawk/node-struct-without-gmp-mpfr.patch"
    tar := ← files "by-name/gn/gnutar" ["link-libiconv.patch", "acl-2.4.0-name-conflicts.patch"]
    gzip := ← files "by-name/gz/gzip" ["0001-Don-t-add-timestamps-when-GZIP_NO_TIMESTAMPS-is-set.patch",
      "0002-aarch64-linux-header-order.patch"]
    make := ← files "by-name/gn/gnumake/patches" [
      "0001-No-impure-bin-sh.patch", "0002-Remove-impure-dirs.patch",
      "0003-Do-not-search-for-a-C-compiler-and-set-MAKE_CXX.patch",
      "0004-Fix-signatures-for-getenv-getopt.patch", "0005-Fix-signatures-for-getenv-getopt.patch"]
    pkgConfig := ← files "by-name/pk/pkg-config-unwrapped" ["gcc-15.patch", "requires-private.patch"]
    pkgWrapper := ← PkgConfig.Files.collect add
    lld := ← files "development/compilers/llvm" ["18/lld/gnu-install-dirs.patch",
      "20/lld/initialize-symbol-fields.patch"] }

def environment (src : Sources) (seed : Output) (p : Previous) (noCC := false) :=
  let previous : Transition := ⟨p.bash, p.file, p.locale, p.update, p.config⟩
  previous.make src seed "stage4" (if noCC then none else some (p.cc, p.sdk)) false

/-- Rebuilt outputs used by the final generic stdenv. -/
structure Tools where
  cc : Output
  bintools : Output
  expand : Output
  llvmBinutils : Output
  lld : Output
  locale : Output
  update : Output
  config : Output
  find : Output
  diff : Output
  sed : Output
  awk : Output
  tar : Output
  gzip : Output
  make : Output
  patch : Output
  file : Output
  ed : Output

/-- stdenv/generic/common-path.nix. Order determines command lookup. -/
def initialPath (p : Previous) (t : Tools) : List BuildString :=
  [p.coreutils, t.find, t.diff, t.sed, p.grep, t.awk, t.tar, t.gzip, p.bzip2.ref "bin",
    t.make, p.bash, t.patch, p.xz.ref "bin", t.file]

/-- The Darwin allowlist is ordered. Repeated outputs, including SDK propagation
and default inputs, are significant in the serialized derivation. -/
def allowed (p : Previous) (t : Tools) : List BuildString :=
  let tools : List BuildString := [
    p.sdk, p.cups, p.bash, p.bzip2.ref "bin", p.bzip2, t.expand, p.cctools, p.cctools.ref "libtool",
    p.coreutils, t.diff, t.ed, t.file, t.find, t.awk, p.gettext, p.gmp, p.grep, p.pcre2, t.make]
  let libs : List BuildString := [
    t.sed, t.tar, t.gzip, p.ld64.ref "lib", p.ld64, p.ffi, p.xml, p.ncurses.ref "dev",
    p.ncurses.ref "man", p.ncurses, p.openpam, p.openssl, t.patch]
  let extra : List BuildString := [
    p.xar.ref "lib", p.xcbuild,
    p.xcbuild.ref "xcrun", p.xz.ref "bin", p.xz, p.zlib.ref "dev", p.zlib]
  let sdk : List BuildString := [
    p.iconv.ref "dev", p.resolv.ref "dev", p.sbuf.ref "dev", p.util]
  let compiler : List BuildString := [
    t.update, t.config, t.bintools, p.binutils, p.libcxx, p.iconv, p.resolv, p.sbuf, p.libSystem]
  let llvm : List BuildString := [
    t.locale, t.llvmBinutils, p.rt, p.rt.ref "dev", p.clang, p.clang.ref "lib", p.llvm,
    p.llvm.ref "lib", t.lld]
  tools ++ libs ++ extra ++ sdk ++ compiler ++ llvm

def stdenv (src : Sources) (seed : Output) (p : Previous) (t : Tools) : Plan Output :=
  let native := (t.update : BuildString) :: nativeHooks src ++ [(t.cc : BuildString)]
  mkEnvironment src "stdenv-darwin" p.bash (initialPath p t) native [p.sdk] (some t.locale)
    false (some (allowed p t)) [seed] (stageHook := false)

end
end Nixpkgs.Darwin.Stage4
