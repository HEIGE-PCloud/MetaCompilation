module

public import Nixpkgs.Darwin.PkgConfig

open Nix
namespace Nixpkgs.Darwin.LLVM
public section

/-- Native tools are retained across both compiler builds. Library inputs
advance with the SDK. The second LLVM enables the test dependencies. -/
structure Inputs where
  cmake : Output
  ninja : Output
  meson : Output
  python : Output
  darwinTools : Output
  update : Output
  zlib : Output
  ncurses : Output
  ffi : Output
  xml : Output
  ssl : Output
  pkgConfig : Output
  xar : Output
  makeWrapper : Output
  checks : Option (Output × Output × Output) := none

structure Results where
  clang : Output
  llvm : Output
  tblgen : Output
  ld64 : Output
  cctools : Output
  binutils : Output

structure Files where
  common : List StorePath
  polly : List StorePath
  fixes : List StorePath
  purity : StorePath
  clangDirs : StorePath
  gold : StorePath
  runtime : List StorePath
  dylibHook : StorePath
  xcodeHook : StorePath
  ld64 : List StorePath
  cctools : List StorePath
  mesonBuild : StorePath
  mesonOptions : StorePath

/-- Patches selected by common/patches.nix for LLVM 21. -/
def Files.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m Files := do
  let llvm file := add ("development/compilers/llvm/" ++ file)
  let cc file := add ("by-name/cc/cctools/" ++ file)
  return {
    common := ← ["21/llvm/gnu-install-dirs.patch", "18/llvm/llvm-lit-cfg-add-libs-to-dylib-path.patch",
      "18/llvm/lit-shell-script-runner-set-dyld-library-path.patch"].mapM llvm
    polly := ← ["20/llvm/gnu-install-dirs-polly.patch",
      "18/llvm/polly-lit-cfg-add-libs-to-dylib-path.patch"].mapM llvm
    fixes := ← ["21/llvm/sdag-freeze-condition-in-select-of-load-fold.patch",
      "18/llvm/get-rid-of-incorrect-std-template-specializations.patch",
      "21/llvm/backport-darwin-triple-parsing.patch",
      "18/llvm/llvm-textapi-separate-arch-name-enum-label.patch",
      "20/llvm/backport-minimal-arm64e_x1-support.patch",
      "18/llvm/align-__linkedit-entries-to-pointer-size.patch"].mapM llvm
    purity := ← llvm "18/clang/purity.patch"
    clangDirs := ← llvm "19/clang/gnu-install-dirs.patch"
    gold := ← llvm "common/clang/clang-at-least-16-LLVMgold-path.patch"
    runtime := ← ["18/compiler-rt/X86-support-extension.patch", "18/compiler-rt/normalize-var.patch",
      "common/compiler-rt/armv6-no-ldrexd-strexd.patch", "common/compiler-rt/darwin-plistbuddy-workaround.patch",
      "19/compiler-rt/armv6-scudo-libatomic.patch"].mapM llvm
    dylibHook := ← add "by-name/fi/fixDarwinDylibNames/fix-darwin-dylib-names.sh"
    xcodeHook := ← add "os-specific/darwin/by-name/xc/xcodeProjectCheckHook/setup-hook.sh"
    ld64 := ← [
      "0001-Always-use-write-instead-of-mmap.patch",
      "0002-Add-compile_stubs.h-using-Clang-s-embed-extension-fo.patch",
      "0003-Inline-missing-definitions-instead-of-using-private-.patch",
      "0005-Use-std-atomics-and-std-mutex-for-portability.patch",
      "0006-Add-Meson-build-system.patch",
      "0007-Add-CrashReporterClient-header.patch",
      "0008-Provide-mach-compatibility-headers-based-on-LLVM-s-h.patch",
      "0009-Support-LTO-in-nixpkgs.patch",
      "0010-Add-vendored-libtapi-to-the-ld64-build.patch",
      "0011-Modify-vendored-libtapi-to-build-with-upstream-LLVM.patch",
      "0012-Move-libcodedirectory-to-its-own-subproject.patch",
      "0013-Set-the-version-string-in-the-build.patch",
      "0014-Replace-corecrypto-and-CommonCrypto-with-OpenSSL.patch",
      "0015-Add-libcd_is_blob_a_linker_signature-implementation.patch",
      "0016-Add-dyldinfo-to-the-ld64-build.patch",
      "0017-Fix-dyldinfo-build.patch",
      "0018-Use-STL-containers-instead-of-LLVM-containers.patch",
      "0019-Deduplicate-RPATH-entries.patch",
      "0020-Remove-private-analytics-APIs.patch",
      "0021-Support-text-based-stubs-with-compatible-architectur.patch"].mapM fun f => add ("by-name/ld/ld64/patches/" ++ f)
    cctools := ← [
      "0001-Fix-build-issues-with-misc-redo_prebinding.c.patch",
      "0002-Rely-on-libcd_is_blob_a_linker_signature.patch",
      "0004-Use-nixpkgs-clang-with-the-assembler-driver.patch",
      "0005-Find-ld64-in-the-store.patch",
      "0006-Support-target-prefixes-in-ranlib-detection.patch"].mapM cc
    mesonBuild := ← cc "meson.build"
    mesonOptions := ← cc "meson.options" }

def cmakeBool (name : String) (enabled : Bool) : Attr :=
  .str ("-D" ++ name ++ ":BOOL=" ++ if enabled then "TRUE" else "FALSE")

def feature (name : String) (value : BuildString) : Attr := .str (nix!"-D{name}:STRING={value}")

def monorepo (fetch : BuildEnv) : Plan Output :=
  fetch.github "llvm" "llvm-project" s!"llvmorg-{llvmVersion}"
    ⟨.sha256, "pgd8g9Yfvp7abjCCKSmIn1smAROjqtfZaJkaUkBSKW0=", by decide⟩

def runCommand (e : BuildEnv) (name : String) (command : BuildString) : Plan Output :=
  e.structured name [("buildCommand", .str command), ("passAsFile", strings ["buildCommand"])]
    (parallel := true)

/-- Each project takes its own subset of the source release. -/
def subset (e : BuildEnv) (src : Output) (name : String) (dirs : List String)
    (polly := false) : Plan Output :=
  let copy := join "" (dirs.map fun (dir : String) => nix!"cp -r {src}/{dir} \"$out\"\n")
  let extra : BuildString := if polly then
    nix!"chmod u+w \"$out/llvm/tools\"\ncp -r {src}/polly \"$out/llvm/tools\"\ncp -r {src}/libc \"$out\"\n"
    else ""
  runCommand e s!"{name}-src-{llvmVersion}" (nix!"mkdir -p \"$out\"\n{copy}{extra}")

def sourceRoot (name dir : String) : Attr := .str s!"{name}-src-{llvmVersion}/{dir}"

end
end Nixpkgs.Darwin.LLVM
