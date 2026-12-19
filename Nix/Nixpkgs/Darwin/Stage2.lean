module

public import Nixpkgs.Darwin.Stage3.Tools
public import Nixpkgs.Darwin.PkgConfig

open Nix
namespace Nixpkgs.Darwin.Stage2
public section

/-- External inputs to the unported sections of the SDK and LLVM builds. -/
structure Inputs (α : Type) extends Stage3.Base α where
  sdk1 : α
  sdk2 : α
  minimal1 : α
  minimal2 : α
  adv1 : α
  iconv1 : α
  binutils1 : α
  binutilsX : α
  clangX : α

def Inputs.collect {α : Type} {m : Type → Type} [Monad m] (get : String → m α) : m (Inputs α) := do
  return {
    sdk := ← get "s3.apple-sdk"
    cctools := ← get "s3.cctools"
    ld64 := ← get "s3.ld64"
    xml := ← get "s3.libxml2"
    openpam := ← get "s3.openpam"
    xcbuild := ← get "s3.xcbuild"
    binutils := ← get "s3.darwin.binutils-unwrapped"
    libcxx := ← get "s3.darwin.libcxx"
    iconv := ← get "s3.darwin.libiconv"
    resolv := ← get "s3.darwin.libresolv"
    sbuf := ← get "s3.darwin.libsbuf"
    util := ← get "s3.darwin.libutil"
    adv := ← get "s3.darwin.adv_cmds"
    bmake := ← get "s3.bmake"
    rt := ← get "s3.llvmPackages_21.compiler-rt"
    clang := ← get "s3.llvmPackages_21.libclang"
    llvm := ← get "s3.llvmPackages_21.libllvm"
    tblgen := ← get "s3.llvmPackages_21.tblgen"
    cmake := ← get "s3.cmake"
    ninja := ← get "s3.ninja"
    sdk1 := ← get "s1.apple-sdk"
    sdk2 := ← get "s2.apple-sdk"
    minimal1 := ← get "minimal1"
    minimal2 := ← get "minimal2"
    adv1 := ← get "s1.darwin.adv_cmds"
    iconv1 := ← get "s1.darwin.libiconv"
    binutils1 := ← get "s1.darwin.binutils-unwrapped"
    binutilsX := ← get "x.darwin.binutils-unwrapped"
    clangX := ← get "x.llvmPackages_21.libclang" }

/-- Rewrap Clang after each rebuild of libSystem and the SDK. -/
private def compiler (e : BuildEnv) (p : Inputs Output) (sdk expand libc core grep bash lib : Output) :
    Plan (Output × Output) := do
  let bin ← e.wrapBinutils sdk expand libc p.binutilsX ⟨core, grep, "1010.6", bash⟩
  let cc ← e.wrapClang sdk expand libc bin p.clangX lib p.libcxx p.rt
    ⟨core, grep, llvmVersion, bash⟩ "clang"
  return (cc, bin)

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

def nativeTools := ["autoconf", "automake", "libtool", "gnum4", "perl", "texinfo"]

def plan (dir : StoreDir) (src : Sources) (shared : Stage1.Files) (files : Stage3.Files)
    (wrapperFiles : PkgConfig.Files) (boot : Bootstrap) (p : Inputs Output) :
    Except String (Plan (Except String (Stage3.Inputs Output × List (String × Output)))) := do
  let some lib := p.clangX.select? "lib" | throw "xclang Clang is missing its lib output"
  let some bootLib := boot.clang.select? "lib" | throw "bootstrap Clang is missing its lib output"
  let early := Stage1.packages dir src shared boot
  let names := ["stdenvNoCC", "bashNonInteractive", "file", "updateAutotoolsGnuConfigScriptsHook",
    "pcre2", "coreutils", "zlib", "bison", "pkgconf-lite"]
  let tools ← (early.select ((names ++ nativeTools).map Target.mk)).plan
  return do
    let outputs ← tools
    let [env, bash, file, update, pcre, core, z, bison, pkgconf] := outputs.take names.length
      | return .error "unexpected stage-1 selection"
    let c : Stage1.Context := {src, files := shared, boot}
    let e : BuildEnv := ⟨src, boot.tools, env⟩
    let grep ← Stage3.grep c files update pcre p.iconv1 bash none
    let config ← c.env.gnuConfig boot.guess boot.sub bash
    let loc ← Stage3.locale c.fetchEnv e p.adv1 p.bmake
    let expand ← c.env.expandParams
    let pkg ← PkgConfig.wrap e wrapperFiles pkgconf expand true
    let libc ← e.libSystem
    let wrappers : BuildEnv.WrapperTools := ⟨core, grep, "boot", bash⟩
    let bin ← e.wrapBinutils p.sdk1 expand libc p.binutils1 wrappers
    let cc ← e.wrapClang p.sdk1 expand libc bin boot.clang bootLib boot.libcxx boot.rt wrappers
    let first : Transition := ⟨bash, file, loc, update, config⟩
    let x ← first.make src boot.tools "stage-xclang" (some (cc, p.sdk1)) true
    let xNoCC ← first.make src boot.tools "stage-xclang" none true
    let cx := { c with host := ⟨bash, x, cc, boot.clang, libc, p.sdk1, none⟩ }
    let ex : BuildEnv := ⟨src, bash, xNoCC⟩
    let configX ← cx.env.gnuConfig boot.guess boot.sub
    let updateX ← ex.updateConfig configX
    let fileX ← cx.file updateX (← Stage1.versionCheck ex shared dir core) z
    let locX ← Stage3.locale c.fetchEnv ex p.adv1 p.bmake
    let (ccX, binX) ← compiler ex p p.sdk1 (← cx.env.expandParams) libc core grep bash lib
    let second : Transition := ⟨bash, fileX, locX, updateX, configX⟩
    let regular ← second.make src boot.tools "stage2" (some (ccX, p.sdk1)) true
    let minimal ← second.make src boot.tools "stage2" (some (ccX, p.minimal1)) true
    let noCC ← second.make src boot.tools "stage2" none true
    let e2 : BuildEnv := ⟨src, bash, noCC⟩
    let c2 := { c with host := ⟨bash, regular, ccX, p.clangX, libc, p.sdk1, some 21⟩ }
    let apple := { c2 with host := { c2.host with stdenv := minimal, sdk := p.minimal1 } }
    let libc2 ← e2.libSystem
    let update2 ← e2.updateConfig (← c2.env.gnuConfig boot.guess boot.sub)
    let bash2 ← apple.bash update2 bison binX
    -- xcbuild needs zlib before the full SDK can propagate xcrun.
    let zlib ← apple.zlib
    -- Use the rebuilt shell in ncurses without introducing an SDK cycle.
    let ncEnv ← second.make src boot.tools "stage2" (some (ccX, p.minimal1)) true bash2
    let nc ← ncurses { apple with host := { apple.host with bash := bash2, stdenv := ncEnv } } update2 pkg
    let file2 ← c2.file update2 (← Stage1.versionCheck e2 shared dir core) zlib
    let config2 ← c2.env.gnuConfig boot.guess boot.sub bash2
    let gettext ← c2.gettext update2 bash2 p.iconv
    let loc2 ← Stage3.locale c.fetchEnv e2 p.adv p.bmake
    let (cc2, _) ← compiler e2 p p.sdk2 (← c2.env.expandParams) libc2 core grep bash2 lib
    let next : Stage3.Inputs Output := {
      toBase := p.toBase, bash := bash2, ncurses := nc, zlib, gettext, libSystem := libc2,
      oldCc := cc2, oldSdk := p.sdk2, oldMinimalSDK := p.minimal2,
      oldFile := file2, oldConfig := config2, oldUpdate := update2, oldLocale := loc2 }
    return .ok (next, nativeTools.zip (outputs.drop names.length))

end
end Nixpkgs.Darwin.Stage2
