module

public import Nixpkgs.Darwin.Stage2

open Nix
namespace Nixpkgs.Darwin.Stage3

private def graph (dir : StoreDir) (c apple : Stage1.Context) (files : Files) (p : Stage2.Packages)
    (noCC : Output) (native : Native.Packages) : Graph :=
  let bash := p.transition.shell
  let e : BuildEnv := ⟨c.src, bash, noCC⟩
  fun key => match key with
  | "stdenvNoCC" => some (.imported noCC)
  | "bashNonInteractive" => some (.imported bash)
  | "zlib" => some (.imported p.zlib)
  | "gettext" => some (.imported p.gettext)
  | "cups" => some <| .leaf fun _ => cupsHeaders apple p.apple.resolv
  | "libffi" => some <| .two "autoreconfHook" "texinfo" apple.libffi
  | "locale" => some <| .leaf fun _ => locale c.fetchEnv e p.apple.adv native.bmake
  | "gnugrep" => some <| .recipe ["updateAutotoolsGnuConfigScriptsHook", "pcre2", "perl"]
      fun update pcre perl => grep c files update pcre p.apple.iconv bash (some perl)
  | "xar" => some <| .recipe ["autoreconfHook", "openssl", "bzip2", "xz"]
      fun ac ssl bz xz => xar c files ac ssl p.zlib p.apple.xml bz xz
  | "expand-response-params" => some <| .leaf fun _ => c.env.expandParams
  | "makeWrapper" => some <| .one "dieHook" (Native.makeWrapper e bash)
  | _ => match native.inherited.lookup key with
    | some out => some (.imported out)
    | none => Stage1.graph c dir key

/-- Rebuild the compiler using the second SDK, then propagate the rebuilt
tools in the final SDK. The runtimes still come from the first LLVM build. -/
public def plan (dir : StoreDir) (src : Sources) (files : BootstrapFiles) (boot : Bootstrap)
    (native : Native.Packages) (x : Stage2.Intermediate) (p : Stage2.Packages) :
    Plan (Except String Packages) := do
  let stage := p.transition
  let bash := stage.shell
  let stdenv ← stage.make src boot.tools "stage3" (some (p.cc, p.sdk)) false
  let noCC ← stage.make src boot.tools "stage3" none false
  let minimal ← stage.make src boot.tools "stage3" (some (p.cc, p.minimal)) false
  let c : Stage1.Context := {
    src, files := files.shared, boot, host := ⟨bash, stdenv, p.cc, x.llvm.clang, p.libSystem, p.sdk, some 21⟩ }
  let apple := {c with host := {c.host with stdenv := minimal, sdk := p.minimal}}
  let g := graph dir c apple files.apple.stage3 p noCC native
  let program ← match g.schedule [
      "cups", "bzip2", "coreutils", "gmp", "gnugrep", "pcre2", "libffi", "openssl", "xar", "xz",
      "expand-response-params", "file", "gnu-config", "updateAutotoolsGnuConfigScriptsHook", "locale",
      "makeWrapper"] with
    | .error err => return .error (toString err)
    | .ok program => pure program
  let [cups, bzip2, coreutils, gmp, grep, pcre2, ffi, openssl, xar, xz, expand, file, config,
       update, loc, wrapper] ← program.toPlan | return .error "unexpected stage-3 selection"
  let e : BuildEnv := ⟨src, bash, noCC⟩
  let sysctl ← Apple.sysctl e p.apple.systemCmds
  let tools ← LLVM.plan dir c e files.llvm {
    cmake := p.apple.cmake, ninja := native.python.ninja, meson := native.python.meson
    python := native.python.python, darwinTools := ← Native.darwinTools c files.native
    update, zlib := p.zlib, ncurses := p.ncurses, ffi, xml := p.apple.xml, ssl := openssl
    pkgConfig := native.pkg, xar, makeWrapper := wrapper
    checks := some (native.python.psutilEnv, sysctl, native.which) }
  let sdkContext ← SDK.prepare e native.sdkSources native.jq tools.llvm
  let sdk ← SDK.full sdkContext files.sdk p.apple cups p.ncurses tools.binutils tools.cctools
  let bin ← e.wrapBinutils sdk expand p.libSystem tools.binutils ⟨coreutils, grep, LLVM.cctoolsVersion, bash⟩
  let cc ← e.clangWrapper sdk expand bin tools.clang (tools.clang.ref "lib")
    (some ⟨p.libSystem, x.libcxx, x.rt, false⟩) ⟨coreutils, grep, llvmVersion, bash⟩
  return .ok {
    sdk, cctools := tools.cctools, ld64 := tools.ld64, xml := p.apple.xml, openpam := p.apple.openpam
    xcbuild := p.apple.xcbuild, binutils := tools.binutils, libcxx := x.libcxx, iconv := p.apple.iconv
    resolv := p.apple.resolv, sbuf := p.apple.sbuf, util := p.apple.util, adv := p.apple.adv
    bmake := native.bmake, rt := x.rt, clang := tools.clang, llvm := tools.llvm, tblgen := tools.tblgen
    cmake := p.apple.cmake, ninja := native.python.ninja, bash, ncurses := p.ncurses, gettext := p.gettext
    zlib := p.zlib, libSystem := p.libSystem, cups, bzip2, coreutils, gmp, grep, pcre2, ffi
    openssl, xar, xz, cc, file, config, update, locale := loc, stdenv, noCC }

end Nixpkgs.Darwin.Stage3
