module

public import Nixpkgs.Darwin.Stage2

open Nix
namespace Nixpkgs.Darwin.Stage3

/-- Rebuild the compiler using the second SDK, then propagate the rebuilt
tools in the final SDK. The runtimes still come from the first LLVM build. -/
public def define (dir : TemplateString) (src : Sources) (files : BootstrapFiles) (boot : BootRefs)
    (native : Native.Packages) (x : Stage2.Intermediate) (p : Stage2.Packages) :
    Define Packages := do
  let stage := p.transition
  let bash := stage.shell
  let stdenv ← stage.make src boot.tools "stage3" (some (p.cc, p.sdk)) false
  let noCC ← stage.make src boot.tools "stage3" none false
  let minimal ← Define.named "minimalStdenv" (stage.make src boot.tools "stage3" (some (p.cc, p.minimal)) false)
  let c : Stage1.Context := {
    src, files := files.shared, boot, host := ⟨bash, stdenv, p.cc, x.llvm.clang, p.libSystem, p.sdk, some 21⟩ }
  let apple := {c with host := {c.host with stdenv := minimal, sdk := p.minimal}}
  let e : BuildEnv := ⟨src, bash, noCC⟩
  let config ← c.env.gnuConfig boot.guess boot.sub
  let update ← e.updateConfig config
  let ac ← Stage1.autoreconf e c.files native.autoconf native.automake p.gettext native.tools.libtool
  let die ← e.setupHook "die-hook" src.die
  let binary ← Stage1.binaryWrapper e c die
  let cups ← cupsHeaders apple p.apple.resolv
  let bzip2 ← c.bzip2 (← c.bzip2Source) ac
  let gmp ← c.gmp native.m4
  let xz ← c.xz
  let coreutils ← Define.named "coreutils" (c.coreutils gmp native.tools.perl xz)
  let pcre2 ← c.pcre2 update
  let grep ← grep c files.apple.stage3 update pcre2 p.apple.iconv bash (some native.tools.perl)
  let ffi ← apple.libffi ac native.texinfo
  let openssl ← c.openssl binary native.tools.perl coreutils
  let xar ← xar c files.apple.stage3 ac openssl p.zlib p.apple.xml bzip2 xz
  let expand ← c.env.expandParams
  let check ← Stage1.versionCheck e c.files dir coreutils
  let file ← c.file update check p.zlib
  let loc ← locale c.fetchEnv e p.apple.adv native.bmake
  let wrapper ← Native.makeWrapper e bash die
  let sysctl ← Apple.sysctl e p.apple.systemCmds
  let tools ← LLVM.define c e files.llvm {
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
  return {
    sdk, cctools := tools.cctools, ld64 := tools.ld64, xml := p.apple.xml, openpam := p.apple.openpam
    xcbuild := p.apple.xcbuild, binutils := tools.binutils, libcxx := x.libcxx, iconv := p.apple.iconv
    resolv := p.apple.resolv, sbuf := p.apple.sbuf, util := p.apple.util, adv := p.apple.adv
    bmake := native.bmake, rt := x.rt, clang := tools.clang, llvm := tools.llvm, tblgen := tools.tblgen
    cmake := p.apple.cmake, ninja := native.python.ninja, bash, ncurses := p.ncurses, gettext := p.gettext
    zlib := p.zlib, libSystem := p.libSystem, cups, bzip2, coreutils, gmp, grep, pcre2, ffi
    openssl, xar, xz, cc, file, config, update, locale := loc, stdenv, noCC }

end Nixpkgs.Darwin.Stage3
