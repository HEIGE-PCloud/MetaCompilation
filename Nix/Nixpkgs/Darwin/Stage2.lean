module

public import Nixpkgs.Darwin.Native

open Nix
namespace Nixpkgs.Darwin.Stage2
public section

/-- Build the compiler runtimes with the intermediate Clang. The second
runtime build already uses the same bintools wrapper that stage 2 needs. -/
structure Intermediate where
  transition : Transition
  llvm : LLVM.Results
  rt : Ref
  libcxx : Ref
  cc : Ref
  bin : Ref

def xclang (dir : TemplateString) (src : Sources) (files : BootstrapFiles) (boot : BootRefs)
    (p : Native.Packages) : Define Intermediate := do
  let first := p.transition
  let bash := first.shell
  let x ← first.make src boot.tools "stage-xclang" (some (p.cc, p.sdk)) true
  let noCC ← first.make src boot.tools "stage-xclang" none true
  let c : Stage1.Context := {
    src, files := files.shared, boot, host := ⟨bash, x, p.cc, boot.clang, p.libc, p.sdk, none⟩ }
  let e : BuildEnv := ⟨src, bash, noCC⟩
  let config ← c.env.gnuConfig boot.guess boot.sub
  let update ← e.updateConfig config
  let file ← c.file update (← Stage1.versionCheck e files.shared dir p.core) p.tools.zlib
  let loc ← Stage3.locale c.fetchEnv e p.apple.adv p.bmake
  let wrapper ← Native.makeWrapper e bash (← e.setupHook "die-hook" src.die)
  let inputs : LLVM.Inputs := {
    cmake := p.apple.cmake, ninja := p.python.ninja, meson := p.python.meson, python := p.python.python
    darwinTools := ← Native.darwinTools c files.native, update, zlib := p.tools.zlib
    ncurses := p.tools.ncurses, ffi := p.ffi, xml := p.apple.xml, ssl := p.openssl
    pkgConfig := p.pkg, xar := p.apple.xar, makeWrapper := wrapper }
  let llvm ← LLVM.define c e files.llvm inputs
  let expand ← c.env.expandParams
  let libcxx ← SDK.libcxx e p.sdkSources
  let patch ← Native.patchutils c files.native wrapper p.tools.perl bash
  let (rt, bin) ← LLVM.runtimes c e files.llvm inputs llvm first p.minimal expand p.core p.grep libcxx p.jq patch
  let cc ← e.clangWrapper p.sdk expand bin llvm.clang (llvm.clang.ref "lib")
    (some ⟨p.libc, libcxx, rt, false⟩) ⟨p.core, p.grep, llvmVersion, bash⟩
  return {transition := ⟨bash, file, loc, update, config⟩, llvm, rt, libcxx, cc, bin}

structure Packages where
  transition : Transition
  apple : Apple.Results
  sdk : Ref
  minimal : Ref
  cc : Ref
  libSystem : Ref
  zlib : Ref
  gettext : Ref
  ncurses : Ref

/-- Rebuild the SDK's dependencies with the new Clang. Some tools use the
full previous SDK, others require the minimal one to avoid a cycle. -/
def define (dir : TemplateString) (src : Sources) (files : BootstrapFiles) (boot : BootRefs)
    (p : Native.Packages) (x : Intermediate) : Define Packages := do
  let stage := x.transition
  let regular ← stage.make src boot.tools "stage2" (some (x.cc, p.sdk)) true
  let minimal ← Define.named "minimalStdenv" (stage.make src boot.tools "stage2" (some (x.cc, p.minimal)) true)
  let noCC ← stage.make src boot.tools "stage2" none true
  let c : Stage1.Context := {
    src, files := files.shared, boot
    host := ⟨stage.shell, regular, x.cc, x.llvm.clang, p.libc, p.sdk, some 21⟩ }
  let e : BuildEnv := ⟨src, stage.shell, noCC⟩
  let small := {c with host := {c.host with stdenv := minimal, sdk := p.minimal}}
  let libSystem ← e.libSystem
  let update ← e.updateConfig (← c.env.gnuConfig boot.guess boot.sub)
  let bash ← Define.named "bash" (small.bash update p.tools.bison x.bin)
  let zlib ← Define.named "zlib" small.zlib
  let ncEnv ← Define.named "ncursesStdenv" (stage.make src boot.tools "stage2" (some (x.cc, p.minimal)) true bash)
  let ncurses ← Native.ncurses {small with host := {small.host with bash, stdenv := ncEnv}} update p.pkg
  let file ← c.file update (← Stage1.versionCheck e files.shared dir p.core) zlib
  let config ← Define.named "runtimeConfig" (c.env.gnuConfig boot.guess boot.sub bash)
  let base ← Apple.foundation small e files.apple p.python.meson p.python.ninja p.openssl p.atf p.pkg
  let gettext ← c.gettext update bash base.iconv
  let ac ← e.setupHook "autoreconf-hook" files.shared.autoreconfHook []
    [p.autoconf, p.automake, gettext, p.tools.libtool]
  let die ← e.setupHook "die-hook" src.die
  let wrapper ← Native.makeWrapper e bash die
  let binary ← e.setupHook "make-binary-wrapper-hook" files.shared.binaryWrapper [("cc", pkg!"{x.cc}/bin/cc ")] [die]
  let inputs := { p.tools with
    bash, ncurses, zlib, autoreconfHook := ac, makeBinaryWrapper := binary
    libpng := ← Define.named "libpng" (small.libpng zlib), unifdef := ← c.unifdef, gnused := ← c.gnused update p.tools.perl
    patchutils := ← Native.patchutils c files.native wrapper p.tools.perl bash (some p.python.python) }
  let apple ← Apple.define c small e files.apple base inputs (some p.apple)
  let loc ← Stage3.locale c.fetchEnv e apple.adv p.bmake
  let sdkContext ← SDK.prepare e p.sdkSources p.jq x.llvm.llvm
  let sdk ← SDK.full sdkContext files.sdk apple apple.cups ncurses x.llvm.binutils x.llvm.cctools
  let expand ← c.env.expandParams
  let bin ← e.wrapBinutils sdk expand libSystem x.llvm.binutils ⟨p.core, p.grep, LLVM.cctoolsVersion, bash⟩
  let cc ← e.clangWrapper sdk expand bin x.llvm.clang (x.llvm.clang.ref "lib")
    (some ⟨libSystem, x.libcxx, x.rt, false⟩) ⟨p.core, p.grep, llvmVersion, bash⟩
  return {
    transition := ⟨bash, file, loc, update, config⟩, apple, sdk, minimal := ← Define.named "minimalSDK" (SDK.minimal sdkContext),
    cc, libSystem, zlib, gettext, ncurses}

end
end Nixpkgs.Darwin.Stage2
