module

public import Nixpkgs.Darwin.Stage4.GNU
public import Nixpkgs.Darwin.Stage4.LLVM

open Nix
namespace Nixpkgs.Darwin.Stage4

/-- Inherit the stage-3 compiler, SDK and core tools. Rebuild the remaining
GNU tools and wrappers against them, then declare the final environment. -/
public def define (dir : TemplateString) (src : Sources) (shared : Stage1.Files) (files : Files)
    (boot : BootRefs) (p : Previous) : Define Ref := do
  let env ← environment src boot.tools p
  let noCC ← environment src boot.tools p true
  let e : BuildEnv := ⟨src, p.bash, noCC⟩
  let c : Stage1.Context := {
    src, files := shared, boot, host := ⟨p.bash, env, p.cc, p.clang, p.libSystem, p.sdk, some 21⟩ }
  let config ← c.env.gnuConfig boot.guess boot.sub
  let update ← e.updateConfig config
  let loc ← Stage3.locale c.fetchEnv e p.adv p.bmake
  let check ← Stage1.versionCheck e shared dir p.coreutils
  let file ← c.file update check p.zlib
  let m4 ← c.gnum4
  let perl ← Stage1.perlPackages c p.zlib
  let texinfo ← c.texinfo update p.bash p.gettext perl
  let autoconf ← c.autoconf m4 perl texinfo
  let automake ← c.automake update autoconf perl
  let libtool ← c.libtool update m4 file p.bash
  let ac ← Stage1.autoreconf e shared autoconf automake p.gettext libtool
  let find ← c.findutils update p.coreutils
  let diff ← diffutils c files update p.xz p.coreutils
  let sed ← c.gnused update perl
  let awk ← awk c files ac texinfo loc
  let tar ← tar c files ac check p.gettext
  let gzip ← gzip c files update p.bash
  let ed ← c.ed (← c.lzip) p.bash
  let patch ← patch c ac ed
  let expand ← c.env.expandParams
  let pkg ← PkgConfig.unwrapped c files.pkgConfig p.iconv
  let wrapper ← PkgConfig.wrap e files.pkgWrapper pkg expand
  let make ← make c files ac wrapper texinfo check
  let ld ← lld c files p
  let llvmBin ← llvmBinutils e p.llvm ld
  let bin ← e.wrapBinutils p.sdk expand p.libSystem p.binutils ⟨p.coreutils, p.grep, "1010.6", p.bash⟩
  let cc ← e.wrapClang p.sdk expand p.libSystem bin p.clang (p.clang.ref "lib") p.libcxx p.rt
    ⟨p.coreutils, p.grep, llvmVersion, p.bash⟩ "clang"
  Define.named "stdenv" <| stdenv src boot.tools p
    ⟨cc, bin, expand, llvmBin, ld, loc, update, config, find, diff, sed, awk, tar,
     gzip, make, patch, file, ed⟩

end Nixpkgs.Darwin.Stage4
