module

public import Nixpkgs.Darwin.Apple.Libraries
public import Nixpkgs.Darwin.Apple.BuildTools

open Nix
namespace Nixpkgs.Darwin.Apple

/-- SDK dependencies use the minimal bootstrap environment to avoid introducing
a cycle via xcbuild. The second pass inherits the first pass's native tools. -/
public def plan (_dir : StoreDir) (c apple : Stage1.Context) (noCC : BuildEnv)
    (files : Files) (base : Foundation) (p : Inputs) (early : Option Results) : Plan Results := do
  let tools := base.toTools
  let h ← HeaderSources.fetch c.fetchEnv
  let util ← libutil apple noCC files tools h.xnu
  let resolv ← libresolv apple noCC files tools h.libc
  let cups ← Stage3.cupsHeaders apple resolv
  let sbuf ← libsbuf apple files tools
  let xml ← libxml2 apple noCC files base p
  let openpam ← openpam c p.autoreconfHook base.pkgConfig
  let systemCmds ← systemCommands apple noCC files tools p h util openpam
  let adv ← advancedCommands apple noCC files tools p h (← libxo c p)
  let (cmake, xar, pbzx) ← match early with
    | some prev => pure (prev.cmake, prev.xar, prev.pbzx)
    | none => do
      let cmake ← cmakeMinimal c noCC files base p systemCmds adv
      let xar ← Stage3.xar c files.stage3 p.autoreconfHook base.openssl p.zlib xml p.bzip2 p.xz
      pure (cmake, xar, ← pbzx c files p.xz xar)
  let xcbuild ← xcbuild apple files p base.ninja cmake xml
  return {
    adv, iconv := base.iconv, cmake, xcbuild, xml, openpam, resolv, sbuf, util,
    cups, xar, pbzx, systemCmds, xcodeHook := base.xcodeHook}

end Nixpkgs.Darwin.Apple
