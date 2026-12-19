module

public import Nixpkgs.Darwin.Stage4.GNU
public import Nixpkgs.Darwin.Stage4.LLVM

open Nix
namespace Nixpkgs.Darwin.Stage4

/-- The stage-4 overrides in stdenv/darwin/default.nix. Shared recipes are
instantiated with the current shell, compiler and SDK. -/
private def graph (dir : StoreDir) (c : Stage1.Context) (files : Files) (p : Previous)
    (clangLib : Output) : Graph :=
  let noCC (deps : List String) (make : BuildEnv → Builder deps.length) :=
    Node.recipe ("stdenvNoCC" :: deps) fun env => make ⟨c.src, p.bash, env⟩
  fun key => match key with
  | "stdenvNoCC" => some <| .leaf fun _ => environment c.src c.boot.tools p true
  | "coreutils" => some (.imported p.coreutils)
  | "bashNonInteractive" => some (.imported p.bash)
  | "xz" => some (.imported p.xz)
  | "zlib" => some (.imported p.zlib)
  | "gettext" => some (.imported p.gettext)
  | "locale" => some <| noCC [] fun e => Stage3.locale c.fetchEnv e p.adv p.bmake
  | "diffutils" => some <| .recipe ["updateAutotoolsGnuConfigScriptsHook", "xz", "coreutils"]
      (diffutils c files)
  | "gzip" => some <| .two "updateAutotoolsGnuConfigScriptsHook" "bashNonInteractive" (gzip c files)
  | "patch" => some <| .two "autoreconfHook" "ed" (patch c)
  | "gnutar" => some <| .recipe ["autoreconfHook", "versionCheckHook", "gettext"] (tar c files)
  | "gawk" => some <| .recipe ["autoreconfHook", "texinfo", "locale"] (awk c files)
  | "gnumake" => some <| .recipe ["autoreconfHook", "pkg-config", "texinfo", "versionCheckHook"]
      (make c files)
  | "expand-response-params" => some <| .leaf fun _ => c.env.expandParams
  | "pkg-config-unwrapped" => some <| .leaf fun _ => PkgConfig.unwrapped c files.pkgConfig p.iconv
  | "pkg-config" => some <| noCC ["pkg-config-unwrapped", "expand-response-params"]
      fun e => PkgConfig.wrap e files.pkgWrapper
  | "lld" => some <| .leaf fun _ => lld c files p
  | "llvm-binutils" => some <| noCC ["lld"] fun e => llvmBinutils e p.llvm
  | "bintools" => some <| noCC ["expand-response-params", "coreutils"] fun e expand core =>
      e.wrapBinutils p.sdk expand p.libSystem p.binutils ⟨core, p.grep, "1010.6", p.bash⟩
  | "cc" => some <| noCC ["expand-response-params", "bintools", "coreutils"] fun e expand bin core =>
      e.wrapClang p.sdk expand p.libSystem bin p.clang clangLib p.libcxx p.rt
        ⟨core, p.grep, llvmVersion, p.bash⟩ "clang"
  | _ => Stage1.graph c dir key

/-- Build the final stdenv given the preceding package set. Only the output
identities of stage 3 are required, never its derivation arguments. -/
public def plan (dir : StoreDir) (src : Sources) (shared : Stage1.Files) (files : Files)
    (boot : Bootstrap) (p : Previous) : Except String (Plan (Except String StdEnv)) := do
  let some lib := p.clang.select? "lib" | throw "stage-3 Clang is missing its lib output"
  return do
    let env ← environment src boot.tools p
    let c : Stage1.Context := {
      src, files := shared, boot, host := ⟨p.bash, env, p.cc, p.clang, p.libSystem, p.sdk, some 21⟩ }
    let program ← match (graph dir c files p lib).schedule [
      "cc", "bintools", "expand-response-params", "llvm-binutils", "lld", "locale",
      "updateAutotoolsGnuConfigScriptsHook", "gnu-config", "findutils", "diffutils",
      "gnused", "gawk", "gnutar", "gzip", "gnumake", "patch", "file", "ed"] with
      | .error err => return .error (toString err)
      | .ok program => pure program
    let [cc, bin, expand, llvmBin, ld, loc, update, config, find, diff, sed, awk, tar,
         gzip, make, patch, file, ed] ← program.toPlan | return .error "unexpected stage-4 selection"
    let result ← stdenv src boot.tools p
      ⟨cc, bin, expand, llvmBin, ld, loc, update, config, find, diff, sed, awk, tar,
       gzip, make, patch, file, ed⟩
    return .ok {system, shell := shell p.bash, stdenv := result}

end Nixpkgs.Darwin.Stage4
