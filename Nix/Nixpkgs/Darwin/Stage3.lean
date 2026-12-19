module

public import Nixpkgs.Darwin.Stage3.Tools

open Nix
namespace Nixpkgs.Darwin.Stage3

private def graph (dir : StoreDir) (c apple : Stage1.Context) (files : Files) (p : Inputs Output)
    (noCC clangLib : Output) (inherited : List (String × Output)) : Graph :=
  let e : BuildEnv := ⟨c.src, p.bash, noCC⟩
  fun key => match key with
  | "stdenvNoCC" => some (.imported noCC)
  | "bashNonInteractive" => some (.imported p.bash)
  | "zlib" => some (.imported p.zlib)
  | "gettext" => some (.imported p.gettext)
  | "cups" => some <| .leaf fun _ => cupsHeaders apple p.resolv
  | "libffi" => some <| .two "autoreconfHook" "texinfo" apple.libffi
  | "locale" => some <| .leaf fun _ => locale c.fetchEnv e p.adv p.bmake
  | "gnugrep" => some <| .recipe ["updateAutotoolsGnuConfigScriptsHook", "pcre2", "perl"]
      fun update pcre perl => grep c files update pcre p.iconv p.bash (some perl)
  | "xar" => some <| .recipe ["autoreconfHook", "openssl", "bzip2", "xz"]
      fun ac ssl bz xz => xar c files ac ssl p.zlib p.xml bz xz
  | "expand-response-params" => some <| .leaf fun _ => c.env.expandParams
  | "bintools" => some <| .recipe ["expand-response-params", "coreutils", "gnugrep"]
      fun expand core grep => e.wrapBinutils p.sdk expand p.libSystem p.binutils ⟨core, grep, "1010.6", p.bash⟩
  | "cc" => some <| .recipe ["expand-response-params", "bintools", "coreutils", "gnugrep"]
      fun expand bin core grep => e.wrapClang p.sdk expand p.libSystem bin p.clang clangLib p.libcxx p.rt
        ⟨core, grep, llvmVersion, p.bash⟩ "clang"
  | _ => match inherited.lookup key with
    | some out => some (.imported out)
    | none => Stage1.graph c dir key

public def plan (dir : StoreDir) (src : Sources) (shared : Stage1.Files) (files : Files)
    (boot : Bootstrap) (p : Inputs Output)
    (inherited : List (String × Output)) : Except String (Plan (Except String Packages)) := do
  let some lib := p.clang.select? "lib" | throw "Clang is missing its lib output"
  return do
    let stdenv ← environment src boot.tools p (some p.oldSdk)
    let noCC ← environment src boot.tools p none
    let minimal ← environment src boot.tools p (some p.oldMinimalSDK)
    let c : Stage1.Context := {
      src, files := shared, boot, host := ⟨p.bash, stdenv, p.oldCc, p.clang, p.libSystem, p.oldSdk, some 21⟩ }
    let apple := { c with host := { c.host with stdenv := minimal, sdk := p.oldMinimalSDK } }
    let g := graph dir c apple files p noCC lib inherited
    match g.schedule ["cups", "bzip2", "coreutils", "gmp", "gnugrep", "pcre2", "libffi", "openssl",
        "xar", "xz", "cc", "file", "gnu-config", "updateAutotoolsGnuConfigScriptsHook", "locale"] with
    | .error err => return .error (toString err)
    | .ok program =>
      let [cups, bzip2, coreutils, gmp, grep, pcre2, ffi, openssl, xar, xz, cc, file, config, update,
           locale] ← program.toPlan | return .error "unexpected stage-3 selection"
      return .ok {
        toInherited := p.toInherited, cups, bzip2, coreutils, gmp, grep, pcre2, ffi,
        openssl, xar, xz, cc, file, config, update, locale, stdenv, noCC }

end Nixpkgs.Darwin.Stage3
