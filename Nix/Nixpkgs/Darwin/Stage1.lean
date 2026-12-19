module

public import Nixpkgs.Darwin.Stage1.Bash
public import Nixpkgs.Darwin.Stage1.Compression
public import Nixpkgs.Darwin.Stage1.Coreutils
public import Nixpkgs.Darwin.Stage1.Libraries
public import Nixpkgs.Darwin.Stage1.OpenSSL
public import Nixpkgs.Darwin.Stage1.Perl
public import Nixpkgs.Darwin.Stage1.Tools

open Nix
namespace Nixpkgs.Darwin.Stage1

public def targets : List String := [
  "zlib", "libpng", "gnum4", "xz", "pkgconf-lite", "libiconvReal", "coreutils",
  "gnused", "perl", "findutils", "file", "openssl", "bashNonInteractive"]

private def graph (c : Context) (dir : StoreDir) : Graph :=
  let b := c.boot
  let hook (deps : List String) (make : BuildEnv → Builder deps.length) :=
    Node.recipe ("stdenvNoCC" :: deps) fun env => make ⟨c.src, b.tools, env⟩
  fun key => match key with
  | "stdenvNoCC" => some <| .leaf fun _ =>
      environment c.src b.tools "bootstrap-stage1-stdenv-darwin-no-cc" (some b.toolchain) true
  | "gnu-config" => some <| .leaf fun _ => c.env.gnuConfig b.guess b.sub
  | "updateAutotoolsGnuConfigScriptsHook" => some <| hook ["gnu-config"] fun e config =>
      e.setupHook "update-autotools-gnu-config-scripts-hook" c.src.updateConfig [("gnu_config", config)]
  | "dieHook" => some <| hook [] fun e => e.setupHook "die-hook" c.src.die
  | "makeBinaryWrapper" => some <| hook ["dieHook"] fun e die =>
      e.setupHook "make-binary-wrapper-hook" c.files.binaryWrapper [("cc", nix!"{b.cc}/bin/cc ")] [die]
  | "versionCheckHook" => some <| hook ["coreutils"] fun e coreutils =>
      e.setupHook "version-check-hook" c.files.versionCheck
        [("envCommand", nix!"{coreutils}/bin/env"), ("storeDir", dir.path)]
  | "gnum4" => some <| .leaf fun _ => c.gnum4
  | "pkgconf-lite" => some <| .leaf fun _ => c.pkgconf
  | "xz" => some <| .leaf fun _ => c.xz
  | "zlib" => some <| .leaf fun _ => c.zlib
  | "libpng" => some <| .one "zlib" c.libpng
  | "libiconvReal" => some <| .one "updateAutotoolsGnuConfigScriptsHook" c.libiconv
  | "gmp" => some <| .one "gnum4" c.gmp
  | "perlSource" => some <| .leaf fun _ => Archive.perl.fetch c.fetchEnv
  | "perlMinimal" => some <| .two "perlSource" "zlib" fun src z => c.perl src z none
  | "libxcrypt" => some <| .one "perlMinimal" c.libxcrypt
  | "perl" => some <| .recipe ["perlSource", "zlib", "libxcrypt"] fun src z crypt => c.perl src z (some crypt)
  | "bison" => some <| .two "gnum4" "perl" c.bison
  | "gnused" => some <| .two "updateAutotoolsGnuConfigScriptsHook" "perl" c.gnused
  | "coreutils" => some <| .recipe ["gmp", "perl", "xz"] c.coreutils
  | "findutils" => some <| .two "updateAutotoolsGnuConfigScriptsHook" "coreutils" c.findutils
  | "openssl" => some <| .recipe ["makeBinaryWrapper", "perl", "coreutils"] c.openssl
  | "file" => some <| .recipe ["updateAutotoolsGnuConfigScriptsHook", "versionCheckHook", "zlib"] c.file
  | "bashNonInteractive" => some <| .two "updateAutotoolsGnuConfigScriptsHook" "bison" c.bash
  | _ => none

/-- The pinned Darwin stage-1 collection, selectable and overridable like any package set. -/
public def packages (dir : StoreDir) (src : Sources) (files : Files) (b : Bootstrap) : PackageSet :=
  .ofGraph dir { system, shell := shell b.tools, stdenv := b.stage1 } (graph ⟨src, files, b⟩ dir)

end Nixpkgs.Darwin.Stage1
