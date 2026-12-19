module

public import Nixpkgs.Darwin.Stage1.Autotools
public import Nixpkgs.Darwin.Stage1.Bash
public import Nixpkgs.Darwin.Stage1.DarwinTools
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
  "gnused", "perl", "findutils", "file", "openssl", "bashNonInteractive", "pcre2", "lzip", "ed",
  "unifdef", "tzdata", "gettext", "libtool", "texinfo", "autoconf", "automake",
  "autoreconfHook", "bzip2", "libffi"]

public def versionCheck (e : BuildEnv) (files : Files) (dir : StoreDir) (core : Output) :=
  e.setupHook "version-check-hook" files.versionCheck
    [("envCommand", nix!"{core}/bin/env"), ("storeDir", dir.path)]

public def graph (c : Context) (dir : StoreDir) : Graph :=
  let b := c.boot
  let hook (deps : List String) (make : BuildEnv → Builder deps.length) :=
    Node.recipe ("stdenvNoCC" :: deps) fun env => make ⟨c.src, c.host.bash, env⟩
  fun key => match key with
  | "stdenvNoCC" => some <| .leaf fun _ =>
      environment c.src b.tools "bootstrap-stage1-stdenv-darwin-no-cc" (some b.toolchain) true
  | "gnu-config" => some <| .leaf fun _ => c.env.gnuConfig b.guess b.sub
  | "updateAutotoolsGnuConfigScriptsHook" => some <| hook ["gnu-config"] BuildEnv.updateConfig
  | "dieHook" => some <| hook [] fun e => e.setupHook "die-hook" c.src.die
  | "makeBinaryWrapper" => some <| hook ["dieHook"] fun e die =>
      e.setupHook "make-binary-wrapper-hook" c.files.binaryWrapper [("cc", nix!"{c.host.cc}/bin/cc ")] [die]
  | "versionCheckHook" => some <| hook ["coreutils"] fun e => versionCheck e c.files dir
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
  | "bashNonInteractive" => some <| .two "updateAutotoolsGnuConfigScriptsHook" "bison" fun update bison => c.bash update bison
  | "pcre2" => some <| .one "updateAutotoolsGnuConfigScriptsHook" c.pcre2
  | "lzip" => some <| .leaf fun _ => c.lzip
  | "ed" => some <| .two "lzip" "bashNonInteractive" c.ed
  | "unifdef" => some <| .leaf fun _ => c.unifdef
  | "tzdata" => some <| .one "bashNonInteractive" c.tzdata
  | "gettext" => some <| .recipe
      ["updateAutotoolsGnuConfigScriptsHook", "bashNonInteractive", "libiconvReal"] c.gettext
  | "libtool" => some <| .recipe
      ["updateAutotoolsGnuConfigScriptsHook", "gnum4", "file", "bashNonInteractive"] c.libtool
  | "texinfo" => some <| .recipe
      ["updateAutotoolsGnuConfigScriptsHook", "bashNonInteractive", "gettext", "perl"] c.texinfo
  | "autoconf" => some <| .recipe ["gnum4", "perl", "texinfo"] c.autoconf
  | "automake" => some <| .recipe ["updateAutotoolsGnuConfigScriptsHook", "autoconf", "perl"] c.automake
  | "autoreconfHook" => some <| hook ["autoconf", "automake", "gettext", "libtool"] fun e ac am gt lt =>
      e.setupHook "autoreconf-hook" c.files.autoreconfHook [] [ac, am, gt, lt]
  | "bzip2Source" => some <| .leaf fun _ => c.bzip2Source
  | "bzip2" => some <| .two "bzip2Source" "autoreconfHook" fun src hook => c.bzip2 src hook
  | "libffi" => some <| .two "autoreconfHook" "texinfo" c.libffi
  | _ => none

/-- The pinned Darwin stage-1 collection, selectable and overridable like any package set. -/
public def packages (dir : StoreDir) (src : Sources) (files : Files) (b : Bootstrap) : PackageSet :=
  .ofGraph dir { system, shell := shell b.tools, stdenv := b.stage1 } (graph {src, files, boot := b} dir)

end Nixpkgs.Darwin.Stage1
