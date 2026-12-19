module

public import Nixpkgs.Darwin

open Nix
namespace Nixpkgs.Darwin.Stage1
public section

/-- Stage 1 still fetches archives with the stage 0 tools. -/
structure Archive where
  name : String
  urls : List String
  hash : Hash

def Archive.fetch (a : Archive) (env : BuildEnv) := env.fetch a.name a.urls a.hash

def Archive.tarball (base name version ext : String) (hash : Hash) : Archive :=
  let file := s!"{name}-{version}.tar.{ext}"
  ⟨file, [s!"{base}/{file}"], hash⟩

def Archive.gnu (name version ext : String) (hash : Hash) : Archive :=
  tarball s!"mirror://gnu/{name}" name version ext hash

structure Files where
  binaryWrapper : StorePath
  versionCheck : StorePath
  zlibPatch : StorePath
  iconvHook : StorePath
  perlPatches : List StorePath
  perlHook : StorePath
  xcryptPatch : StorePath
  coreutilsPatch : StorePath
  findutilsPatch : StorePath
  opensslPatches : List StorePath
  bashPatch : StorePath
  lzipHook : StorePath
  unifdefPatch : StorePath
  tzdataHook : StorePath
  gettextPatches : List StorePath
  gettextHook : StorePath
  automakeHook : StorePath
  autoreconfHook : StorePath
  bzip2Patches : List StorePath
  ffiPatches : List StorePath

def Files.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m Files := do
  let lib file := add ("development/libraries/" ++ file)
  let perl file := add ("development/interpreters/perl/" ++ file)
  return {
    binaryWrapper := ← add "by-name/ma/makeBinaryWrapper/make-binary-wrapper.sh"
    versionCheck := ← add "by-name/ve/versionCheckHook/hook.sh"
    zlibPatch := ← lib "zlib/mingw-shared.patch"
    iconvHook := ← lib "libiconv/setup-hook.sh"
    perlPatches := ← ["no-sys-dirs.patch", "CVE-2026-15534-1.patch",
      "CVE-2026-15534-2.patch", "cpp-precomp.patch"].mapM perl
    perlHook := ← perl "setup-hook.sh"
    xcryptPatch := ← lib "libxcrypt/fix-symver-on-non-elf.patch"
    coreutilsPatch := ← add "by-name/co/coreutils/only_quote_env_and_printenv_when_outputting_to_tty.patch"
    findutilsPatch := ← add "by-name/fi/findutils/no-install-statedir.patch"
    opensslPatches := ← ["nix-ssl-cert-file.patch", "openssl-disable-kernel-detection.patch",
      "use-etc-ssl-certs.patch"].mapM fun f => lib ("openssl/3.5/" ++ f)
    lzipHook := ← add "by-name/lz/lzip/lzip-setup-hook.sh"
    unifdefPatch := ← add "by-name/un/unifdef/unifdef-fix-build-with-gcc15.patch"
    tzdataHook := ← add "by-name/tz/tzdata/tzdata-setup-hook.sh"
    gettextPatches := ← ["absolute-paths.diff", "0001-msginit-Do-not-use-POT-Creation-Date.patch"].mapM
      fun f => lib ("gettext/" ++ f)
    gettextHook := ← lib "gettext/gettext-setup-hook.sh"
    automakeHook := ← add "by-name/au/automake/setup-hook.sh"
    autoreconfHook := ← add "by-name/au/autoreconfHook/autoreconf.sh"
    bzip2Patches := ← ["CVE-2026-42250.patch", "bzip2-1.0.6.2-autoconfiscated.patch"].mapM
      fun f => add ("by-name/bz/bzip2/patches/" ++ f)
    ffiPatches := ← ["fix-tramponline-memory-leak.patch", "automake-1.18.patch"].mapM
      fun f => add ("os-specific/darwin/by-name/li/libffi/patches/" ++ f)
    bashPatch := ← add "shells/bash/pgrp-pipe-5.patch"
  }

/-- The build tools advance between stages. Fetches keep the seed environment. -/
structure Host where
  bash : Output
  stdenv : Output
  cc : Output
  clang : Output
  libSystem : Output
  sdk : Output
  clangMajor : Option Nat

structure Context where
  src : Sources
  files : Files
  boot : Bootstrap
  host : Host := ⟨boot.tools, boot.stage1, boot.cc, boot.clang, boot.libSystem, boot.toolchain.sdk, none⟩

def Context.fetchEnv (c : Context) : BuildEnv := ⟨c.src, c.boot.tools, c.boot.stage0⟩
def Context.env (c : Context) : BuildEnv := ⟨c.src, c.host.bash, c.host.stdenv⟩

def Context.build (c : Context) (pname version : String) (src : Output) (fields : Attrs)
    (outputs := ["out"]) (env : Attrs := []) (parallel := true) (outChecks : Attrs := []) :=
  c.env.structured (pname ++ "-" ++ version)
    (package pname version ++ [("src", .str src)] ++ fields) env parallel
    (outputs := outputs) (outChecks := outChecks)

/-- mkDerivation uses getDev for dependency lists. Direct interpolation
(e.g. a tool's executable path) still selects the ordinary output. -/
def inputs (deps : List Output) : Attr :=
  paths (deps.map fun o => (o.select? "dev").getD o)

def configureBuildHost (flags : List String := []) : Attrs :=
  let triple := "arm64-apple-darwin"
  [("configurePlatforms", strings ["build", "host"]),
   ("configureFlags", strings (flags ++ [s!"--build={triple}", s!"--host={triple}"]))]

def mainProgram (name : String) : Attrs := [("NIX_MAIN_PROGRAM", .str name)]

def sourcePaths (files : List StorePath) : Attr := .array (files.map fun (f : StorePath) => .str f)

def outPlaceholder := "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9"

def patchUname (dir := "build-aux") : Attr :=
  .str s!"substituteInPlace ./{dir}/config.guess --replace-fail /usr/bin/uname uname\n"

def hardening (disable : String) : Attrs :=
  let flags := ["bindnow", "format", "fortify", "fortify3", "libcxxhardeningfast", "pic",
    "relro", "stackclashprotection", "stackprotector", "strictflexarrays1", "strictoverflow",
    "zerocallusedregs"]
  [("hardeningDisable", strings [disable]),
   ("NIX_HARDENING_ENABLE", .str (String.intercalate " " (flags.erase disable)))]

end
end Nixpkgs.Darwin.Stage1
