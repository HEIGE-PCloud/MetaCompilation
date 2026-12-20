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
  binaryWrapper : SourceRef
  versionCheck : SourceRef
  zlibPatch : SourceRef
  iconvHook : SourceRef
  perlPatches : List SourceRef
  perlHook : SourceRef
  xcryptPatch : SourceRef
  coreutilsPatch : SourceRef
  findutilsPatch : SourceRef
  opensslPatches : List SourceRef
  bashPatch : SourceRef
  lzipHook : SourceRef
  unifdefPatch : SourceRef
  tzdataHook : SourceRef
  gettextPatches : List SourceRef
  gettextHook : SourceRef
  automakeHook : SourceRef
  autoreconfHook : SourceRef
  bzip2Patches : List SourceRef
  ffiPatches : List SourceRef

def Files.templates {m : Type → Type} [Monad m] (add : String → m SourceRef) : m Files := do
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

def Files.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m Files :=
  templates (fun file => do return .known (← add file))

/-- The build tools advance between stages. Fetches keep the seed environment. -/
structure Host where
  bash : Ref
  stdenv : Ref
  cc : Ref
  clang : Ref
  libSystem : Ref
  sdk : Ref
  clangMajor : Option Nat

structure Context where
  src : Sources
  files : Files
  boot : BootRefs
  host : Host := ⟨boot.tools, boot.stage1, boot.cc, boot.clang, boot.libSystem, boot.toolchain.sdk, none⟩

def Context.fetchEnv (c : Context) : BuildEnv := ⟨c.src, c.boot.tools, c.boot.stage0⟩
def Context.env (c : Context) : BuildEnv := ⟨c.src, c.host.bash, c.host.stdenv⟩

def Context.build (c : Context) (pname version : String) (src : Ref) (fields : Attrs)
    (outputs := ["out"]) (env : Attrs := []) (parallel := true) (outChecks : Attrs := []) :=
  c.env.structured (pname ++ "-" ++ version)
    (package pname version ++ [("src", .str src)] ++ fields) env parallel
    (outputs := outputs) (outChecks := outChecks)

/-- mkDerivation uses getDev for dependency lists. Direct interpolation
(e.g. a tool's executable path) still selects the ordinary output. -/
def inputs (deps : List Ref) : TemplateAttr :=
  paths (deps.map fun o => o.prefer "dev")

def configureBuildHost (flags : List String := []) : Attrs :=
  let triple := "arm64-apple-darwin"
  [("configurePlatforms", strings ["build", "host"]),
   ("configureFlags", strings (flags ++ [s!"--build={triple}", s!"--host={triple}"]))]

def mainProgram (name : String) : Attrs := [("NIX_MAIN_PROGRAM", .str name)]

def sourcePaths (files : List SourceRef) : TemplateAttr := .array (files.map fun (f : SourceRef) => .str f)

def outPlaceholder := "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9"

def patchUname (dir := "build-aux") : TemplateAttr :=
  .str s!"substituteInPlace ./{dir}/config.guess --replace-fail /usr/bin/uname uname\n"

def hardening (disable : String) : Attrs :=
  let flags := ["bindnow", "format", "fortify", "fortify3", "libcxxhardeningfast", "pic",
    "relro", "stackclashprotection", "stackprotector", "strictflexarrays1", "strictoverflow",
    "zerocallusedregs"]
  [("hardeningDisable", strings [disable]),
   ("NIX_HARDENING_ENABLE", .str (String.intercalate " " (flags.erase disable)))]

end
end Nixpkgs.Darwin.Stage1
