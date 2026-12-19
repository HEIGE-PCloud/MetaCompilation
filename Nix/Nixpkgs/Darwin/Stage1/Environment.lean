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
    bashPatch := ← add "shells/bash/pgrp-pipe-5.patch"
  }

structure Context where
  src : Sources
  files : Files
  boot : Bootstrap

def Context.fetchEnv (c : Context) : BuildEnv := ⟨c.src, c.boot.tools, c.boot.stage0⟩
def Context.env (c : Context) : BuildEnv := ⟨c.src, c.boot.tools, c.boot.stage1⟩

def Context.build (c : Context) (pname version : String) (src : Output) (fields : Attrs)
    (outputs := ["out"]) (env : Attrs := []) (parallel := true) (outChecks : Attrs := []) :=
  c.env.structured (pname ++ "-" ++ version)
    (package pname version ++ [("src", .str src)] ++ fields) env parallel
    (outputs := outputs) (outChecks := outChecks)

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
