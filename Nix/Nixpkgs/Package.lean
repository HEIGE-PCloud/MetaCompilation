module

public import Nix.Plan

@[expose] public section

open Nix
namespace Nixpkgs

def fetchurl (name url : String) (hash : Hash) : Plan Output :=
  derivation {
    name
    system := "builtin"
    builder := "builtin:fetchurl"
    fixed := some (.flat, hash)
    env := [("url", url)]
  }

/-- The build platform, shell executable and stdenv root, with dependency context. -/
structure StdEnv where
  system : String
  shell : BuildString
  stdenv : BuildString

def StdEnv.ofPaths (system : String) (bash stdenv : StorePath) : StdEnv :=
  { system, shell := nix!"{bash}/bin/bash", stdenv }

structure Package where
  pname : String
  version : String
  src : Output
  env : List (String × BuildString) := []

def StdEnv.mkDerivation (t : StdEnv) (pkg : Package) : Plan Output :=
  let name := s!"{pkg.pname}-{pkg.version}"
  derivation {
    name
    system := t.system
    builder := t.shell
    args := ["-ec", "source \"$stdenv/setup\"; genericBuild"]
    env := [
      ("name", (name : BuildString)), ("pname", pkg.pname), ("version", pkg.version),
      ("stdenv", t.stdenv), ("src", pkg.src)
    ] ++ pkg.env
  }

end Nixpkgs
