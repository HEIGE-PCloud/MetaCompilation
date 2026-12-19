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
  nativeBuildInputs : List Output := []
  buildInputs : List Output := []
  env : List (String × BuildString) := []

/-- stdenv reads space-separated paths. Keep the selected output of every
producer in the string context until the recipe is lowered. -/
def Package.inputPaths : List Output → BuildString
  | [] => ""
  | [o] => o
  | o :: next :: rest => nix!"{o} {inputPaths (next :: rest)}"

theorem Package.inputPaths_render (deps : List Output) (dir : StoreDir) :
    (inputPaths deps).render dir = String.intercalate " " (deps.map (·.out.path dir)) := by
  induction deps with
  | nil => simp [inputPaths, BuildString.render]
  | cons o rest ih =>
    cases rest with
    | nil => simp [inputPaths, BuildString.render]
    | cons next more =>
      simp only [inputPaths, id_eq, BuildString.render_append, ih,
        List.map_cons, String.intercalate_cons_cons]
      simp [BuildString.render]

theorem Package.inputPaths_inputs (deps : List Output) :
    (inputPaths deps).inputs = deps.map (fun o => Input.built o.drv o.name) := by
  induction deps with
  | nil => rfl
  | cons o rest ih =>
    cases rest with
    | nil => rfl
    | cons next more =>
      simp only [inputPaths, id_eq, BuildString.inputs_append, ih, List.map_cons]
      rfl

def Package.inputEnv (key : String) (deps : List Output) : List (String × BuildString) :=
  if deps.isEmpty then [] else [(key, Package.inputPaths deps)]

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
    ] ++ Package.inputEnv "nativeBuildInputs" pkg.nativeBuildInputs
      ++ Package.inputEnv "buildInputs" pkg.buildInputs ++ pkg.env
  }

end Nixpkgs
