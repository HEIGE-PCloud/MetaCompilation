module

import Nix
import Nixpkgs

open Nix

private def usage := "usage: metacompilation (hello|zlib|pigz) [--impure] --expr STDENV_EXPR\n\
  or: metacompilation (hello|zlib|pigz) SYSTEM BASH_STORE_PATH STDENV_STORE_PATH\n\
  or: metacompilation eval [--impure] EXPR"

private def packagePlan (name : String) : Option (Nixpkgs.StdEnv → Plan Output) :=
  match name with
  | "hello" => some Nixpkgs.hello
  | "zlib" => some Nixpkgs.zlib
  | "pigz" => some fun tools => do
    let zlib ← Nixpkgs.zlib tools
    Nixpkgs.pigz tools zlib
  | _ => none

public def main (args : List String) : IO Unit := do
  let cmd :: rest := args | throw (IO.userError usage)
  let (impure, params) := match rest with
    | "--impure" :: xs => (true, xs)
    | xs => (false, xs)
  if cmd == "eval" then
    let [expr] := params | throw (IO.userError usage)
    let (_, value) ← Nix.eval expr {impure}
    return ← IO.println (repr value)
  let some plan := packagePlan cmd | throw (IO.userError usage)
  let (dir, tools) ← match params with
    | ["--expr", expr] => do
      let (dir, value) ← Nix.eval expr {impure, apply := Nixpkgs.StdEnv.project}
      pure (dir, ← IO.ofExcept (Nixpkgs.StdEnv.fromValue value))
    | [system, bashPath, envPath] => do
      let dir ← IO.ofExcept (StoreDir.ofRoot bashPath)
      let bash ← IO.ofExcept (StorePath.parse dir bashPath)
      let stdenv ← IO.ofExcept (StorePath.parse dir envPath)
      pure (dir, Nixpkgs.StdEnv.ofPaths system bash stdenv)
    | _ => throw (IO.userError usage)
  let result ← (plan tools).run (register dir)
  IO.println (result.drv.val.path dir)
