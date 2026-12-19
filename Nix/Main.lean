module

import Nix
import Nixpkgs

open Nix

private def usage := "usage: metacompilation hello [--impure] --expr STDENV_EXPR\n\
  or: metacompilation hello SYSTEM BASH_STORE_PATH STDENV_STORE_PATH\n\
  or: metacompilation eval [--impure] EXPR"

private def runHello (dir : StoreDir) (tools : Nixpkgs.StdEnv) : IO Unit := do
  let result ← (Nixpkgs.hello tools).run (register dir)
  IO.println (result.drv.val.path dir)

public def main (args : List String) : IO Unit := do
  let cmd :: rest := args | throw (IO.userError usage)
  let (impure, params) := match rest with
    | "--impure" :: xs => (true, xs)
    | xs => (false, xs)
  match cmd, params with
  | "hello", ["--expr", expr] =>
    let (dir, value) ← Nix.eval expr {impure, apply := Nixpkgs.StdEnv.project}
    runHello dir (← IO.ofExcept (Nixpkgs.StdEnv.fromValue value))
  | "hello", [system, bashPath, envPath] =>
    let dir ← IO.ofExcept (StoreDir.ofRoot bashPath)
    let bash ← IO.ofExcept (StorePath.parse dir bashPath)
    let stdenv ← IO.ofExcept (StorePath.parse dir envPath)
    runHello dir (.ofPaths system bash stdenv)
  | "eval", [expr] =>
    let (_, value) ← Nix.eval expr {impure}
    IO.println (repr value)
  | _, _ => throw (IO.userError usage)
