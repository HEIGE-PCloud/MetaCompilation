module

import Nix
import Nixpkgs

open Nix

private def usage := "usage: metacompilation PACKAGE... [--impure] --expr STDENV_EXPR\n\
  or: metacompilation PACKAGE... SYSTEM BASH_STORE_PATH STDENV_STORE_PATH\n\
  or: metacompilation eval [--impure] EXPR\n\
  packages: hello, zlib, pigz, libpng, optipng"

private def parseTools (args : List String) :
    IO (List String × StoreDir × Nixpkgs.StdEnv) := do
  let (names, flags) := args.span (!·.startsWith "--")
  if names.isEmpty then throw (IO.userError usage)
  match flags with
  | ["--expr", expr] | ["--impure", "--expr", expr] =>
    let (dir, value) ← Nix.eval expr {
      impure := flags.head? == some "--impure", apply := Nixpkgs.StdEnv.project
    }
    return (names, dir, ← IO.ofExcept (Nixpkgs.StdEnv.fromValue value))
  | [] =>
    let envPath :: bashPath :: system :: targets := names.reverse | throw (IO.userError usage)
    if targets.isEmpty then throw (IO.userError usage)
    let dir ← IO.ofExcept (StoreDir.ofRoot bashPath)
    let bash ← IO.ofExcept (StorePath.parse dir bashPath)
    let stdenv ← IO.ofExcept (StorePath.parse dir envPath)
    return (targets.reverse, dir, .ofPaths system bash stdenv)
  | _ => throw (IO.userError usage)

public def main (args : List String) : IO Unit := do
  if let "eval" :: rest := args then
    let (impure, params) := match rest with
      | "--impure" :: xs => (true, xs)
      | xs => (false, xs)
    let [expr] := params | throw (IO.userError usage)
    let (_, value) ← Nix.eval expr {impure}
    return ← IO.println (repr value)
  let (targets, dir, tools) ← parseTools args
  let plan ← IO.ofExcept (((Nixpkgs.packages tools).compile targets).mapError toString)
  for result in ← plan.run (register dir) do
    IO.println (result.drv.val.path dir)
