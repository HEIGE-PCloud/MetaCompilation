module

import Nix
import Nixpkgs

open Nix

private def usage := "usage: metacompilation PACKAGE... [--impure] --expr STDENV_EXPR\n\
  or: metacompilation PACKAGE... SYSTEM BASH_STORE_PATH STDENV_STORE_PATH\n\
  or: metacompilation bootstrap [PACKAGE...]\n\
  or: metacompilation eval [--impure] EXPR\n\
  packages: hello, zlib, pigz, libpng, optipng"

private def parsePackages (args : List String) :
    IO (List String × Nixpkgs.PackageSet) := do
  let (names, flags) := args.span (!·.startsWith "--")
  if names.isEmpty then throw (IO.userError usage)
  match flags with
  | ["--expr", expr] | ["--impure", "--expr", expr] =>
    return (names, ← Nixpkgs.fromExpr expr (impure := flags.head? == some "--impure"))
  | [] =>
    let envPath :: bashPath :: system :: targets := names.reverse | throw (IO.userError usage)
    if targets.isEmpty then throw (IO.userError usage)
    let dir ← IO.ofExcept (StoreDir.ofRoot bashPath)
    let bash ← IO.ofExcept (StorePath.parse dir bashPath)
    let stdenv ← IO.ofExcept (StorePath.parse dir envPath)
    return (targets.reverse, .ofStdEnv dir (.ofPaths system bash stdenv))
  | _ => throw (IO.userError usage)

public def main (args : List String) : IO Unit := do
  if let "eval" :: rest := args then
    let (impure, params) := match rest with
      | "--impure" :: xs => (true, xs)
      | xs => (false, xs)
    let [expr] := params | throw (IO.userError usage)
    let (_, value) ← Nix.eval expr {impure}
    return ← IO.println (repr value)
  let (names, pkgs) ← match args with
    | "bootstrap" :: names => do
      let (dir, b) ← Nixpkgs.Darwin.bootstrap
      if names.isEmpty then IO.println (b.stage1.drv.val.path dir)
      pure (names, b.packages dir)
    | _ => parsePackages args
  if names.isEmpty then return
  for result in ← (pkgs.select (names.map Nixpkgs.Target.mk)).register do
    IO.println (result.drv.val.path pkgs.dir)
