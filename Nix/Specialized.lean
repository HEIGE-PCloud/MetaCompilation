module

import BenchSupport
import GeneratedCatalog
import Nixpkgs.Darwin.Sources

open Nix Nixpkgs.Darwin BenchSupport

public def main (args : List String) : IO Unit := do
  if args == ["--list"] then
    for (name, _) in catalog.entries do IO.println name
    return
  let trace := args.getLast? == some "--trace"
  let args := if trace then args.dropLast else args
  let root :: first :: rest := args
    | throw (IO.userError "usage: specialized --list | SOURCE PACKAGE ... [--trace]")
  let dir ← IO.ofExcept (StoreDir.ofRoot root)
  let ctx : ReadOnly.Context := ⟨dir, sha256⟩
  let pkgs := System.FilePath.mk root / "pkgs"
  let state ← IO.mkRef ({} : ReadOnly.State)
  let outputs ← catalog.evaluate {
    file := addFile ctx pkgs
    text := fun name text => IO.ofExcept (ReadOnly.textPath ctx name text)
    parameter := fun
      | "storeDir" => pure dir.path
      | "removePackages" => readPackageRemovals pkgs
      | key => throw (IO.userError s!"unexpected runtime parameter {key}")
    handle := fun job => do
      let (out, next) ← (compute ctx trace job).run (← state.swap {})
      state.set next
      return out
  } (first :: rest)
  IO.println (String.intercalate "," (outputs.map (·.drv.val.path dir)))
