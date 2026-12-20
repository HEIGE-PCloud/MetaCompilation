module

import Nixpkgs.Codegen.Lean
import Nixpkgs.Darwin.Catalog

open Nixpkgs Nixpkgs.Darwin

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: generateCatalog OUTPUT.lean")
  IO.FS.writeFile output (← IO.ofExcept (Codegen.schedule catalogDefinitions >>= Codegen.emitLean))
