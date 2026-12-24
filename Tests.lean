module

import Lean
import MLIR.Tests
import Sys
import Sys.Target.MLIR.Tests
import Sys.Target.MLIR.Examples
import Sys.Tests
import Nix.Tests

-- Check the actual imports loaded by Lean, including transitive dependencies.
-- Keeping this check at the repository root leaves both languages independent.
open Lean in
run_cmd do
  let header := (← getEnv).header
  for name in header.moduleNames, data in header.moduleData do
    let shared := (`MetaCompilation).isPrefixOf name
    let frontend := (`Sys).isPrefixOf name && !(`Sys.Target).isPrefixOf name
    for dep in data.imports do
      let target := (`MLIR).isPrefixOf dep.module || (`Sys.Target).isPrefixOf dep.module
      if ((shared || frontend) && target) ||
          ((shared || (`MLIR).isPrefixOf name) && (`Sys).isPrefixOf dep.module) then
        throwError "unexpected dependency from {name} to {dep.module}"

/-- The two embedded languages run their checks at elaboration time.
Forward the optional command-line tests to the Nix runner. -/
public def main (args : List String) : IO Unit := Nix.runTests args
