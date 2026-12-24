module

import MLIR.Examples
import MLIR.SSA.Examples

open MLIR.Examples

public def main (args : List String) : IO Unit := do
  let text ← match args with
    | [] | ["guarded"] => pure (checkedGuarded.emit "read_or_zero")
    | ["release"] => pure (checkedRelease.emit "release_then_read")
    | ["read"] => pure (checkedRead.emit "read")
    | ["add"] => pure (checkedAdd.emit "wrapping_add")
    | ["quotient"] => pure (checkedQuotient.emit "quotient")
    | ["roundTrip"] => pure (checkedRoundTrip.emit "round_trip")
    | ["sum"] => pure ((MLIR.SSA.Sum.checked .p64).emit "array_sum")
    | ["sum32"] => pure ((MLIR.SSA.Sum.checked .p32).emit "array_sum32")
    | ["weighted"] => pure (MLIR.SSA.Examples.checkedWeighted.emit "weighted")
    | ["read2d"] => pure (MLIR.SSA.Examples.checkedRead2D.emit "read2d")
    | ["popcount"] => pure (MLIR.SSA.Examples.count.emit "popcount")
    | _ => throw (IO.userError "usage: mlirExample [guarded|read|add|quotient|roundTrip|release|sum|sum32|weighted|read2d|popcount]")
  IO.print text
