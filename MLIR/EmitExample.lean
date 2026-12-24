module

import MLIR.Examples
import MLIR.SSA.Examples
import MLIR.Source.Examples
import MLIR.Source.Reverse

open MLIR.Examples
open MLIR.Source.Mut (compile reverse reverseTwice)

public def main (args : List String) : IO Unit := do
  let text ← match args with
    | [] | ["guarded"] => pure (checkedGuarded.emit "read_or_zero")
    | ["release"] => pure (checkedRelease.emit "release_then_read")
    | ["read"] => pure (checkedRead.emit "read")
    | ["add"] => pure (checkedAdd.emit "wrapping_add")
    | ["quotient"] => pure (checkedQuotient.emit "quotient")
    | ["roundTrip"] => pure (checkedRoundTrip.emit "round_trip")
    | ["sum"] => pure ((MLIR.Source.compile .p64 MLIR.Source.Examples.sum).target.emit "array_sum")
    | ["sum32"] => pure ((MLIR.Source.compile .p32 MLIR.Source.Examples.sum).target.emit "array_sum32")
    | ["foldGuarded"] =>
      pure ((MLIR.Source.compile .p64 MLIR.Source.Examples.guarded).target.emit "guarded_fold")
    | ["foldDivide"] =>
      pure ((MLIR.Source.compile .p64 MLIR.Source.Examples.divideAll).target.emit "divide_fold")
    | ["reverse"] => pure ((compile .p64 reverse).target.emit "reverse_in_place")
    | ["reverse32"] => pure ((compile .p32 reverse).target.emit "reverse_in_place32")
    | ["reverseTwice"] => pure ((compile .p64 reverseTwice).target.emit "reverse_twice")
    | ["memcpy"] => pure ((MLIR.Source.Bytes.compile .p64 MLIR.Source.Bytes.copy).target.emit "copy_bytes")
    | ["memcpy32"] => pure ((MLIR.Source.Bytes.compile .p32 MLIR.Source.Bytes.copy).target.emit "copy_bytes32")
    | ["memmove"] => pure ((MLIR.Source.Bytes.compile .p64 MLIR.Source.Bytes.move).target.emit "move_bytes")
    | ["memmove32"] => pure ((MLIR.Source.Bytes.compile .p32 MLIR.Source.Bytes.move).target.emit "move_bytes32")
    | ["weighted"] => pure (MLIR.SSA.Examples.checkedWeighted.emit "weighted")
    | ["read2d"] => pure (MLIR.SSA.Examples.checkedRead2D.emit "read2d")
    | ["popcount"] => pure (MLIR.SSA.Examples.count.emit "popcount")
    | _ => throw (IO.userError ("usage: mlirExample [guarded|read|add|quotient|roundTrip|release|" ++
      "sum|sum32|foldGuarded|foldDivide|reverse|reverse32|reverseTwice|" ++
      "memcpy|memcpy32|memmove|memmove32|weighted|read2d|popcount]"))
  IO.print text
