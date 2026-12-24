module

import MLIR.Examples

open MLIR.Examples

public def main (args : List String) : IO Unit := do
  let text ← match args with
    | [] | ["guarded"] => pure (checkedGuarded.emit "read_or_zero")
    | ["release"] => pure (checkedRelease.emit "release_then_read")
    | ["read"] => pure (checkedRead.emit "read")
    | ["add"] => pure (checkedAdd.emit "wrapping_add")
    | ["quotient"] => pure (checkedQuotient.emit "quotient")
    | ["roundTrip"] => pure (checkedRoundTrip.emit "round_trip")
    | _ => throw (IO.userError "usage: mlirExample [guarded|read|add|quotient|roundTrip|release]")
  IO.print text
