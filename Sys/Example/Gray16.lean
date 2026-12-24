import Sys.Gray
import Sys.Target.MLIR.CLI

/-! Run `./Sys/Example/run Gray16 image.gray16le image.gray8`.
A trailing half-pixel is an error. Complete pixels are retained. -/
open Sys Sys.Target.MLIR

def main : IO Unit := IO.println (CLI.checkedFile none Gray.step Binary.complete)
