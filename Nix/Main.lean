module

import Nix.Examples.Hello
import Nix.Store

open Nix

public def main (args : List String) : IO Unit := do
  let ["hello", system, bashPath, envPath] := args
    | throw (IO.userError "usage: metacompilation hello SYSTEM BASH_STORE_PATH STDENV_STORE_PATH")
  let dir ← IO.ofExcept (StoreDir.ofRoot bashPath)
  let bash ← IO.ofExcept (StorePath.parse dir bashPath)
  let stdenv ← IO.ofExcept (StorePath.parse dir envPath)
  let result ← (Nix.Examples.hello { system, bash, stdenv }).run (register dir)
  IO.println (result.drv.val.path dir)
