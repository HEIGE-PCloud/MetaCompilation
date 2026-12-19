module

import Nix.ReadOnly
import Nixpkgs.Darwin

open Nix Nixpkgs.Darwin

@[extern "mc_sha256"] private opaque sha256 (b : @& ByteArray) : ByteArray
@[extern "mc_executable"] private opaque executable (p : @& String) : IO Bool

private def sources (ctx : ReadOnly.Context) (root : System.FilePath) : IO Sources := do
  let pkgs := root / "pkgs"
  let mirrors ← IO.ofExcept (ReadOnly.textPath ctx "mirrors-list" mirrorsList)
  let add (file : String) := do
    let path := pkgs / file
    let some name := path.fileName | throw (IO.userError s!"bad source {file}")
    let data ← IO.FS.readBinFile path
    IO.ofExcept (ReadOnly.filePath ctx name data (← executable path.toString))
  Sources.collect add mirrors (← readPackageRemovals pkgs)

public def main (args : List String) : IO Unit := do
  if args == ["--source"] then return ← IO.println (← sourceRoot)
  let (root, trace) ← match args with
    | [root] => pure (root, false)
    | [root, "--trace"] => pure (root, true)
    | _ => throw (IO.userError "usage: bootstrapBench --source | SOURCE [--trace]")
  let ctx : ReadOnly.Context := ⟨← IO.ofExcept (StoreDir.ofRoot root), sha256⟩
  let jobs ← IO.ofExcept (plan (← sources ctx root))
  let handle (job : Recipe) : StateT ReadOnly.State IO Output := do
    let ((output, bytes), state) ← IO.ofExcept ((ReadOnly.compute ctx job).run (← get))
    set state
    if trace then
      IO.println (Lean.Json.arr #[.str (output.drv.val.path ctx.dir), .str bytes]).compress
    return output
  let (result, state) ← (jobs.run handle).run {}
  let b ← IO.ofExcept result
  unless state.size == 27 do throw (IO.userError s!"unexpected closure size {state.size}")
  IO.println (b.stage1.drv.val.path ctx.dir)
