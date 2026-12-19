module

import Nix.ReadOnly
import Nixpkgs.Darwin.Stage1

open Nix Nixpkgs.Darwin

@[extern "mc_sha256"] private opaque sha256 (b : @& ByteArray) : ByteArray
@[extern "mc_executable"] private opaque executable (p : @& String) : IO Bool

private def addFile (ctx : ReadOnly.Context) (pkgs : System.FilePath) (file : String) : IO StorePath := do
  let path := pkgs / file
  let some name := path.fileName | throw (IO.userError s!"bad source {file}")
  let data ← IO.FS.readBinFile path
  IO.ofExcept (ReadOnly.filePath ctx name data (← executable path.toString))

public def main (args : List String) : IO Unit := do
  if args == ["--source"] then return ← IO.println (← sourceRoot)
  let trace := args.getLast? == some "--trace"
  let args := if trace then args.dropLast else args
  let (root, targets) ← match args with
    | [root] => pure (root, [])
    | root :: "--packages" :: target :: rest => pure (root, target :: rest)
    | _ => throw (IO.userError "usage: bootstrapBench --source | SOURCE [--packages NAME ...] [--trace]")
  let ctx : ReadOnly.Context := ⟨← IO.ofExcept (StoreDir.ofRoot root), sha256⟩
  let pkgs := System.FilePath.mk root / "pkgs"
  let mirrors ← IO.ofExcept (ReadOnly.textPath ctx "mirrors-list" mirrorsList)
  let src ← Sources.collect (addFile ctx pkgs) mirrors (← readPackageRemovals pkgs)
  let jobs ← IO.ofExcept (plan src)
  let handle (job : Recipe) : StateT ReadOnly.State IO Output := do
    let ((output, bytes), state) ← IO.ofExcept ((ReadOnly.compute ctx job).run (← get))
    set state
    if trace then
      IO.println (Lean.Json.arr #[.str (output.drv.val.path ctx.dir), .str bytes]).compress
    return output
  let (result, state) ← (jobs.run handle).run {}
  let b ← IO.ofExcept result
  unless state.size == 27 do throw (IO.userError s!"unexpected closure size {state.size}")
  if targets.isEmpty then return ← IO.println (b.stage1.drv.val.path ctx.dir)
  let files ← Stage1.Files.collect (addFile ctx pkgs)
  let packages := Stage1.packages ctx.dir src files b
  let selection ← IO.ofExcept (packages.select (targets.map Nixpkgs.Target.mk)).plan
  let (outputs, _) ← (selection.run handle).run state
  IO.println (String.intercalate "," (outputs.map (·.drv.val.path ctx.dir)))
