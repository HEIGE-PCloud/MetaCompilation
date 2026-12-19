module

import Nix.ReadOnly
import Nixpkgs.Darwin.Core

open Nix Nixpkgs.Darwin

@[extern "mc_sha256"] private opaque sha256 (b : @& ByteArray) : ByteArray
@[extern "mc_executable"] private opaque executable (p : @& String) : IO Bool

private partial def sourceTree (path : System.FilePath) : IO ReadOnly.Source := do
  match (← path.symlinkMetadata).type with
  | .dir =>
    let entries := (← path.readDir).toList.mergeSort fun a b => a.fileName <= b.fileName
    return .directory (← entries.mapM fun e => do return (e.fileName, ← sourceTree e.path))
  | .file => return .regular (← IO.FS.readBinFile path) (← executable path.toString)
  | _ => throw (IO.userError s!"unsupported source type at {path}")

private def addFile (ctx : ReadOnly.Context) (root : System.FilePath) (file : String) : IO StorePath := do
  let path := root / file
  let some name := path.fileName | throw (IO.userError s!"bad source {file}")
  IO.ofExcept (ReadOnly.sourcePath ctx name (← sourceTree path))

public def main (args : List String) : IO Unit := do
  if args == ["--source"] then return ← IO.println (← sourceRoot)
  let trace := args.getLast? == some "--trace"
  let args := if trace then args.dropLast else args
  let (root, core, targets) ← match args with
    | [root] => pure (root, false, [])
    | root :: "--packages" :: target :: rest => pure (root, false, target :: rest)
    | root :: "--core" :: names => pure (root, true, if names.isEmpty then Core.targets else names)
    | _ => throw (IO.userError "usage: bootstrapBench --source | SOURCE [--packages NAME ... | --core [NAME ...]] [--trace]")
  let ctx : ReadOnly.Context := ⟨← IO.ofExcept (StoreDir.ofRoot root), sha256⟩
  let pkgs := System.FilePath.mk root / "pkgs"
  let mirrors ← IO.ofExcept (ReadOnly.textPath ctx "mirrors-list" mirrorsList)
  let src ← Sources.collect (addFile ctx pkgs) mirrors (← readPackageRemovals pkgs)
  let handle (job : Recipe) : StateT ReadOnly.State IO Output := do
    let ((output, bytes), state) ← IO.ofExcept ((ReadOnly.compute ctx job).run (← get))
    set state
    if trace then
      IO.println (Lean.Json.arr #[.str (output.drv.val.path ctx.dir), .str bytes]).compress
    return output
  let (packages, state) ← if core then do
    let files ← Stage1.Files.collect (addFile ctx pkgs)
    let catalog ← Core.load ctx.dir (addFile ctx root) fun name contents =>
      IO.ofExcept (ReadOnly.textPath ctx name contents)
    let jobs ← IO.ofExcept (catalog.packages src files)
    let (result, state) ← (jobs.run handle).run {}
    unless state.size == 503 do throw (IO.userError s!"unexpected stdenv closure size {state.size}")
    pure (← IO.ofExcept result, state)
  else do
    let jobs ← IO.ofExcept (plan src)
    let (result, state) ← (jobs.run handle).run {}
    let b ← IO.ofExcept result
    unless state.size == 27 do throw (IO.userError s!"unexpected closure size {state.size}")
    let packages ← if targets.isEmpty then pure (b.packages ctx.dir) else do
      let files ← Stage1.Files.collect (addFile ctx pkgs)
      pure (Stage1.packages ctx.dir src files b)
    pure (packages, state)
  if targets.isEmpty then
    let [.built drv "out"] := packages.tools.stdenv.inputs | throw (IO.userError "missing stdenv")
    return ← IO.println (drv.val.path ctx.dir)
  let selection ← IO.ofExcept (packages.select (targets.map Nixpkgs.Target.mk)).plan
  let (outputs, state) ← (selection.run handle).run state
  if core && targets == Core.targets && state.size != 1439 then
    throw (IO.userError s!"unexpected core closure size {state.size}")
  IO.println (String.intercalate "," (outputs.map (·.drv.val.path ctx.dir)))
