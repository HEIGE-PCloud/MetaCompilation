module

import BenchSupport
import Nixpkgs.Darwin.Final
import Std.Data.TreeMap

open Nix Nixpkgs.Darwin BenchSupport

public def main (args : List String) : IO Unit := do
  if args == ["--stage1-targets"] then return ← IO.println (String.intercalate "\n" Stage1.targets)
  if args == ["--source"] then return ← IO.println (← sourceRoot)
  let trace := args.getLast? == some "--trace"
  let args := if trace then args.dropLast else args
  let finalEnv := args.drop 1 == ["--stdenv"]
  let args := if finalEnv then args.take 1 else args
  let (root, targets) ← match args with
    | [root] => pure (root, [])
    | root :: "--packages" :: target :: rest => pure (root, target :: rest)
    | _ => throw (IO.userError "usage: bootstrapBench --source | --stage1-targets | SOURCE [--packages NAME ... | --stdenv] [--trace]")
  let ctx : ReadOnly.Context := ⟨← IO.ofExcept (StoreDir.ofRoot root), sha256⟩
  let pkgs := System.FilePath.mk root / "pkgs"
  let mirrors ← IO.ofExcept (ReadOnly.textPath ctx "mirrors-list" mirrorsList)
  let src ← Sources.collect (addFile ctx pkgs) mirrors (← readPackageRemovals pkgs)
  let handle := compute ctx trace
  if finalEnv then
    let files ← FinalFiles.collect (addFile ctx pkgs) fun name text =>
      IO.ofExcept (ReadOnly.textPath ctx name text)
    let jobs ← IO.ofExcept (finalPlan ctx.dir src files)
    let (env, state) ← (jobs.run handle).run {}
    let [.built drv "out"] := (← IO.ofExcept env).stdenv.inputs | throw (IO.userError "missing stdenv")
    unless state.size == 503 do throw (IO.userError s!"unexpected stdenv closure size {state.size}")
    return ← IO.println (drv.val.path ctx.dir)
  if targets.isEmpty then
    let jobs ← IO.ofExcept (plan src)
    let (result, state) ← (jobs.run handle).run {}
    let b ← IO.ofExcept result
    unless state.size == 27 do throw (IO.userError s!"unexpected closure size {state.size}")
    return ← IO.println (b.stage1.drv.val.path ctx.dir)
  let files ← Stage1.Files.collect (addFile ctx pkgs)
  let graph ← IO.ofExcept (stage1Graph ctx.dir src files)
  let selection ← IO.ofExcept ((graph.compile (targets.map ("stage1." ++ ·))).mapError toString)
  let (outputs, _) ← (selection.run handle).run {}
  IO.println (String.intercalate "," (outputs.map (·.drv.val.path ctx.dir)))
