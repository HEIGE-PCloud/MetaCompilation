module

import Nix.ReadOnly
import Nixpkgs.Darwin.Final
import Std.Data.TreeMap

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

/-- Test adapter for an open plan. Each row contains only an external producer's
identity, recursive hash and named outputs. No recipe fields cross this boundary. -/
private def external (dir : StoreDir) (key : String) : StateT ReadOnly.State IO Output := do
  let line ← (← IO.getStdin).getLine
  let alias :: path :: digest :: entries := line.trimAscii.toString.splitOn "\t"
    | throw (IO.userError s!"missing external dependency {key}")
  unless alias == key && digest.length == 64 && digest.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError s!"invalid external dependency {key}")
  let drv ← IO.ofExcept ((StorePath.parse dir path).bind StorePath.asDrv)
  let outputs ← entries.mapM fun entry => do
    let [name, value] := entry.splitOn "=" | throw (IO.userError s!"invalid output for {key}")
    return (name, ← IO.ofExcept (StorePath.parse dir value))
  let some out := outputs.lookup "out" | throw (IO.userError s!"missing out for {key}")
  modify fun s => {s with hashes := s.hashes.insert drv.val.base digest}
  return {drv, out, siblings := outputs.filter (·.1 != "out")}

public def main (args : List String) : IO Unit := do
  if args == ["--stage1-targets"] then return ← IO.println (String.intercalate "\n" Stage1.targets)
  if args == ["--stdenv-inputs"] then
    let _ ← Stage2.Inputs.collect (fun key => IO.println key)
    return
  if args == ["--source"] then return ← IO.println (← sourceRoot)
  let trace := args.getLast? == some "--trace"
  let args := if trace then args.dropLast else args
  let finalEnv := args.drop 1 == ["--stdenv"]
  let args := if finalEnv then args.take 1 else args
  let (root, targets) ← match args with
    | [root] => pure (root, [])
    | root :: "--packages" :: target :: rest => pure (root, target :: rest)
    | _ => throw (IO.userError "usage: bootstrapBench --source | --stage1-targets | --stdenv-inputs | SOURCE [--packages NAME ... | --stdenv] [--trace]")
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
  if finalEnv then
    let (prev, state) ← (Stage2.Inputs.collect (external ctx.dir)).run {}
    let files ← FinalFiles.collect (addFile ctx pkgs)
    let jobs ← IO.ofExcept (finalPlan ctx.dir src files prev)
    let (env, _) ← (jobs.run handle).run state
    let [.built drv "out"] := (← IO.ofExcept env).stdenv.inputs | throw (IO.userError "missing stdenv")
    return ← IO.println (drv.val.path ctx.dir)
  let jobs ← IO.ofExcept (plan src)
  let (result, state) ← (jobs.run handle).run {}
  let b ← IO.ofExcept result
  unless state.size == 27 do throw (IO.userError s!"unexpected closure size {state.size}")
  if targets.isEmpty then return ← IO.println (b.stage1.drv.val.path ctx.dir)
  let files ← Stage1.Files.collect (addFile ctx pkgs)
  let packages := Stage1.packages ctx.dir src files b
  let selection ← IO.ofExcept (packages.select (targets.map Nixpkgs.Target.mk)).plan
  let (outputs, _) ← (selection.run handle).run state
  IO.println (String.intercalate "," (outputs.map (·.drv.val.path ctx.dir)))
