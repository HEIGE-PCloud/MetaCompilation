module

import GeneratedCatalog
import Nixpkgs.Codegen.Interpret
import Nixpkgs.Darwin.Catalog

open Nix Nixpkgs Nixpkgs.Darwin

private def check (condition : Bool) (msg : String) : IO Unit :=
  unless condition do throw (IO.userError msg)

private def path (name : String) : IO StorePath :=
  IO.ofExcept (StorePath.ofBase ("00000000000000000000000000000000-" ++ name))

/-- A fresh identity for every call exposes duplicated or reordered work. -/
private def record (jobs : IO.Ref (Array Recipe)) (r : Recipe) : IO Output := do
  let stem := s!"{(← jobs.get).size}-{r.name}"
  jobs.modify (·.push r)
  let siblings ← r.extraOutputs.mapM fun n => do return (n, ← path (stem ++ "-" ++ n))
  return {drv := ← IO.ofExcept (← path (stem ++ ".drv")).asDrv, out := ← path stem, siblings}

private def test (root : String) : IO Unit := do
  let dir ← IO.ofExcept (StoreDir.parse root)
  let resolve (file : SourceRef) :=
    StorePath.ofDigest (toString (hash (root, file))).toUTF8 "test-source" (by decide)
  let source (f : String) := pure (f := IO) (resolve (.file f))
  let text (name data : String) := pure (f := IO) (resolve (.text name data))
  let removals := "echo 'SDK metadata " ++ root ++ "'\n"
  let src ← Sources.collect source (← text "mirrors-list" mirrorsList) removals
  let files ← FinalFiles.collect source text
  let graph ← IO.ofExcept (finalGraph dir src files)
  let keys := catalog.entries.toList.map Prod.fst
  check (keys.length == 503 && keys.eraseDups == keys) "expected 503 distinct package names"
  let reads ← IO.mkRef (0 : Nat)
  let params ← IO.mkRef (0 : Nat)
  let actual ← IO.mkRef (#[] : Array Recipe)
  let inputs : Codegen.Inputs := {
    parameter := fun key => do
      params.modify (· + 1)
      match key with
      | "storeDir" => pure dir.path
      | "removePackages" => pure removals
      | key => throw (IO.userError s!"unexpected parameter {key}")
    handle := record actual
    file := fun f => do reads.modify (· + 1); source f
    text := fun n s => do reads.modify (· + 1); text n s }
  let ir ← IO.ofExcept (Codegen.schedule catalogDefinitions)
  let order ← IO.ofExcept ((List.range catalogDefinitions.jobs.size).mapM fun i =>
    catalogDefinitions.name ⟨i⟩)
  let env : Codegen.Environment := {
    source := resolve
    parameter := fun k => if k == "storeDir" then dir.path else removals }
  let rejected ← try
      let _ ← catalog.evaluate inputs ["stage1.libpng", "unknown"]
      pure false
    catch _ => pure true
  check (rejected && (← actual.get).isEmpty && (← reads.get) == 0) "invalid selection ran callbacks"
  for (roots, count) in [
      (["stage1.libpng", "stage1.zlib", "stage1.libpng"], 32),
      (["stage4.stdenv"], 503), (order, 503), (keys, 503)] do
    reads.set 0
    params.set 0
    actual.set #[]
    let expected ← IO.mkRef (#[] : Array Recipe)
    let plan ← IO.ofExcept ((graph.compile roots).mapError toString)
    let want ← plan.run (record expected)
    if roots == order then
      let stream ← IO.mkRef #[]
      let result ← (Codegen.interpret ir env).run (record stream)
      check (result == want && (← stream.get) == (← expected.get)) "IR changed the recipe stream"
    let got ← catalog.evaluate inputs roots
    check (got == want) "selected outputs or order changed"
    check ((← actual.get).size == count && (← actual.get) == (← expected.get))
      "generated recipe stream differs from the reference"
    if count == 32 then
      check ((← reads.get) < catalog.sourceCount) "libpng read unrelated inputs"
    else
      check ((← params.get) == 2) "expected one read per text parameter"
      check ((← reads.get) == catalog.sourceCount) "source cache did not share reads"

public def main : IO Unit := do
  test "/nix/store"
  test "/opt/other/store"
  IO.println "All generated Darwin package queries agree with the reference"
