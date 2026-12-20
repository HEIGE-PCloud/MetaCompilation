module

import SyntheticModel
import Nixpkgs.Codegen.Lean

open Nixpkgs Synth

private def declareCases (cases : List Case) : Define Unit := do
  for c in cases do
    let files := if c.kind == "sources" then
      (List.range c.n).map (fun i => SourceRef.file (key i)) else []
    let offset := (← get).jobs.size
    Define.inScope c.scope do
      for i in [:c.count] do
        let _ ← Define.recipe (key i) fun _ => c.template files i (c.changed == some i) offset

private def factory (structured : Bool) : Except String String := do
  let recipe := baseRecipe "prototype" (.param "name") (.param "deps") (.param "payload") structured
  let defs := ((Define.recipe "prototype" fun _ => recipe).run {}).2
  Codegen.emitFactory (← Codegen.schedule defs) ["name", "deps", "payload"]

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: generateSynthetic OUTPUT.lean")
  let manifest ← IO.Process.run {cmd := "python3", args := #["-B", "Nix/bench/synthetic.py", "--manifest"]}
  let cases : List Case ← IO.ofExcept ((Lean.Json.parse manifest).bind Lean.fromJson?)
  let defs := ((declareCases cases).run {}).2
  let direct ← IO.ofExcept (Codegen.schedule defs >>= Codegen.emitLean)
  let plain ← IO.ofExcept (factory false)
  let structured ← IO.ofExcept (factory true)
  IO.FS.writeFile output (direct ++ "\npublic def plainRecipe := " ++ plain ++
    "\n\npublic def structuredRecipe := " ++ structured ++ "\n")
