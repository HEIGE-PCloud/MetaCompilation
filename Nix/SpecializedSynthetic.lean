module

import SyntheticSupport
import GeneratedSynthetic

open Synth Nix Nixpkgs

-- The workload families have a topologically ordered prefix of live nodes.
-- Catalog and incremental cases each have an unrequested suffix.
private def live (c : Case) : Nat :=
  match c.kind with
  | "catalog" => c.w
  | "incremental" => c.n
  | _ => c.count

private def direct : Run := fun c files handle => do
  let paths := (List.range files.length).map key |>.zip files
  let state ← IO.mkRef (← getThe Stats)
  let roots ← catalog.evaluate {
    handle := fun job => do
      let (o, next) ← (handle job).run (← state.swap {})
      state.set next
      return o
    file := fun k => do
      let some p := paths.lookup k | throw (IO.userError s!"missing file {k}")
      return p
    text := fun _ _ => throw (IO.userError "unexpected text input")
    parameter := fun _ => throw (IO.userError "unexpected parameter")
  } (c.roots.map fun i => c.scope ++ "." ++ key i)
  set (← state.get)
  return (roots, live c)

-- Residual loops retain the scalar workload parameters, including the seed.
-- Each iteration instantiates one of the two generated recipe constructors.
private def loop : Run := fun c files handle => do
  let mut values : Array Output := #[]
  let changed := c.changed
  let make := if c.structured then structuredRecipe else plainRecipe
  for i in [:live c] do
    let refs ← (c.deps i).mapM fun j => do
      let some o := values[j]? | throw (IO.userError s!"missing dependency {j}")
      pure (Fragment.output o)
    let deps : BuildString := ⟨refs.intersperse (.text ":")⟩
    let payload : BuildString := if changed == some i && c.edit != "noop" then "changed"
      else if c.kind == "sources" then ⟨(files.map Fragment.source).intersperse (.text ":")⟩
      else c.payload i
    let name := s!"synth-{c.seed}-{i}"
    let job := { make #v[name, deps, payload] with name }
    let recipe := if c.structured then
        {job with structuredAttrs := some (job.structuredAttrs.getD [] ++
          c.extraAttrs (fun s => .str s) .obj)}
      else if c.kind == "env" then
        {job with env := job.env ++ c.attrs.map (fun (k,v) => (k, (v : BuildString)))}
      else if c.kind == "outputs" then
        let extraOutputs := c.outputNames
        {job with extraOutputs, env := job.env ++ [("outputs", (String.intercalate " " ("out" :: extraOutputs) : BuildString))]}
      else job
    values := values.push (← handle recipe)
  let roots ← c.roots.mapM fun i => do
    let some v := values[i]? | throw (IO.userError s!"missing root {i}")
    pure v
  return (roots, values.size)

public def main (args : List String) : IO Unit := do
  match args with
  | [raw, mode, "direct"] => bench direct [raw, mode]
  | [raw, mode, "loop"] => bench loop [raw, mode]
  | _ => throw (IO.userError "expected workload JSON, mode, and direct or loop")
