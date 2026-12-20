module

public import Nix.Recipe

open Nix
namespace Nixpkgs.Codegen
public section

@[expose] def fragment (o : Output) : Option String → Fragment
  | none => .output o
  | some n => match o.select? n with
    | some selected => .output selected
    | none => .context (.missingOutput o.drv n)

/-- Effects supplied by the caller. Files and generated text are requested on demand. -/
structure Inputs where
  file : String → IO StorePath
  text : String → String → IO StorePath
  parameter : String → IO String
  handle : Recipe → IO Output

/-- One cache per query, shared by all selected roots. Generated functions call
their dependencies directly. Only the outermost lookup uses package names. -/
structure Session where
  inputs : Inputs
  outputs : IO.Ref (Array (Option Output))
  sources : IO.Ref (Array (Option StorePath))

private def memo (cache : IO.Ref (Array (Option α))) (i : Nat) (compute : Unit → IO α) : IO α := do
  if let some value := (← cache.get)[i]! then return value
  let value ← compute ()
  cache.modify (·.set! i (some value))
  return value

def Session.produce (s : Session) (i : Nat) (make : Unit → IO Recipe) : IO Output :=
  memo s.outputs i fun _ => do s.inputs.handle (← make ())

def Session.file (s : Session) (i : Nat) (path : String) : IO StorePath :=
  memo s.sources i fun _ => s.inputs.file path

def Session.text (s : Session) (i : Nat) (name data : String) : IO StorePath :=
  memo s.sources i fun _ => s.inputs.text name data

abbrev Entry := String × (Session → IO Output)

structure Catalog where
  entries : Array Entry
  sourceCount : Nat

def Catalog.evaluate (c : Catalog) (inputs : Inputs) (roots : List String) : IO (List Output) := do
  let jobs ← roots.mapM fun name => do
    let some (_, job) := c.entries.binSearch (name, fun _ => throw (IO.userError name))
        (fun a b => a.1 < b.1) | throw (IO.userError s!"unknown package '{name}'")
    pure job
  -- A text parameter can involve parsing SDK metadata. Read each key at most once.
  let params ← IO.mkRef ([] : List (String × String))
  let parameter (key : String) : IO String := do
    if let some value := (← params.get).lookup key then return value
    let value ← inputs.parameter key
    params.modify ((key, value) :: ·)
    return value
  let session : Session := {
    inputs := {inputs with parameter}
    outputs := ← IO.mkRef (Array.replicate c.entries.size none)
    sources := ← IO.mkRef (Array.replicate c.sourceCount none) }
  jobs.mapM (· session)

end
end Nixpkgs.Codegen
