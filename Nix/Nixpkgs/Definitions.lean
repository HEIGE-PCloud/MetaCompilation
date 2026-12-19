module

public import Nixpkgs.Template
public import Std.Data.HashMap

open Nix
namespace Nixpkgs
public section

/-- Entries are recipe templates, never evaluated outputs. Separate namespaces
allow the same package to be instantiated against different toolchains. -/
structure Definitions where
  scope : String := ""
  jobs : Std.HashMap String RecipeTemplate := {}
  fetches : Std.HashMap String (List (RecipeTemplate × Ref)) := {}
  counts : Std.HashMap String Nat := {}
  names : Std.HashMap String String := {}

abbrev Define := StateM Definitions

namespace Define

def inScope (scope : String) (body : Define α) : Define α := do
  let saved := (← get).scope
  modify fun s => {s with scope := saved ++ scope ++ "."}
  let result ← body
  modify fun s => {s with scope := saved}
  return result

/-- Supply an attribute name for a result, independently of its derivation
name. Consumers can use the returned reference before names are linked. -/
def named (name : String) (body : Define Ref) : Define Ref := do
  let scope := (← get).scope
  let ref ← body
  if let .node key .. := ref then
    modify fun s => {s with names := s.names.insertIfNew key (scope ++ name)}
  return ref

/-- Intern identical fixed-output recipes across scopes. Matching only the
content hash would conflate fetches made by different toolchains. -/
def recipe (job : RecipeTemplate) : Define Ref := do
  let state ← get
  let fixed := job.fixed.isSome
  let bucket := if fixed then state.fetches.getD job.name [] else []
  if let some (_, r) := bucket.find? (·.1 == job) then return r
  let stem := (if fixed then "fetch." else state.scope) ++ job.name
  let i := state.counts.getD stem 0 + 1
  let key := if i == 1 then stem else s!"{stem}#{i}"
  let ref := Ref.node key
  modify fun s => {s with jobs := s.jobs.insert key job
                          counts := s.counts.insert stem i
                          fetches := if fixed then s.fetches.insert job.name ((job, ref) :: bucket)
                                     else s.fetches}
  return ref

end Define

namespace Definitions

def name (s : Definitions) (key : String) := s.names.getD key key

def graph (s : Definitions) : Except String Graph := do
  let mut nodes : Std.HashMap String Node := {}
  for (key, job) in s.jobs do
    let name := s.name key
    if nodes.contains name then throw s!"duplicate package definition '{name}'"
    nodes := nodes.insert name (← job.node s.name)
  return fun k => nodes[k]?

end Definitions

/-- Return a typed projection of a single-root schedule. Reject incomplete
producer results before passing them on to any consumer. -/
def Graph.project (g : Graph) (root : String)
    (pick : (String → Except String Output) → Except String α) :
    Except String (Plan (Except String α)) := do
  let program ← (g.schedule [root]).mapError toString
  let jobs := program.schedule.emit fun values =>
    pure (program.schedule.foldOutputs values ({} : Std.HashMap String Output) Std.HashMap.insert)
  return ExceptT.run do
    let values ← jobs.run fun job => do
      let out ← liftM (derivation job)
      for name in job.extraOutputs do
        if (out.select? name).isNone then throw s!"{job.name} is missing its {name} output"
      return out
    ofExcept <| pick fun key => do
      let some o := values[key]? | throw s!"{key} is unreachable from {root}"
      return o

end
end Nixpkgs
