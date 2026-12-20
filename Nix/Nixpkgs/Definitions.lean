module

public import Nixpkgs.Template
public import Std.Data.HashMap

open Nix
namespace Nixpkgs
public section

/-- An index of producers. Declaring a name does not construct its template,
discover its edges or link it to argument slots. -/
structure Definitions where
  scope : String := ""
  jobs : Std.HashMap String (Unit → RecipeTemplate) := {}
  fetches : Std.HashMap String (List (TemplateAttr × Ref)) := {}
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

private def declare (stem : String) (make : Unit → RecipeTemplate) : Define Ref := do
  let i := (← get).counts.getD stem 0 + 1
  let key := if i == 1 then stem else s!"{stem}#{i}"
  modify fun s => {s with jobs := s.jobs.insert key make, counts := s.counts.insert stem i}
  return .node key

/-- Allocate a reference now. Only a graph lookup may run the producer. -/
def recipe (name : String) (make : Unit → RecipeTemplate) : Define Ref := do
  declare ((← get).scope ++ name) make

/-- Intern the fetch request before building its template. A content hash
alone cannot distinguish fetchers with different tools or options. -/
def fetch (name : String) (request : TemplateAttr) (make : Unit → RecipeTemplate) : Define Ref := do
  let bucket := (← get).fetches.getD name []
  if let some (_, r) := bucket.find? (·.1 == request) then return r
  let r ← declare ("fetch." ++ name) make
  modify fun s => {s with fetches := s.fetches.insert name ((request, r) :: bucket)}
  return r

end Define

namespace Definitions

def name (s : Definitions) (key : String) := s.names.getD key key

/-- Validate public names independently of the recipe bodies. -/
def graph (s : Definitions) : Except String Graph := do
  let mut index : Std.HashMap String (Unit → RecipeTemplate) := {}
  for (key, make) in s.jobs do
    let name := s.name key
    if index.contains name then throw s!"duplicate package definition '{name}'"
    index := index.insert name make
  let names := s.names
  return fun key => do
    let some make := index[key]? | return none
    return some (← (make ()).node fun k => names.getD k k)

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
