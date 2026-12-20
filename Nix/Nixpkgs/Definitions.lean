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
  jobs : Array (String × (Unit → RecipeTemplate)) := #[]
  fetches : Std.HashMap String (List (TemplateAttr × Ref)) := {}
  counts : Std.HashMap String Nat := {}
  names : Std.HashMap PackageId String := {}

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
  let label := if i == 1 then stem else s!"{stem}#{i}"
  let key : PackageId := ⟨(← get).jobs.size⟩
  modify fun s => {s with jobs := s.jobs.push (label, make), counts := s.counts.insert stem i}
  return .node key

/-- Allocate a reference now. Only a graph lookup may run the producer. -/
def recipe (name : String) (make : Unit → RecipeTemplate) : Define Ref := do
  declare ((← get).scope ++ name) make

/-- Even identical recipe names allocate fresh positions. The entire old
prefix stays addressable when a lazy package set is extended. -/
theorem recipe_fresh (s : Definitions) (name : String) (make : Unit → RecipeTemplate) :
    let (ref, next) := (recipe name make).run s
    ref = .node ⟨s.jobs.size⟩ ∧ next.jobs.size = s.jobs.size + 1 ∧
    next.jobs[s.jobs.size]?.map Prod.snd = some make ∧
    ∀ i : Fin s.jobs.size, next.jobs[i.val]? = s.jobs[i.val]? := by
  have push (label : String) :
      let jobs := s.jobs.push (label, make)
      jobs.size = s.jobs.size + 1 ∧ jobs[s.jobs.size]?.map Prod.snd = some make ∧
      ∀ i : Fin s.jobs.size, jobs[i.val]? = s.jobs[i.val]? := by
    simp [Array.getElem?_push]
    intro i h
    exact (Nat.ne_of_lt i.isLt h).elim
  exact ⟨rfl, push _⟩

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

def name (s : Definitions) (key : PackageId) : Except String String := do
  let some (label, _) := s.jobs[key.index]? | throw s!"unknown package id {key.index}"
  return s.names.getD key label

/-- Public names are the lookup and override boundary. The catalog stores
bounded positions, and looking up a name only forces that producer. -/
def graphWith (s : Definitions) (link : RecipeTemplate → Except String (Vertex β)) :
    Except String (GraphOf β) := do
  let mut index : Std.HashMap String (Fin s.jobs.size) := {}
  for h : i in [:s.jobs.size] do
    let pos : Fin s.jobs.size := ⟨i, h.upper⟩
    let label := s.names.getD ⟨i⟩ s.jobs[pos].1
    if index.contains label then throw s!"duplicate package definition '{label}'"
    index := index.insert label pos
  return fun key => do
    let some pos := index[key]? | return none
    return some (← link (s.jobs[pos].2 ()))

def graph (s : Definitions) : Except String Graph :=
  s.graphWith (·.node s.name)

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
