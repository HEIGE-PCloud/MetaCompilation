module

public import Nixpkgs.Definitions
import all Nixpkgs.Template
public import Nixpkgs.Codegen.Reference

open Nix
namespace Nixpkgs.Codegen

/-- A compiled field uses local argument positions. The surrounding schedule
maps these positions to earlier producer slots. No package names remain here. -/
public inductive Piece (n : Nat) where
  | text (value : String)
  | parameter (key : String)
  | source (file : SourceRef)
  | output (slot : Fin n) (preferences : List String) (required : Option String)

public inductive Field (n : Nat) where
  | literal (value : Lean.Json)
  | str (value : List (Piece n))
  | array (values : List (Field n))
  | obj (values : List (String × Field n))

public structure Job (n : Nat) where
  name : String
  system : String
  builder : List (Piece n)
  args : List (List (Piece n))
  env : List (String × List (Piece n))
  fixed : Option (Method × Hash)
  extraOutputs : List String
  structuredAttrs : Option (List (String × Field n))
  sources : List SourceRef
  params : List String

/-- Recover a static producer ID and a residual program for sibling selection. -/
@[expose] public def producer : Ref → Option (PackageId × Producer)
  | .node id => pure (id, .ident)
  | .known _ => none
  | .prefer ref name => do
    let (id, p) ← producer ref
    return (id, p.thenP (prefer name))

/-- The residual selection agrees with the package set's reference resolver,
including a preferred sibling that is absent. -/
public theorem producer_correct (r : Ref) (key : PackageId) (p : Producer)
    (h : producer r = some (key, p)) (lookup : PackageId → Except String Output) :
    r.resolve lookup = (lookup key).map p.run := by
  induction r generalizing p with
  | known => contradiction
  | node id =>
    simp [producer] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Ref.resolve]
    cases lookup id <;> rfl
  | prefer r n ih =>
    cases he : producer r with
    | none => simp [producer, he] at h
    | some x =>
      obtain ⟨id, q⟩ := x
      simp [producer, he] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Ref.resolve, ih q he]
      cases lookup id <;> rfl

/-- The fused program preserves every fragment produced by the original
reference, including errors deferred to recipe lowering. -/
public theorem resolve_specialized (r : Ref) (key : PackageId) (p : Producer)
    (h : producer r = some (key, p)) (lookup : PackageId → Except String Output)
    (name : Option String) :
    (lookup key).map (specialize p name).eval =
      (r.resolve lookup).map (fun o => (interpolate o name).parts) := by
  rw [producer_correct _ _ _ h]
  cases lookup key with
  | error => rfl
  | ok o => exact congrArg Except.ok (specialize_correct p name o)

private def preferences : Code Γ A → Except String (List String)
  | .arg => pure []
  | .prefer e name => do return (← preferences e) ++ [name]
  | _ => throw "expected a chain of sibling selections"

private def lowerString (slots : Std.HashMap PackageId (Fin n)) (s : TemplateString) :
    Except String (List (Piece n)) :=
  s.parts.mapM fun
    | .text t => pure (.text t)
    | .parameter k => pure (.parameter k)
    | .source (.known _) => throw "source path fixed during generation"
    | .source file => pure (.source file)
    | .argument r name => do
      let some (id, p) := producer r | throw "an imported output needs a runtime binding"
      let some i := slots[id]? | throw s!"unbound producer {id.index}"
      let .single e required := specialize p name | throw "expected a single optimized fragment"
      return .output i (← preferences e) required

private def lowerField (slots : Std.HashMap PackageId (Fin n)) :
    TemplateAttr → Except String (Field n)
  | .literal v => pure (.literal v)
  | .str v => do return .str (← lowerString slots v)
  | .array xs => do return .array (← xs.attach.mapM fun x => lowerField slots x.val)
  | .obj xs => do
    return .obj (← xs.attach.mapM fun x => do return (x.val.1, ← lowerField slots x.val.2))
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem x.property
    simp_wf
    first | omega | (cases x; rename_i v h; cases v; simp_all; omega)

private def link (defs : Definitions) (t : RecipeTemplate) : Except String (Vertex Job) := do
  let ids := firstUses t.uses
  let deps ← ids.mapM defs.name
  let slots := Std.HashMap.ofList (ids.zip (List.finRange deps.length))
  let parts := t.strings.flatMap TemplateString.parts
  let job : Job deps.length := {
    name := t.name, system := t.system, fixed := t.fixed, extraOutputs := t.extraOutputs
    builder := ← lowerString slots t.builder
    args := ← t.args.mapM (lowerString slots)
    env := ← t.env.mapM fun (key, val) => do return (key, ← lowerString slots val)
    structuredAttrs := ← t.structuredAttrs.mapM fun xs =>
      xs.mapM fun (key, val) => do return (key, ← lowerField slots val)
    sources := firstUses (parts.filterMap fun | .source f => some f | _ => none)
    params := firstUses (parts.filterMap fun | .parameter k => some k | _ => none) }
  return ⟨deps, job⟩

/-- Backend-independent compilation of all package declarations. -/
public def schedule (defs : Definitions) : Except String (Graph.ProgramOf Job) := do
  let names ← (List.range defs.jobs.size).mapM fun i => defs.name ⟨i⟩
  let graph ← defs.graphWith (link defs)
  (Graph.scheduleWith graph names).mapError toString

end Nixpkgs.Codegen
