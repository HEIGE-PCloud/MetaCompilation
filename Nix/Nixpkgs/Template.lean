module

public import Nixpkgs.Graph

open Nix
namespace Nixpkgs
public section

/-- Position in the declaration array. Extending the same set leaves
existing identities unchanged. Public names are assigned separately. -/
structure PackageId where
  index : Nat
  deriving DecidableEq, Hashable, Repr

/-- A package argument is a reference to a producer, or an output supplied
by a caller who already has that producer (e.g. a standalone stage). -/
inductive Ref where
  | node (key : PackageId)
  | known (value : Output)
  | prefer (producer : Ref) (name : String)
  deriving BEq

instance : Coe Output Ref := ⟨.known⟩

/-- A source is either already in the store or supplied by the caller at evaluation time. -/
inductive SourceRef where
  | known (path : StorePath)
  | file (relative : String)
  | text (name contents : String)
  deriving BEq, Hashable

instance : Coe StorePath SourceRef := ⟨.known⟩

inductive Part where
  | parameter (key : String)
  | text (s : String)
  | source (p : SourceRef)
  | argument (producer : Ref) (required : Option String)
  deriving BEq

structure TemplateString where
  parts : List Part
  deriving BEq

def TemplateString.param (p : String) : TemplateString := ⟨[.parameter p]⟩

instance : Append TemplateString := ⟨fun a b => ⟨a.parts ++ b.parts⟩⟩
instance : Coe String TemplateString := ⟨fun s => ⟨[.text s]⟩⟩
instance : Coe SourceRef TemplateString := ⟨fun p => ⟨[.source p]⟩⟩
instance : Coe StorePath TemplateString := ⟨fun p => ⟨[.source (.known p)]⟩⟩
instance : Coe Ref TemplateString := ⟨fun r => ⟨[.argument r none]⟩⟩

def Ref.ref (r : Ref) (name : String) : TemplateString :=
  ⟨[.argument r (some name)]⟩

macro "pkg!" s:interpolatedStr(term) : term => do
  s.expandInterpolatedStr (← `(TemplateString)) (← `(id (α := TemplateString)))

inductive TemplateAttr where
  | literal (value : Lean.Json)
  | str (value : TemplateString)
  | array (values : List TemplateAttr)
  | obj (fields : List (String × TemplateAttr))
  deriving BEq

structure RecipeTemplate where
  name : String
  system : String
  builder : TemplateString
  args : List TemplateString := []
  env : List (String × TemplateString) := []
  fixed : Option (Method × Hash) := none
  extraOutputs : List String := []
  structuredAttrs : Option (List (String × TemplateAttr)) := none
  deriving BEq

/-- A field compiled against a particular list of input slots. -/
private abbrev Bound (n : Nat) (α : Type) := (Fin n → Output) → α

private def Ref.key? : Ref → Option PackageId
  | .known _ => none
  | .node key => some key
  | .prefer r _ => r.key?

def Ref.resolve (get : PackageId → Except String Output) : Ref → Except String Output
  | .known o => pure o
  | .node key => get key
  | .prefer r name => do
    let o ← r.resolve get
    return (o.select? name).getD o

/-- One slot per local producer. The bound is the arity of this recipe,
independent of how many times an argument occurs in its fields. -/
private structure Slots where
  ids : List PackageId
  unique : ids.Nodup
  positions : Std.HashMap PackageId (Fin ids.length)
  correct : ∀ i : Fin ids.length, positions[ids.get i]? = some i

private def Slots.ofUses (uses : List PackageId) : Slots :=
  let ids := firstUses uses
  let entries : List (PackageId × Fin ids.length) :=
    ids.mapFinIdx fun i key h => (key, ⟨i, h⟩)
  have nd : ids.Nodup := firstUses_nodup uses
  ⟨ids, nd, .ofList entries, by
    intro i
    apply Std.HashMap.getElem?_ofList_of_mem (k := ids.get i) (by simp)
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb lt
      simp only [entries, List.length_mapFinIdx] at ha hb
      have ne := List.pairwise_iff_getElem.mp nd a b ha hb lt
      simpa [entries] using ne
    · exact List.mem_mapFinIdx.mpr ⟨i.val, i.isLt, rfl⟩⟩

private def Ref.link (keys : Slots) : Ref → Except String (Bound keys.ids.length Output)
  | .known o => pure fun _ => o
  | .node key => do
    let some i := keys.positions[key]? | throw s!"no slot for package {key.index}"
    return fun args => args i
  | .prefer r name => do
    let value ← r.link keys
    return fun args =>
      let o := value args
      (o.select? name).getD o

private def Part.link (keys : Slots) : Part → Except String (Bound keys.ids.length BuildString)
  | .parameter p => throw s!"unresolved template parameter {repr p}"
  | .text s => pure fun _ => s
  | .source (.known p) => pure fun _ => p
  | .source _ => throw "source must be resolved before ordinary evaluation"
  | .argument r required => do
    let value ← r.link keys
    return fun args =>
      let o := value args
      match required with
      | none => o
      | some name => o.ref name

private def TemplateString.link (keys : Slots) (s : TemplateString) :
    Except String (Bound keys.ids.length BuildString) := do
  let parts ← s.parts.mapM (Part.link keys)
  return fun args => ⟨parts.flatMap fun part => (part args).parts⟩

private def TemplateAttr.strings : TemplateAttr → List TemplateString
  | .literal _ => []
  | .str s => [s]
  | .array xs => xs.flatMap strings
  | .obj xs => xs.flatMap fun x => x.2.strings
decreasing_by
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    simp_wf
    first | omega | (cases x; rename_i v h; cases v; simp_all; omega)

private def TemplateAttr.link (keys : Slots) :
    TemplateAttr → Except String (Bound keys.ids.length Attr)
  | .literal x => pure fun _ => .literal x
  | .str s => do
    let value ← s.link keys
    return fun args => .str (value args)
  | .array xs => do
    let values ← xs.attach.mapM fun x => link keys x.val
    return fun args => .array (values.map (· args))
  | .obj xs => do
    let fields ← xs.attach.mapM fun x => do
      let value ← link keys x.val.2
      return fun args => (x.val.1, value args)
    return fun args => .obj (fields.map (· args))
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem x.property
    simp_wf
    first | omega | (cases x; rename_i v h; cases v; simp_all; omega)

/-- Shared first-use order for the interpreter and the source generator. -/
def RecipeTemplate.strings (job : RecipeTemplate) : List TemplateString :=
  job.builder :: (job.args ++ job.env.map Prod.snd ++
    (job.structuredAttrs.getD []).flatMap fun x => x.2.strings)

def RecipeTemplate.uses (job : RecipeTemplate) : List PackageId :=
  job.strings.flatMap fun (s : TemplateString) => s.parts.filterMap fun
    | .argument r _ => r.key?
    | _ => none

/-- Multiple named outputs and repeated interpolations use one slot per
producer. Linking resolves names to indices before the first job runs. -/
def RecipeTemplate.node (job : RecipeTemplate) (name : PackageId → Except String String) : Except String Node := do
  link (Slots.ofUses job.uses)
where
  link (keys : Slots) : Except String Node := do
    let builder ← job.builder.link keys
    let args ← job.args.mapM (TemplateString.link keys)
    let env : List (String × Bound keys.ids.length BuildString) ←
      job.env.mapM fun (k, v) => do return (k, ← v.link keys)
    let attrs : Option (List (String × Bound keys.ids.length Attr)) ←
      job.structuredAttrs.mapM fun xs => xs.mapM fun (k, v) => do return (k, ← v.link keys)
    let ids : Vector PackageId keys.ids.length := ⟨keys.ids.toArray, by simp⟩
    let deps ← ids.mapM name
    return ⟨deps.toList, fun values =>
      let inputs : Fin keys.ids.length → Output := fun i => values (i.cast (by simp))
      derivation {
        name := job.name, system := job.system, fixed := job.fixed, extraOutputs := job.extraOutputs
        builder := builder inputs, args := args.map (· inputs)
        env := env.map fun (k, value) => (k, value inputs)
        structuredAttrs := attrs.map fun xs => xs.map fun (k, value) => (k, value inputs) }⟩

end
end Nixpkgs
