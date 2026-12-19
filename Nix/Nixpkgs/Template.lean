module

public import Nixpkgs.Graph

open Nix
namespace Nixpkgs
public section

/-- A package argument is a reference to a producer, or an output supplied
by a caller who already has that producer (e.g. a standalone stage). -/
inductive Ref where
  | node (key : String)
  | known (value : Output)
  | prefer (producer : Ref) (name : String)
  deriving BEq

instance : Coe Output Ref := ⟨.known⟩

inductive Part where
  | text (s : String)
  | source (p : StorePath)
  | argument (producer : Ref) (required : Option String)
  deriving BEq

structure TemplateString where
  parts : List Part
  deriving BEq

instance : Append TemplateString := ⟨fun a b => ⟨a.parts ++ b.parts⟩⟩
instance : Coe String TemplateString := ⟨fun s => ⟨[.text s]⟩⟩
instance : Coe StorePath TemplateString := ⟨fun p => ⟨[.source p]⟩⟩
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

private def Ref.key? : Ref → Option String
  | .known _ => none
  | .node key => some key
  | .prefer r _ => r.key?

def Ref.resolve (get : String → Except String Output) : Ref → Except String Output
  | .known o => pure o
  | .node key => get key
  | .prefer r name => do
    let o ← r.resolve get
    return (o.select? name).getD o

private def Ref.link (keys : List String) : Ref → Except String (Bound keys.length Output)
  | .known o => pure fun _ => o
  | .node key => do
    let some i := keys.finIdxOf? key | throw s!"no slot for package {key}"
    return fun args => args i
  | .prefer r name => do
    let value ← r.link keys
    return fun args =>
      let o := value args
      (o.select? name).getD o

private def Part.link (keys : List String) : Part → Except String (Bound keys.length BuildString)
  | .text s => pure fun _ => s
  | .source p => pure fun _ => p
  | .argument r required => do
    let value ← r.link keys
    return fun args =>
      let o := value args
      match required with
      | none => o
      | some name => o.ref name

private def TemplateString.link (keys : List String) (s : TemplateString) :
    Except String (Bound keys.length BuildString) := do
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

private def TemplateAttr.link (keys : List String) :
    TemplateAttr → Except String (Bound keys.length Attr)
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

/-- Multiple named outputs and repeated interpolations use one slot per
producer. Linking resolves names to indices before the first job runs. -/
def RecipeTemplate.node (job : RecipeTemplate) (name : String → String) : Except String Node := do
  let strings := job.builder :: (job.args ++ job.env.map Prod.snd ++
    (job.structuredAttrs.getD []).flatMap fun x => x.2.strings)
  let keys : List String := (strings.flatMap fun (s : TemplateString) => s.parts.filterMap fun
    | .argument r _ => r.key?
    | _ => none).eraseDups
  link keys
where
  link (keys : List String) : Except String Node := do
    let builder ← job.builder.link keys
    let args ← job.args.mapM (TemplateString.link keys)
    let env : List (String × Bound keys.length BuildString) ←
      job.env.mapM fun (k, v) => do return (k, ← v.link keys)
    let attrs : Option (List (String × Bound keys.length Attr)) ←
      job.structuredAttrs.mapM fun xs => xs.mapM fun (k, v) => do return (k, ← v.link keys)
    return ⟨keys.map name, fun values =>
      let inputs : Fin keys.length → Output := fun i => values (i.cast (by simp))
      derivation {
        name := job.name, system := job.system, fixed := job.fixed, extraOutputs := job.extraOutputs
        builder := builder inputs, args := args.map (· inputs)
        env := env.map fun (k, value) => (k, value inputs)
        structuredAttrs := attrs.map fun xs => xs.map fun (k, value) => (k, value inputs) }⟩

end
end Nixpkgs
