module

public import MetaCompilation
public import Nix.Derivation

@[expose] public section

namespace Nix

/-- The producer is needed even when its output has not been built yet. -/
structure Output where
  drv : DrvPath
  name : String := "out"
  out : StorePath
  deriving DecidableEq, Repr

inductive Input where
  | source (root : StorePath)
  | built (output : Output)
  deriving DecidableEq, Repr

inductive Fragment where
  | text (value : String)
  | ref (input : Input)
  deriving DecidableEq, Repr

structure BuildString where
  parts : List Fragment
  deriving Repr

namespace BuildString

instance : Append BuildString := ⟨fun a b => ⟨a.parts ++ b.parts⟩⟩
instance : Coe String BuildString := ⟨fun s => ⟨[.text s]⟩⟩
instance : Coe StorePath BuildString := ⟨fun p => ⟨[.ref (.source p)]⟩⟩
instance : Coe Output BuildString := ⟨fun p => ⟨[.ref (.built p)]⟩⟩

def render (s : BuildString) (dir : StoreDir) : String :=
  String.join <| s.parts.map fun
    | .text t => t
    | .ref (.source p) => p.path dir
    | .ref (.built o) => o.out.path dir

def inputs (s : BuildString) : List Input :=
  s.parts.filterMap fun
    | .text _ => none
    | .ref i => some i

@[simp] theorem render_append (dir : StoreDir) (a b : BuildString) :
    (a ++ b).render dir = a.render dir ++ b.render dir := by
  change (BuildString.mk (a.parts ++ b.parts)).render dir = _
  simp [render, String.join_append]

@[simp] theorem inputs_append (a b : BuildString) :
    (a ++ b).inputs = a.inputs ++ b.inputs := by
  exact List.filterMap_append

@[simp] theorem mem_inputs (i : Input) (s : BuildString) :
    i ∈ s.inputs ↔ Fragment.ref i ∈ s.parts := by
  simp only [inputs, List.mem_filterMap]
  constructor
  · rintro ⟨(_ | j), h, e⟩
    · contradiction
    · cases e
      exact h
  · exact fun h => ⟨.ref i, h, rfl⟩

end BuildString

/-- Interpolation preserves references. Plain strings are always literal. -/
macro "nix!" s:interpolatedStr(term) : term => do
  s.expandInterpolatedStr (← `(BuildString)) (← `(id (α := BuildString)))

/-- A single-output recipe. The environment variable 'out' belongs to Nix. -/
structure Recipe where
  name : String
  system : String
  builder : BuildString
  args : List BuildString := []
  env : List (String × BuildString) := []
  fixed : Option (Method × Hash) := none
  deriving Repr

namespace Recipe

def fields (d : Recipe) : List BuildString :=
  d.builder :: (d.args ++ d.env.map Prod.snd)

def inputs (d : Recipe) : List Input :=
  (d.fields.flatMap BuildString.inputs).eraseDups

/-- The dependency set covers exactly the explicit references in every build field. -/
theorem mem_inputs (d : Recipe) (i : Input) :
    i ∈ d.inputs ↔ ∃ s ∈ d.fields, Fragment.ref i ∈ s.parts := by
  simp [inputs, List.mem_flatMap]

def lower (d : Recipe) (dir : StoreDir) : Except String Derivation := do
  for (key, _) in d.env do
    if key == "out" || key.isEmpty || key.contains '=' || key.contains '\x00' then
      throw s!"invalid or reserved recipe environment key '{key}'"
  if d.fields.any (fun s => (s.render dir).contains '\x00') then
    throw "a builder, argument or environment value contains a NUL byte"
  let inputs := d.inputs
  let spec : DerivationSpec := {
    name := d.name
    system := d.system
    builder := d.builder.render dir
    args := d.args.map (·.render dir)
    env := d.env.map fun (key, value) => (key, value.render dir)
    srcs := inputs.filterMap fun
      | .source p => some p
      | _ => none
    drvs := inputs.filterMap fun
      | .built o => some { drv := o.drv, outputs := [o.name] }
      | _ => none
    outputs := match d.fixed with
      | none => .deferred ["out"]
      | some (method, hash) => .fixed method hash
  }
  spec.check

end Recipe

abbrev Plan := MetaCompilation.Plan Recipe Output

def derivation (job : Recipe) : Plan Output := .step job .done

end Nix
