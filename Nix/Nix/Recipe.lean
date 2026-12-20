module

public import Nix.Derivation
public import Nix.Unique
public import Std.Data.TreeSet

@[expose] public section

namespace Nix

/-- The producer is needed even when its output has not been built yet. -/
structure Output where
  drv : DrvPath
  name : String := "out"
  out : StorePath
  siblings : List (String × StorePath) := []
  deriving DecidableEq, Repr

/-- Select another statically known output without changing the producer. -/
def Output.select? (o : Output) (name : String) : Option Output := do
  if name == o.name then return o
  let out ← o.siblings.lookup name
  return {
    drv := o.drv, name, out
    siblings := (o.name, o.out) :: o.siblings.filter (·.1 != name) }

inductive Input where
  | source (root : StorePath)
  | built (drv : DrvPath) (name : String)
  | deep (drv : DrvPath)
  | missingOutput (drv : DrvPath) (name : String)
  deriving DecidableEq, Repr, Hashable

inductive Fragment where
  | text (value : String)
  | source (p : StorePath)
  | output (o : Output)
  /-- Nix string context can survive even when the path text has been removed. -/
  | context (input : Input)
  deriving DecidableEq, Repr

def Fragment.input? : Fragment → Option Input
  | .text _ => none
  | .source p => some (.source p)
  | .output o => some (.built o.drv o.name)
  | .context i => some i

structure BuildString where
  parts : List Fragment
  deriving Repr, BEq

namespace BuildString

instance : Append BuildString := ⟨fun a b => ⟨a.parts ++ b.parts⟩⟩
instance : Coe String BuildString := ⟨fun s => ⟨[.text s]⟩⟩
instance : Coe StorePath BuildString := ⟨fun p => ⟨[.source p]⟩⟩
instance : Coe Output BuildString := ⟨fun p => ⟨[.output p]⟩⟩

def render (s : BuildString) (dir : StoreDir) : String :=
  String.join <| s.parts.map fun
    | .text t => t
    | .source p => p.path dir
    | .output o => o.out.path dir
    | .context _ => ""

def inputs (s : BuildString) : List Input :=
  s.parts.filterMap Fragment.input?

@[simp] theorem render_append (dir : StoreDir) (a b : BuildString) :
    (a ++ b).render dir = a.render dir ++ b.render dir := by
  change (BuildString.mk (a.parts ++ b.parts)).render dir = _
  simp [render, String.join_append]

@[simp] theorem inputs_append (a b : BuildString) :
    (a ++ b).inputs = a.inputs ++ b.inputs := by
  exact List.filterMap_append

@[simp] theorem mem_inputs (i : Input) (s : BuildString) :
    i ∈ s.inputs ↔ ∃ part ∈ s.parts, part.input? = some i :=
  List.mem_filterMap

end BuildString

/-- Resolve a named output when composing a recipe. Surface incompatible
package overrides at lowering, before submitting the consumer. -/
def Output.ref (o : Output) (name : String) : BuildString :=
  match o.select? name with
  | some selected => selected
  | none => ⟨[.context (.missingOutput o.drv name)]⟩

/-- Interpolation preserves references. Plain strings are always literal. -/
macro "nix!" s:interpolatedStr(term) : term => do
  s.expandInterpolatedStr (← `(BuildString)) (← `(id (α := BuildString)))

local instance : Repr Lean.Json := ⟨fun j _ => j.compress⟩

/-- JSON values whose string leaves can carry store references. -/
inductive Attr where
  | literal (value : Lean.Json)
  | str (value : BuildString)
  | array (values : List Attr)
  | obj (fields : List (String × Attr))
  deriving Repr, BEq

def Attr.strings : Attr → List BuildString
  | .literal _ => []
  | .str s => [s]
  | .array xs => xs.flatMap strings
  | .obj xs => xs.flatMap fun x => x.2.strings
decreasing_by
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    simp_wf
    first | omega | (cases x; simp_all; omega)

def Attr.render (dir : StoreDir) : Attr → Lean.Json
  | .literal x => x
  | .str s => .str (s.render dir)
  | .array xs => .arr (xs.map (render dir)).toArray
  | .obj xs => .mkObj (xs.map fun x => (x.1, x.2.render dir))
decreasing_by
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    simp_wf
    first | omega | (cases x; simp_all; omega)

/-- Recipes return 'out' and may also expose named siblings. -/
structure Recipe where
  name : String
  system : String
  builder : BuildString
  args : List BuildString := []
  env : List (String × BuildString) := []
  fixed : Option (Method × Hash) := none
  extraOutputs : List String := []
  structuredAttrs : Option (List (String × Attr)) := none
  deriving Repr, BEq

namespace Recipe

def fields (d : Recipe) : List BuildString :=
  d.builder :: (d.args ++ d.env.map Prod.snd ++
    (d.structuredAttrs.getD []).flatMap fun x => x.2.strings)

def inputs (d : Recipe) : List Input :=
  firstUses (d.fields.flatMap BuildString.inputs)

theorem inputs_nodup (d : Recipe) : d.inputs.Nodup := firstUses_nodup _

/-- The dependency set covers exactly the explicit references in every build field. -/
theorem mem_inputs (d : Recipe) (i : Input) :
    i ∈ d.inputs ↔ ∃ s ∈ d.fields, ∃ part ∈ s.parts, part.input? = some i := by
  simp [inputs, List.mem_flatMap]

/-- Accumulate output selections by actual producer, independently of which
package supplied it. The arrays preserve first-use order for the JSON API. -/
def resolveInputs (d : Recipe) : Except String (List StorePath × List DrvInput) := do
  let mut sources : Array StorePath := #[]
  let mut seen : Std.HashSet StorePath := {}
  let mut order : Array DrvPath := #[]
  let mut selected : Std.HashMap DrvPath (Std.TreeSet String) := {}
  for field in d.fields do
    for part in field.parts do
      match part.input? with
      | none => pure ()
      | some (.source p) =>
        unless p ∈ seen do
          seen := seen.insert p
          sources := sources.push p
      | some (.built drv name) =>
        let names := selected.getD drv {}
        if names.isEmpty then order := order.push drv
        selected := selected.insert drv (names.insert name)
      | some (.missingOutput drv name) =>
        throw s!"{drv.val.base} has no known output '{name}'"
      | some (.deep drv) =>
        throw s!"cannot lower deep derivation context for {drv.val.base} without its closure"
  return (sources.toList, order.toList.map fun drv =>
    { drv, outputs := (selected.getD drv {}).toList })

def lower (d : Recipe) (dir : StoreDir) : Except String Derivation := do
  if d.fixed.isSome && !d.extraOutputs.isEmpty then
    throw "fixed-output recipes can only produce 'out'"
  for (key, _) in d.env do
    if key == "out" || d.extraOutputs.contains key || key.isEmpty || key.contains '=' || key.contains '\x00' then
      throw s!"invalid or reserved recipe environment key '{key}'"
  if d.fields.any (fun s => (s.render dir).contains '\x00') then
    throw "a builder, argument or environment value contains a NUL byte"
  let (srcs, drvs) ← d.resolveInputs
  let spec : DerivationSpec := {
    name := d.name
    system := d.system
    builder := d.builder.render dir
    args := d.args.map (·.render dir)
    env := d.env.map fun (key, value) => (key, value.render dir)
    structuredAttrs := d.structuredAttrs.map fun xs => xs.map fun x => (x.1, x.2.render dir)
    srcs, drvs
    outputs := match d.fixed with
      | none => .deferred ("out" :: d.extraOutputs)
      | some (method, hash) => .fixed method hash
  }
  spec.check

end Recipe

end Nix
