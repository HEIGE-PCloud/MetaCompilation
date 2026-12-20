module

public import Nixpkgs.Codegen.Schedule

open Nix
namespace Nixpkgs.Codegen

private def outputFragment (slot : Nat) (prefs : List String) (required : Option String) :=
  let o := prefs.foldl (fun e n =>
    "(let v := " ++ e ++ "; (v.select? " ++ n.quote ++ ").getD v)") s!"o{slot}"
  match required with
  | none => ".output " ++ o
  | some key => "fragment " ++ o ++ " (some " ++ key.quote ++ ")"

private def list (xs : List String) := "[" ++ String.intercalate ", " xs ++ "]"
private def pair (key value : String) := "(" ++ key.quote ++ ", " ++ value ++ ")"

private structure Bindings (k n : Nat) where
  slots : Vector (Fin n) k
  sources : Std.HashMap SourceRef Nat
  params : List String
  fields : List String := []

private def buildString (b : Bindings k n) (s : List (Piece k)) : Except String String := do
  if let [.parameter key] := s then
    if let some i := b.fields.idxOf? key then return s!"fields[{i}]"
  let parts ← s.mapM fun
    | .text t => pure (".text " ++ t.quote)
    | .source p => do
      let some i := b.sources[p]? | throw "unbound source"
      return s!".source f{i}"
    | .output i prefs req => pure (outputFragment (b.slots.get i).val prefs req)
    | .parameter key => do
      let some i := b.params.idxOf? key | throw s!"unbound parameter {key}"
      return s!".text t{i}"
  return "⟨" ++ list parts ++ "⟩"

private def literal : Lean.Json → Except String String
  | .null => pure ".null"
  | .bool b => pure s!"(.bool {b})"
  | .str s => pure ("(.str " ++ s.quote ++ ")")
  | .num n => pure s!"(.num ⟨{n.mantissa}, {n.exponent}⟩)"
  | _ => throw "use template arrays and objects for compound JSON"

private def attr (b : Bindings k n) : Field k → Except String String
  | .literal value => do return ".literal " ++ (← literal value)
  | .str value => do return ".str " ++ (← buildString b value)
  | .array xs => do return ".array " ++ list (← xs.attach.mapM fun x => attr b x.val)
  | .obj xs => do
    return ".obj " ++ list (← xs.attach.mapM fun x => do
      return pair x.val.1 (← attr b x.val.2))
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem x.property
    simp_wf
    first | omega | (cases x; rename_i v h; cases v; simp_all; omega)

private def emitRecipe (b : Bindings k n) (t : Job k) : Except String String := do
  let mut fields := [
    "name := " ++ t.name.quote, "system := " ++ t.system.quote,
    "builder := " ++ (← buildString b t.builder),
    "args := " ++ list (← t.args.mapM (buildString b)),
    "env := " ++ list (← t.env.mapM fun (k, v) => do return pair k (← buildString b v)),
    "extraOutputs := " ++ list (t.extraOutputs.map String.quote)]
  if let some (m, h) := t.fixed then
    fields := fields ++ ["fixed := some (." ++ m.name ++ ", ⟨." ++ h.algorithm.name ++
      ", " ++ h.digest.quote ++ ", by decide⟩)"]
  if let some xs := t.structuredAttrs then
    let attrs ← xs.mapM fun (k, v) => do return pair k (← attr b v)
    fields := fields ++ ["structuredAttrs := some [\n        " ++
      String.intercalate ",\n        " attrs ++ "]"]
  return "{\n      " ++ String.intercalate ",\n      " fields ++ " }"

/-- Compile a single reusable recipe with whole BuildString parameters.
The caller supplies each parameter as a field so it can carry input context. -/
public def emitFactory (program : Graph.ProgramOf Job) (fields : List String) :
    Except String String := do
  let ⟨_, .push .empty _ node args, _⟩ := program | throw "expected one job"
  let recipe ← emitRecipe ⟨args, {}, [], fields⟩ node.build
  return s!"(fun (fields : Vector BuildString {fields.length}) => (" ++ recipe ++ " : Recipe))"

private structure ModuleState where
  sources : Std.HashMap SourceRef Nat := {}
  entries : Array (String × Nat) := #[]
  functions : Array String := #[]

private def emitJob (state : ModuleState) (name : String) (job : Job k)
    (args : Vector (Fin n) k) : Except String ModuleState := do
  let i := state.entries.size
  let mut lines := #["-- " ++ name.quote, s!"private def job{i} (s : Session) : IO Output :=\n  s.produce {i} fun _ => do"]
  for slot in args.toList do
    lines := lines.push s!"    let o{slot.val} ← job{slot.val} s"
  let mut sources := state.sources
  for file in job.sources do
    let j := sources[file]?.getD sources.size
    sources := sources.insert file j
    let read ← match file with
      | .file path => pure (s!"s.file {j} " ++ path.quote)
      | .text key data => pure (s!"s.text {j} " ++ key.quote ++ " " ++ data.quote)
      | .known _ => throw "source path fixed during generation"
    lines := lines.push s!"    let f{j} ← {read}"
  for key in job.params, j in [:job.params.length] do
    lines := lines.push (s!"    let t{j} ← s.inputs.parameter " ++ key.quote)
  lines := lines.push ("    return " ++ (← emitRecipe ⟨args, sources, job.params, []⟩ job))
  return { sources, entries := state.entries.push (name, i)
           functions := state.functions.push (String.intercalate "\n" lines.toList) }

private def emitSchedule : Graph.ScheduleOf Job n → Except String ModuleState
  | .empty => pure {}
  | .push prev name node args => do emitJob (← emitSchedule prev) name node.build args

/-- Render a scheduled catalog as Lean source. The generated module contains direct
calls and a sorted dispatch table. Only queried jobs run in the evaluator. -/
public def emitLean (program : Graph.ProgramOf Job) : Except String String := do
  let state ← emitSchedule program.schedule
  let sorted := state.entries.toList.mergeSort fun a b => a.1 <= b.1
  let entries := sorted.toArray.map fun (name, i) => pair name s!"job{i}"
  -- Keep the elaboration depth of each array literal bounded.
  let chunks := (List.range ((entries.size + 255) / 256)).map fun i =>
    let batch := (entries.extract (i * 256) (i * 256 + 256)).toList
    s!"private def entries{i} : Array Entry := #[\n    " ++ String.intercalate ",\n    " batch ++ "]"
  let table := (List.range chunks.length).map fun i => s!"entries{i}"
  return String.intercalate "\n\n" ([
    "module\n\npublic import Nixpkgs.Codegen.Runtime\n\nopen Nix Nixpkgs.Codegen",
    "set_option maxRecDepth 8192\nset_option maxHeartbeats 4000000"] ++
    state.functions.toList ++ chunks ++ ["public def catalog : Catalog :=\n  ⟨" ++
    String.intercalate " ++ " ("#[]" :: table) ++ ", " ++ toString state.sources.size ++ "⟩\n"])

end Nixpkgs.Codegen
