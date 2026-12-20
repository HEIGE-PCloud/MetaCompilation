module

import Nix.ReadOnly
import Nixpkgs.Definitions
import Std.Data.TreeMap

open Nix Nixpkgs

@[extern "mc_sha256"] private opaque sha256 (b : @& ByteArray) : ByteArray

/-- Only workload parameters cross the language boundary. -/
private structure Case where
  kind : String
  n : Nat
  w : Nat
  seed : Nat
  edit : String
  files : String
  store : String
  deriving Lean.FromJson

private def Case.count (c : Case) : Nat :=
  match c.kind with
  | "chain" | "catalog" | "dense" | "parallel" | "override" => c.n
  | "wide" | "incremental" => c.n + 1
  | "interpolate" => c.w + 1
  | "diamond" => c.n * (c.w + 1) + 1
  | "shared" | "variants" => c.w + c.n
  | "repeat" => 2
  | _ => 1

private def Case.roots (c : Case) : List Nat :=
  let (start, count) := match c.kind with
    | "catalog" => (0, c.w)
    | "parallel" => (c.n - c.w, c.w)
    | "shared" | "variants" => (c.w, c.n)
    | "incremental" => (c.w + 1, c.n - c.w - 1)
    | _ => (c.count - 1, 1)
  (List.range count).map (start + ·)

private def Case.deps (c : Case) (i : Nat) : List Nat :=
  if i == 0 then [] else
  match c.kind with
  | "chain" | "override" => [i - 1]
  | "wide" => if i == c.n then List.range i else []
  | "interpolate" => if i == c.w then (List.range c.n).map (· % c.w) else []
  | "dense" => List.range i
  | "diamond" =>
    let start := ((i - 1) / (c.w + 1)) * (c.w + 1)
    if i == start + c.w + 1 then (List.range c.w).map (start + 1 + ·) else [start]
  | "parallel" => if i < c.w then [] else [i - c.w]
  | "shared" | "variants" => [min i c.w - 1]
  | "repeat" => List.replicate c.n 0
  | "incremental" => if i ≤ c.w then [0] else [1 + (i - c.w - 1) % c.w]
  | _ => []

private def Case.changed (c : Case) : Option Nat :=
  match c.kind, c.edit with
  | "override", _ => some c.w
  | "incremental", "unreachable" => some c.n
  | "incremental", "leaf" => some (c.n - 1)
  | "incremental", "library" | "incremental", "noop" => some 1
  | "incremental", "compiler" => some 0
  | _, _ => none

private def number (c : Case) (i : Nat) := (i * 37 + c.seed) % 1009

private def Case.payload (c : Case) (i : Nat) : String :=
  let rows := fun f => String.intercalate "," ((List.range c.n).map f)
  match c.kind with
  | "script" => String.ofList (List.replicate c.n 'x')
  | "escapes" =>
    let block := "\"\\\n\t" ++ String.ofList (List.replicate (c.w - 4) 'x')
    String.join (List.replicate (c.n / c.w) block)
  | "variants" =>
    if i < c.w then "" else
      let k := i - c.w
      s!"cc{(k / 4) % 5}-O{k % 4}-arch{(k / 20) % 3}-feature{k / 60}"
  | "config" => rows fun k => s!"key{k}={number c k}"
  | "features" => rows fun k =>
    String.join ((List.range c.w).map fun j => if (k / 2^j) % 2 == 0 then "0" else "1")
  | "transform" =>
    let values := ((List.range c.n).map (number c)).filter (· % 3 == 0)
    String.intercalate "," (values.map fun x => toString (2*x + 1))
  | "matrix" => rows fun k => s!"host{k / c.w}-target{k % c.w}"
  | "versions" =>
    let versions := (List.range c.n).map (number c)
    toString (versions.foldl (fun best v => if v ≥ c.w && v < 900 then max best v else best) 0)
  | _ => ""

private def key (i : Nat) := s!"p{i}"

private def Case.template (c : Case) (files : List StorePath) (i : Nat) (replace : Bool) :
    RecipeTemplate :=
  let name := s!"synth-{c.seed}-{i}"
  let system := "aarch64-darwin"
  let builder := "/bin/sh"
  let refs := (c.deps i).map fun k => Part.argument (.node ⟨k⟩) none
  let deps : TemplateString := ⟨refs.intersperse (.text ":")⟩
  let payload : TemplateString := if replace && c.edit != "noop" then "changed"
    else if c.kind == "sources" then ⟨(files.map Part.source).intersperse (.text ":")⟩
    else c.payload i
  let base : List (String × TemplateString) := [
    ("name", name), ("system", system), ("builder", builder), ("deps", deps), ("payload", payload)]
  let job : RecipeTemplate := {name, system, builder}
  let attrs := fun n => (List.range n).map fun k => (key k, toString (number c k))
  match c.kind with
  | "attrs" | "nested" | "escapes" | "merge" =>
    let extra := match c.kind with
      | "attrs" => (attrs c.n).map fun (k,v) => (k, TemplateAttr.str (v : String))
      | "nested" => [("nested", (List.range c.n).foldl
          (fun acc _ => TemplateAttr.obj [("x", acc)]) (.str "end"))]
      | "merge" =>
        let merged := (List.range c.n).foldl (fun (m : Std.TreeMap String (Std.TreeMap String String)) j =>
          let k := key (j % c.w)
          m.insert k ((m.getD k {}).insert (key (j / c.w)) (toString (number c j)))) {}
        [("merged", .obj (merged.toList.map fun (k,m) =>
          (k, .obj (m.toList.map fun (x,v) => (x, .str (v : String))))))]
      | _ => []
    {job with structuredAttrs := some ((base.map fun (k,v) => (k, .str v)) ++ extra)}
  | "outputs" =>
    let extraOutputs := (List.range (c.n - 1)).map key
    {job with extraOutputs, env := base ++ [("outputs", (String.intercalate " " ("out" :: extraOutputs) : TemplateString))]}
  | "env" => {job with env := base ++ ((attrs c.n).map fun (k,v) => (k, ((v : String) : TemplateString)))}
  | _ => {job with env := base}

private def Case.graph (c : Case) (files : List StorePath) : Except String Graph := do
  let declarations : Define Unit := do
    for i in [:c.count] do
      let _ ← Define.recipe (key i) fun _ => c.template files i false
  let defs := (declarations.run {}).2
  let g ← defs.graph
  if let some i := c.changed then
    return fun requested => do
      if requested == key i then return some (← (c.template files i true).node defs.name)
      g requested
  return g

private structure Stats where
  backend : ReadOnly.State := {}
  previous : Std.HashMap String (Recipe × Output) := {}
  computed : Nat := 0

-- A benchmark-local experiment. Reuse a result only for an equal concrete
-- recipe, including all resolved inputs, in the same store and process.
private def evaluate (c : Case) (cache : Bool) (initial : Stats) : IO (String × Stats) := do
  let ctx : ReadOnly.Context := ⟨← IO.ofExcept (StoreDir.parse c.store), sha256⟩
  let mut files := #[]
  if c.kind == "sources" then
    for i in [:c.n] do
      let name := key i
      let data ← IO.FS.readBinFile (System.FilePath.mk c.files / name)
      files := files.push (← IO.ofExcept (ReadOnly.filePath ctx name data false))
  let graph ← IO.ofExcept (c.graph files.toList)
  let program ← IO.ofExcept ((graph.schedule (c.roots.map key)).mapError toString)
  let handle (job : Recipe) : StateT Stats IO Output := do
    if cache then
      if let some (old, value) := (← get).previous[job.name]? then
        if old == job then return value
    let s ← getThe Stats
    let ((out, _), backend) ← IO.ofExcept ((ReadOnly.compute ctx job).run s.backend)
    let previous := if cache then s.previous.insert job.name (job,out) else s.previous
    set ({backend, previous, computed := s.computed + 1} : Stats)
    return out
  let (roots, stats) ← (program.toPlan.run handle).run initial
  unless cache || stats.computed == program.size do throw (IO.userError "wrong schedule size")
  return (String.intercalate "," (roots.map (·.drv.val.path ctx.dir)), stats)

public def main (args : List String) : IO Unit := do
  let [raw, mode] := args | throw (IO.userError "expected workload JSON and mode")
  let c : Case ← IO.ofExcept ((Lean.Json.parse raw).bind Lean.fromJson?)
  if mode == "incremental" then
    let (before, base) ← evaluate {c with edit := "none"} true {}
    let start ← IO.monoNanosNow
    let (result, stats) ← evaluate c true {base with computed := 0}
    IO.println s!"{(← IO.monoNanosNow) - start} {stats.computed}"
    IO.println before
    IO.println result
  else
    let some count := mode.toNat? | throw (IO.userError "expected batch size or incremental")
    for i in [:count] do
      let (result, _) ← evaluate {c with seed := c.seed + i} false {}
      IO.println result
