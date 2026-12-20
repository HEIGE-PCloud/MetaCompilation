module

public import Nixpkgs.Definitions
import Std.Data.TreeMap

open Nix Nixpkgs
namespace Synth
public section

/-- Only workload parameters cross the language boundary. -/
structure Case where
  kind : String
  n : Nat
  w : Nat
  seed : Nat
  edit : String
  files : String
  store : String
  deriving Lean.FromJson

def Case.count (c : Case) : Nat :=
  match c.kind with
  | "chain" | "catalog" | "dense" | "parallel" | "override" => c.n
  | "wide" | "incremental" => c.n + 1
  | "interpolate" => c.w + 1
  | "diamond" => c.n * (c.w + 1) + 1
  | "shared" | "variants" => c.w + c.n
  | "repeat" => 2
  | _ => 1

def Case.roots (c : Case) : List Nat :=
  let (start, count) := match c.kind with
    | "catalog" => (0, c.w)
    | "parallel" => (c.n - c.w, c.w)
    | "shared" | "variants" => (c.w, c.n)
    | "incremental" => (c.w + 1, c.n - c.w - 1)
    | _ => (c.count - 1, 1)
  (List.range count).map (start + ·)

def Case.deps (c : Case) (i : Nat) : List Nat :=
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

def Case.changed (c : Case) : Option Nat :=
  match c.kind, c.edit with
  | "override", _ => some c.w
  | "incremental", "unreachable" => some c.n
  | "incremental", "leaf" => some (c.n - 1)
  | "incremental", "library" | "incremental", "noop" => some 1
  | "incremental", "compiler" => some 0
  | _, _ => none

def number (c : Case) (i : Nat) := (i * 37 + c.seed) % 1009

def Case.payload (c : Case) (i : Nat) : String :=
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

def key (i : Nat) := s!"p{i}"

def Case.structured (c : Case) := ["attrs", "nested", "escapes", "merge"].contains c.kind

def Case.outputNames (c : Case) := (List.range (c.n - 1)).map key

def Case.attrs (c : Case) := (List.range c.n).map fun k => (key k, toString (number c k))

def Case.extraAttrs (c : Case) (str : String → α) (obj : List (String × α) → α) :
    List (String × α) :=
  match c.kind with
  | "attrs" => c.attrs.map fun (k,v) => (k, str v)
  | "nested" => [("nested", (List.range c.n).foldl
      (fun acc _ => obj [("x", acc)]) (str "end"))]
  | "merge" =>
    let merged := (List.range c.n).foldl (fun (m : Std.TreeMap String (Std.TreeMap String String)) j =>
      let k := key (j % c.w)
      m.insert k ((m.getD k {}).insert (key (j / c.w)) (toString (number c j)))) {}
    [("merged", obj (merged.toList.map fun (k,m) =>
      (k, obj (m.toList.map fun (x,v) => (x, str v)))))]
  | _ => []

def baseRecipe (name : String) (label deps payload : TemplateString) (structured : Bool) : RecipeTemplate :=
  let system := "aarch64-darwin"
  let builder := "/bin/sh"
  let base : List (String × TemplateString) := [
    ("name", label), ("system", system), ("builder", builder), ("deps", deps), ("payload", payload)]
  let job : RecipeTemplate := {name, system, builder}
  if structured then {job with structuredAttrs := some (base.map fun (k,v) => (k, .str v))}
  else {job with env := base}

def Case.template (c : Case) (files : List SourceRef) (i : Nat) (replace : Bool) (offset := 0) :
    RecipeTemplate :=
  let name := s!"synth-{c.seed}-{i}"
  let refs := (c.deps i).map fun k => Part.argument (.node ⟨offset + k⟩) none
  let deps : TemplateString := ⟨refs.intersperse (.text ":")⟩
  let payload : TemplateString := if replace && c.edit != "noop" then "changed"
    else if c.kind == "sources" then ⟨(files.map Part.source).intersperse (.text ":")⟩
    else c.payload i
  let job := baseRecipe name name deps payload c.structured
  if c.structured then
    {job with structuredAttrs := some (job.structuredAttrs.getD [] ++ c.extraAttrs (fun s => .str s) .obj)}
  else if c.kind == "outputs" then
    let extraOutputs := c.outputNames
    {job with extraOutputs, env := job.env ++ [("outputs", (String.intercalate " " ("out" :: extraOutputs) : TemplateString))]}
  else if c.kind == "env" then
    {job with env := job.env ++ (c.attrs.map fun (k,v) => (k, (v : TemplateString)))}
  else job

def Case.scope (c : Case) := s!"{c.kind}.{c.n}.{c.w}.{c.edit}.{c.seed}"

end
end Synth
