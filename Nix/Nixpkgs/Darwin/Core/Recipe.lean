module

public import Nixpkgs.Darwin.Stage1
import Lean.Data.Json

open Lean Nix
namespace Nixpkgs.Darwin.Core

/-- Input files and generated texts are supplied separately from derivation outputs. -/
private abbrev Assets := Std.HashMap String StorePath

private def tokens (s : String) := (s.splitOn "@{").drop 1

private def key (s : String) := (s.takeWhile (· != '}')).toString

private def dependency (token : String) : Option String :=
  match (key token).splitOn ":" with
  | ["store"] | ["file", _] | ["text", _] => none
  | ["literal", n] => some n
  | n :: _ => some n
  | [] => none

private partial def dependencies : Json → List String
  | .str s => if s.contains "@{" then (tokens s).filterMap dependency else []
  | .arr xs => xs.toList.flatMap dependencies
  | .obj fields => fields.toList.flatMap fun (_, v) => dependencies v
  | _ => []

/-- Resolve names to bounded argument slots before any jobs are emitted. -/
private abbrev Template (deps : List String) (α : Type) := (Fin deps.length → Output) → α

private def interpolate (dir : StoreDir) (assets : Assets) (deps : List String)
    (s : String) : Except String (Template deps BuildString) := do
  if !s.contains "@{" then return fun _ => s
  let head :: rest := s.splitOn "@{" | throw "invalid template"
  let parts ← rest.mapM fun token => do
    let k := key token
    unless token.contains '}' do throw s!"unterminated reference in {s}"
    let suffix := (token.drop (k.length + 1)).toString
    let value : Template deps BuildString ← match k.splitOn ":" with
      | ["store"] => pure fun _ => dir.path
      | ["file", _] | ["text", _] => do
        let some path := assets[k]? | throw s!"unknown source {k}"
        pure fun _ => path
      | _ => do
        let some name := dependency token | throw s!"invalid reference {k}"
        let i := deps.idxOf name
        if h : i < deps.length then
          let slot : Fin deps.length := ⟨i, h⟩
          match k.splitOn ":" with
          | ["literal", _] => pure fun args => (args slot).out.path dir
          | [_] => pure fun args => args slot
          | [_, output] => pure fun args => (args slot).ref output
          | _ => throw s!"invalid output reference {k}"
        else throw s!"unknown input {name}"
    return fun args => value args ++ (suffix : BuildString)
  return fun args => parts.foldl (fun acc f => acc ++ f args) (head : BuildString)

-- The JSON representation uses a tree map for objects. Recurse through its
-- fields, retaining typed values and turning only strings into interpolations.
private partial def compileAttr (dir : StoreDir) (assets : Assets) (deps : List String)
    (value : Json) : Except String (Template deps Attr) := do
  match value with
  | .str s =>
    let f ← interpolate dir assets deps s
    return fun args => .str (f args)
  | .arr xs =>
    let fs ← xs.toList.mapM (compileAttr dir assets deps)
    return fun args => .array (fs.map (· args))
  | .obj fields =>
    let fs ← fields.toList.mapM fun (k, v) => do return (k, ← compileAttr dir assets deps v)
    return fun args => .obj (fs.map fun (k, f) => (k, f args))
  | v => return fun _ => .literal v

/-- Nix's legacy derivation boundary flattens lists and encodes booleans as shell flags. -/
private partial def compileLegacy (dir : StoreDir) (assets : Assets) (deps : List String)
    (value : Json) : Except String (Template deps BuildString) := do
  match value with
  | .str s => interpolate dir assets deps s
  | .bool b => return fun _ => if b then "1" else ""
  | .null => return fun _ => ""
  | .num n => return fun _ => n.toString
  | .arr xs =>
    let fs ← xs.toList.mapM (compileLegacy dir assets deps)
    return fun args => join " " (fs.map (· args))
  | .obj _ => throw "unexpected object in legacy derivation arguments"

private def fixedOutput (attrs : Json) : Except String (Option (Method × Hash)) := do
  let some raw := (attrs.getObjVal? "outputHash").toOption | return none
  let sri ← ((attrs.getObjVal? "$sri").toOption.getD raw).getStr?
  let [alg, digest] := sri.splitOn "-" | throw s!"invalid SRI hash {sri}"
  let algorithm ← match alg with
    | "sha256" => pure Algorithm.sha256
    | "sha512" => pure Algorithm.sha512
    | _ => throw s!"unsupported hash {alg}"
  let method ← match ← attrs.getObjValAs? String "outputHashMode" with
    | "flat" => pure Method.flat
    | "recursive" => pure Method.nar
    | mode => throw s!"unsupported fixed output mode {mode}"
  if h : ValidDigest algorithm digest then return some (method, ⟨algorithm, digest, h⟩)
  throw s!"invalid digest {sri}"

private def compile (dir : StoreDir) (assets : Assets) (attrs : Json) : Except String Node := do
  let name ← attrs.getObjValAs? String "name"
  let system ← attrs.getObjValAs? String "system"
  let fixed ← fixedOutput attrs
  let outputs ← match attrs.getObjVal? "outputs" with
    | .ok value => fromJson? (α := List String) value
    | .error _ => pure ["out"]
  unless outputs.contains "out" do throw s!"{name} has no primary output"
  let structured := attrs.getObjValD "__structuredAttrs" == .bool true
  let deps := (dependencies attrs).eraseDups
  let string := interpolate dir assets deps
  let builder ← string (← attrs.getObjValAs? String "builder")
  let args ← (← attrs.getObjValAs? (List String) "args").mapM string
  let fields := (← attrs.getObj?).toList.filter fun (k, _) =>
    k != "args" && k != "$sri" && !(structured && k == "__structuredAttrs")
  let job := fun inputs => {
    name, system, fixed, builder := builder inputs, args := args.map (· inputs)
    extraOutputs := outputs.filter (· != "out") : Recipe }
  if structured then
    let values ← fields.mapM fun (k, v) => do return (k, ← compileAttr dir assets deps v)
    return ⟨deps, fun inputs =>
      let attrs := values.map fun (k, f) => (k, f inputs)
      derivation { job inputs with structuredAttrs := some attrs }⟩
  else
    let values ← fields.mapM fun (k, v) => do return (k, ← compileLegacy dir assets deps v)
    return ⟨deps, fun inputs =>
      let env := values.map fun (k, f) => (k, f inputs)
      derivation { job inputs with env }⟩

/-- A specialized package set with its store directory and source inputs bound. -/
public structure Catalog where
  private mk ::
  dir : StoreDir
  shellName : String
  recipes : Graph

private def data := include_str "recipes.json"

/-- Read each distinct file once, including source directories and generated
text inputs. Neither loading nor compiling the catalog evaluates Nix. -/
public def load (dir : StoreDir) (file : String → IO StorePath)
    (text : String → String → IO StorePath) : IO Catalog := do
  let j ← IO.ofExcept (Json.parse data)
  let mut assets : Assets := {}
  for token in tokens data do
    let k := key token
    if k.startsWith "file:" && !assets.contains k then
      assets := assets.insert k (← file (k.drop 5).toString)
  for (name, value) in (← IO.ofExcept ((j.getObjVal? "texts").bind Json.getObj?)).toList do
    assets := assets.insert ("text:" ++ name) (← text name (← IO.ofExcept value.getStr?))
  let defaults ← IO.ofExcept (j.getObjVal? "defaults")
  let mut nodes : Std.HashMap String Node := {}
  for (kind, group) in (← IO.ofExcept ((j.getObjVal? "families").bind Json.getObj?)).toList do
    let common ← IO.ofExcept (defaults.getObjVal? kind)
    for (key, fields) in (← IO.ofExcept group.getObj?).toList do
      if nodes.contains key then throw (IO.userError s!"duplicate core recipe {key}")
      let node ← IO.ofExcept (compile dir assets (common.mergeObj fields))
      nodes := nodes.insert key node
  return ⟨dir, ← IO.ofExcept (j.getObjValAs? String "shell"), fun key => nodes[key]?⟩

end Nixpkgs.Darwin.Core
