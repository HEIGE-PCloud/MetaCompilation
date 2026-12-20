module

public import Nix.Plan
import Std.Data.TreeMap

/-!
Read-only interpreter for the closed, static recipe graphs used by the benchmark.
See Nix 2.35.6, src/libstore/{store-dir-config,derivations}.cc.
The caller supplies SHA-256. No paths are queried or added to a store.
-/
namespace Nix.ReadOnly

public structure Context where
  dir : StoreDir
  sha256 : ByteArray → ByteArray

private def hex (bytes : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := ""
  for byte in bytes.data do
    s := (s.push digits[byte.toNat / 16]!).push digits[byte.toNat % 16]!
  return s

private def digest (c : Context) (s : String) := hex (c.sha256 s.toUTF8)

private def pathDigest (c : Context) (kind hash name : String) : ByteArray :=
  c.sha256 s!"{kind}:sha256:{hash}:{c.dir.path}:{name}".toUTF8

private def path (c : Context) (kind hash name : String) (hn : ValidName name) : StorePath :=
  .ofDigest (pathDigest c kind hash name) name hn

-- TreeMap.keys is already ordered and duplicate-free. In particular the
-- derivation case can reuse the actual input map, even with no sources.
private def textDigest (c : Context) (name text : String) (refs : Std.TreeMap String α) : ByteArray :=
  pathDigest c (String.intercalate ":" ("text" :: refs.keys)) (digest c text) name

public def textPath (c : Context) (name text : String) (refs : List String := []) :=
  StorePath.ofDigestChecked (textDigest c name text (Std.TreeMap.unitOfList refs)) name

private def narString (data : ByteArray) : ByteArray := Id.run do
  let mut size := ByteArray.empty
  for i in [:8] do size := size.push (data.size >>> (8 * i)).toUInt8
  return size ++ data ++ ⟨Array.replicate ((8 - data.size % 8) % 8) 0⟩

/-- Regular files and directories in a source tree. The caller supplies
directory entries in bytewise name order and rejects symlinks. -/
public inductive Source where
  | regular (data : ByteArray) (executable : Bool)
  | directory (entries : List (String × Source))

private def nar : Source → ByteArray
  | .regular data executable =>
    let tokens := ["(", "type", "regular"] ++
      (if executable then ["executable", ""] else []) ++ ["contents"]
    tokens.foldl (fun b s => b ++ narString s.toUTF8) ByteArray.empty ++
      narString data ++ narString ")".toUTF8
  | .directory entries =>
    let start := narString "(".toUTF8 ++ narString "type".toUTF8 ++ narString "directory".toUTF8
    let parts := entries.map fun entry =>
      narString "entry".toUTF8 ++ narString "(".toUTF8 ++ narString "name".toUTF8 ++
      narString entry.1.toUTF8 ++ narString "node".toUTF8 ++ nar entry.2 ++ narString ")".toUTF8
    parts.foldl (· ++ ·) start ++ narString ")".toUTF8
decreasing_by
  rename_i h
  have := List.sizeOf_lt_of_mem h
  simp_wf
  cases entry
  simp_all
  omega

public def sourcePath (c : Context) (name : String) (source : Source) :=
  let data := narString "nix-archive-1".toUTF8 ++ nar source
  StorePath.ofDigestChecked (pathDigest c "source" (hex (c.sha256 data)) name) name

public def filePath (c : Context) (name : String) (data : ByteArray) (executable : Bool) :=
  sourcePath c name (.regular data executable)

private def quote (s : String) : String :=
  (s.foldl (fun acc ch => match ch with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ => acc.push ch) "\"").push '"'

private def list (items : List String) := "[" ++ String.intercalate "," items ++ "]"
private def tuple (items : List String) := "(" ++ String.intercalate "," items ++ ")"

private abbrev Inputs := Std.TreeMap String (Std.TreeSet String)

-- The ATerm uses actual producer paths on disk and producer hashes when
-- calculating outputs. Merge multiple output selections under each key.
private def inputs (d : Derivation) (key : DrvPath → Except String String) :
    Except String Inputs := do
  let mut result : Inputs := {}
  for dep in d.drvs do
    unless dep.via.isEmpty do throw "dynamic derivation inputs are unsupported"
    let k ← key dep.drv
    let names := dep.outputs.foldl (fun acc name => acc.insert name) (result.getD k {})
    result := result.insert k names
  return result

private def bindings (dir : StoreDir) (paths : List (String × StorePath)) :=
  (paths.map fun (k, p) => (k, p.path dir)).mergeSort (fun a b => a.1 <= b.1)

-- Nix serializes these control characters with the short JSON escapes.
-- Split at escaped backslashes so a literal "\\u0009" stays literal.
private def structuredJson (fields : List (String × Lean.Json)) : String :=
  let json := (Lean.Json.mkObj fields).compress
  if !json.contains "\\u000" then json else
    String.intercalate "\\\\" <| (json.splitOn "\\\\").map fun part =>
      ((part.replace "\\u0009" "\\t").replace "\\u0008" "\\b").replace "\\u000c" "\\f"

private def render (d : Derivation) (env : List (String × String)) (srcs : List String) (deps : Inputs)
    (outputs : List (String × String)) (algo hash : String) : String :=
  let outs := outputs.map fun (key, value) => tuple ([key, value, algo, hash].map quote)
  let drvs := deps.toList.map fun (key, names) =>
    tuple [quote key, list (names.toList.map quote)]
  let env := (env ++ outputs).mergeSort (fun a b => a.1 <= b.1)
  "Derive" ++ tuple [list outs, list drvs, list (srcs.map quote), quote d.system,
    quote d.builder, list (d.args.map quote), list (env.map fun (k, v) => tuple [quote k, quote v])]

public structure State where
  -- Only the recursive hashes survive a step. No ATerm is kept.
  hashes : Std.TreeMap String String := {}

public def State.size (s : State) := s.hashes.size

/-- Compute a recipe's paths and ATerm. Use the ATerm immediately for
verification or discard it. Input producers must precede the recipe. -/
public def compute (c : Context) (job : Recipe) :
    StateT State (Except String) (Output × String) := do
  let d ← liftM (job.lower c.dir)
  -- The masked, recursive and final forms share the exact same attributes.
  let env := match d.structuredAttrs with
    | none => d.env
    | some fields => ("__json", structuredJson fields) :: d.env
  let srcs := (d.srcs.map (·.path c.dir)).mergeSort
  let actual ← liftM (inputs d fun drv => pure (drv.val.path c.dir))
  let hashes := (← get).hashes
  let modulo ← liftM (inputs d fun drv => do
    let some h := hashes.get? drv.val.base | throw s!"unknown producer {drv.val.base}"
    return h)
  -- For regular outputs the masked ATerm determines the output paths.
  -- Consumers use the unmasked hash with producer hashes in place of paths.
  -- A fixed output instead has a recursive identity determined by its content
  -- specification and destination, independent of the way it was fetched.
  let finish (out : StorePath) (siblings : List (String × StorePath)) (method hash : String)
      (hn : ValidName d.name) (recursive : List (String × String) → String) :
      StateT State (Except String) (Output × String) := do
    let values := bindings c.dir (("out", out) :: siblings)
    let recursiveHash := recursive values
    let bytes := render d env srcs actual values method hash
    let refs := srcs.foldl (fun acc p => acc.insertIfNew p {}) actual
    let root := textDigest c (d.name ++ ".drv") bytes refs
    let drv := DrvPath.ofDigest root d.name d.validDrvName hn.1
    modify fun s => {s with hashes := s.hashes.insert drv.val.base recursiveHash}
    return ({drv, out, siblings}, bytes)
  match ho : d.outputs with
  | .fixed mode h =>
    unless mode == .flat || (mode == .nar && h.algorithm == .sha256) do
      throw "expected a flat fixed output or a SHA-256 NAR"
    have hn : ValidName d.name := d.validOutputName "out" (by simp [ho, Outputs.names])
    let method := if mode == .nar then "r:sha256" else h.algorithm.name
    let hash := hex h.bytes
    let payload := s!"fixed:out:{method}:{hash}:"
    let out := if mode == .nar then path c "source" hash d.name hn
      else path c "output:out" (digest c payload) d.name hn
    finish out [] method hash hn fun _ => digest c (payload ++ out.path c.dir)
  | .deferred ("out" :: extra) =>
    have hn : ValidName d.name := d.validOutputName "out" (by simp [ho, Outputs.names])
    let masked := ("out" :: extra).mergeSort.map (·, "")
    let hash := digest c (render d env srcs modulo masked "" "")
    let out := path c "output:out" hash d.name hn
    let siblings := extra.attach.map fun ⟨key, mem⟩ =>
      let name := outputPathName d.name key
      have valid := d.validOutputName key (by rw [ho]; exact List.mem_cons_of_mem _ mem)
      (key, path c ("output:" ++ key) hash name valid)
    finish out siblings "" "" hn fun values => digest c (render d env srcs modulo values "" "")
  | _ => throw "unsupported recipe outputs"

end Nix.ReadOnly
