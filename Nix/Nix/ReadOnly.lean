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

-- Hash.digest already carries a proof that the base64 is canonical.
private def decode (hash : Hash) : ByteArray := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList
  let mut bytes := ByteArray.empty
  let mut acc := 0
  let mut bits := 0
  for ch in hash.digest.toList do
    if ch == '=' then break
    acc := acc * 64 + alphabet.idxOf ch
    bits := bits + 6
    if bits >= 8 then
      bits := bits - 8
      bytes := bytes.push (acc >>> bits).toUInt8
      acc := acc % (1 <<< bits)
  return bytes

-- XOR-fold to 160 bits, then print five-bit groups most significant first.
private def nix32 (bytes : ByteArray) : String := Id.run do
  let alphabet := "0123456789abcdfghijklmnpqrsvwxyz".toList.toArray
  let mut folded := Array.replicate 21 (0 : UInt8)
  for i in [:bytes.size] do
    folded := folded.modify (i % 20) (· ^^^ bytes[i]!)
  let mut s := ""
  for i in [:32] do
    let bit := (31 - i) * 5
    let j := bit / 8
    let word := folded[j]!.toNat + 256 * folded[j+1]!.toNat
    s := s.push alphabet[(word >>> (bit % 8)) % 32]!
  return s

private def path (c : Context) (kind hash name : String) : Except String StorePath := do
  let bytes := c.sha256 s!"{kind}:sha256:{hash}:{c.dir.path}:{name}".toUTF8
  StorePath.ofBase (nix32 bytes ++ "-" ++ name)

public def textPath (c : Context) (name text : String) (refs : List String := []) :=
  path c (String.intercalate ":" ("text" :: refs.eraseDups.mergeSort)) (digest c text) name

private def narString (data : ByteArray) : ByteArray := Id.run do
  let mut size := ByteArray.empty
  for i in [:8] do size := size.push (data.size >>> (8 * i)).toUInt8
  return size ++ data ++ ⟨Array.replicate ((8 - data.size % 8) % 8) 0⟩

public def filePath (c : Context) (name : String) (data : ByteArray) (executable : Bool) :=
  let tokens := ["nix-archive-1", "(", "type", "regular"] ++
    (if executable then ["executable", ""] else []) ++ ["contents"]
  let header := tokens.foldl (fun b s => b ++ narString s.toUTF8) ByteArray.empty
  let nar := header ++ narString data ++ narString ")".toUTF8
  path c "source" (hex (c.sha256 nar)) name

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

private abbrev Inputs := Std.TreeMap String (List String)

-- The ATerm uses actual producer paths on disk and producer hashes when
-- calculating outputs. Merge multiple output selections under each key.
private def inputs (d : Derivation) (key : DrvPath → Except String String) :
    Except String Inputs := do
  let mut result : Inputs := {}
  for dep in d.drvs do
    unless dep.via.isEmpty do throw "dynamic derivation inputs are unsupported"
    let k ← key dep.drv
    result := result.insert k ((result.getD k []) ++ dep.outputs)
  return result

private def bindings (dir : StoreDir) (paths : List (String × StorePath)) :=
  (paths.map fun (k, p) => (k, p.path dir)).mergeSort (fun a b => a.1 <= b.1)

private def render (d : Derivation) (srcs : List String) (deps : Inputs)
    (outputs : List (String × String)) (algo hash : String) : String :=
  let outs := outputs.map fun (key, value) => tuple ([key, value, algo, hash].map quote)
  let drvs := deps.toList.map fun (key, names) =>
    tuple [quote key, list (names.eraseDups.mergeSort.map quote)]
  let attrs := match d.structuredAttrs with
    | none => []
    | some fields => [("__json", (Lean.Json.mkObj fields).compress)]
  let env := (d.env ++ attrs ++ outputs).mergeSort (fun a b => a.1 <= b.1)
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
  let srcs := (d.srcs.map (·.path c.dir)).eraseDups.mergeSort
  let actual ← liftM (inputs d fun drv => pure (drv.val.path c.dir))
  let hashes := (← get).hashes
  let modulo ← liftM (inputs d fun drv => do
    let some h := hashes.get? drv.val.base | throw s!"unknown producer {drv.val.base}"
    return h)
  -- For regular outputs the masked ATerm determines the output paths.
  -- Consumers use the unmasked hash with producer hashes in place of paths.
  -- A fixed output instead has a recursive identity determined by its content
  -- specification and destination, independent of the way it was fetched.
  let (paths, method, hash, recursive) ← match d.outputs with
    | .fixed mode h => do
      unless h.algorithm == .sha256 && (mode == .nar || mode == .flat) do
        throw "only flat and NAR SHA-256 fixed outputs are supported"
      let method := if mode == .nar then "r:sha256" else "sha256"
      let hash := hex (decode h)
      let payload := s!"fixed:out:{method}:{hash}:"
      let out ← liftM (if mode == .nar then path c "source" hash d.name
        else path c "output:out" (digest c payload) d.name)
      pure ([("out", out)], method, hash, digest c (payload ++ out.path c.dir))
    | .deferred names => do
      let masked := names.mergeSort.map (·, "")
      let hash := digest c (render d srcs modulo masked "" "")
      let paths ← names.mapM fun key => do
        let p ← liftM (path c ("output:" ++ key) hash (outputPathName d.name key))
        pure (key, p)
      let values := bindings c.dir paths
      pure (paths, "", "", digest c (render d srcs modulo values "" ""))
    | _ => throw "unsupported recipe outputs"
  let values := bindings c.dir paths
  let bytes := render d srcs actual values method hash
  let root ← liftM (textPath c (d.name ++ ".drv") bytes (srcs ++ actual.keys))
  let drv ← liftM root.asDrv
  let ("out", out) :: siblings := paths | throw "missing primary output"
  modify fun s => {s with hashes := s.hashes.insert root.base recursive}
  return ({drv, out, siblings}, bytes)

end Nix.ReadOnly
