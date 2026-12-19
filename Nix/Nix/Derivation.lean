module

public import Nix.Path
public import Lean.Data.Json

@[expose] public section

namespace Nix

inductive Method where
  | flat | nar | text | git
  deriving Repr, DecidableEq

def Method.name : Method → String
  | .flat => "flat" | .nar => "nar" | .text => "text" | .git => "git"

inductive Algorithm where
  | md5 | sha1 | sha256 | sha512 | blake3
  deriving Repr, DecidableEq

def Algorithm.name : Algorithm → String
  | .md5 => "md5" | .sha1 => "sha1" | .sha256 => "sha256"
  | .sha512 => "sha512" | .blake3 => "blake3"

def Algorithm.bytes : Algorithm → Nat
  | .md5 => 16 | .sha1 => 20 | .sha256 | .blake3 => 32 | .sha512 => 64

/-- Canonical padded Base64, including the unused bits in the last sextet. -/
def ValidDigest (alg : Algorithm) (s : String) : Prop :=
  let n := (alg.bytes * 8 + 5) / 6
  s.length = (alg.bytes + 2) / 3 * 4 ∧
  (∀ c ∈ (s.toList.take n), c.isAlphanum ∨ c = '+' ∨ c = '/') ∧
  (∀ c ∈ (s.toList.drop n), c = '=') ∧
  match alg.bytes % 3 with
  | 1 => (s.toList.take n).getLast?.getD ' ' ∈ "AQgw".toList
  | 2 => (s.toList.take n).getLast?.getD ' ' ∈ "AEIMQUYcgkosw048".toList
  | _ => True

instance (alg : Algorithm) (s : String) : Decidable (ValidDigest alg s) := by
  unfold ValidDigest
  dsimp only
  split <;> infer_instance

structure Hash where
  algorithm : Algorithm
  digest : String
  valid : ValidDigest algorithm digest
  deriving Repr, BEq

def Hash.sri (h : Hash) := h.algorithm.name ++ "-" ++ h.digest

-- Hash.digest already carries a proof that the base64 is canonical.
def Hash.bytes (hash : Hash) : ByteArray := Id.run do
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

/-- Nix uses little-endian bytes and prints the most significant group first. -/
def encodeNix32 (bytes : ByteArray) : String := Id.run do
  let alphabet := "0123456789abcdfghijklmnpqrsvwxyz".toList.toArray
  let count := (bytes.size * 8 + 4) / 5
  let padded := bytes.push 0
  let mut s := ""
  for i in [:count] do
    let bit := (count - 1 - i) * 5
    let j := bit / 8
    let word := padded[j]!.toNat + 256 * padded[j+1]!.toNat
    s := s.push alphabet[(word >>> (bit % 8)) % 32]!
  return s

/-- Output forms in Nix 2.35. A derivation has one kind. Only 'out' can be
fixed, and floating outputs share their hash algorithm. -/
inductive Outputs where
  | input (paths : List (String × StorePath))
  | deferred (names : List String)
  | fixed (method : Method) (hash : Hash)
  | floating (algorithm : Algorithm) (methods : List (String × Method))
  | impure (specs : List (String × (Method × Algorithm)))
  deriving Repr

def Outputs.names : Outputs → List String
  | .input ps => ps.map Prod.fst
  | .deferred ns => ns
  | .fixed .. => ["out"]
  | .floating _ ms => ms.map Prod.fst
  | .impure specs => specs.map Prod.fst

/-- A dependency at one node of the recursive input tree. Each name in 'via'
selects a dynamic derivation output. An empty list denotes the producer itself. -/
structure DrvInput where
  drv : DrvPath
  via : List String := []
  outputs : List String
  deriving Repr

/-- Unchecked data for the version 4 store interface, independent of how a recipe
was written. Inputs can be declared even if they never occur in a string. -/
structure DerivationSpec where
  name : String
  system : String
  builder : String
  args : List String := []
  env : List (String × String) := []
  structuredAttrs : Option (List (String × Lean.Json)) := none
  srcs : List StorePath := []
  drvs : List DrvInput := []
  outputs : Outputs

def outputPathName (name output : String) :=
  if output = "out" then name else name ++ "-" ++ output

/-- The store uses SHA-256 for text addresses. Input-addressed output
basenames must have the suffix determined by the derivation and output. -/
def Outputs.Compatible (name : String) (outputs : Outputs) : Prop :=
  match outputs with
  | .input paths => ∀ kv ∈ paths, (kv.2.base.drop 33).toString = outputPathName name kv.1
  | .fixed m h => m = .text → h.algorithm = .sha256
  | .floating a ms => ∀ kv ∈ ms, kv.2 = .text → a = .sha256
  | .impure specs => ∀ kv ∈ specs, kv.2.1 = .text → kv.2.2 = .sha256
  | .deferred _ => True

instance (name : String) (o : Outputs) : Decidable (o.Compatible name) := by
  unfold Outputs.Compatible
  split <;> infer_instance

/-- Local well-formedness. The store additionally checks path hashes, references
and enabled experimental features when it accepts a derivation. -/
def DerivationSpec.Valid (d : DerivationSpec) : Prop :=
  ValidName (d.name ++ ".drv") ∧
  d.outputs.names ≠ [] ∧ d.outputs.names.Nodup ∧ d.outputs.Compatible d.name ∧
  (∀ k ∈ d.outputs.names, ValidName (outputPathName d.name k)) ∧
  (d.env.map Prod.fst).Nodup ∧ "__json" ∉ d.env.map Prod.fst ∧
  ((d.structuredAttrs.getD []).map Prod.fst).Nodup

instance (d : DerivationSpec) : Decidable d.Valid := by unfold DerivationSpec.Valid; infer_instance

structure Derivation extends DerivationSpec where
  valid : toDerivationSpec.Valid

def DerivationSpec.check (d : DerivationSpec) : Except String Derivation :=
  if h : d.Valid then .ok ⟨d, h⟩
  else .error s!"invalid derivation '{d.name}': check names, outputs, environment and arguments"

theorem DerivationSpec.check_iff (d : DerivationSpec) : d.check.isOk ↔ d.Valid := by
  unfold check
  split <;> simp_all [Except.isOk, Except.toBool]

end Nix
