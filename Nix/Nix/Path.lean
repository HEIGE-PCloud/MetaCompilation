module

public import Nix.Nix32

@[expose] public section

namespace Nix

/-- Logical directory of a store. Filesystem and daemon checks belong to the backend. -/
def CanonicalDir (s : String) : Prop :=
  s = "/" ∨ (s.toList.head? = some '/' ∧
    ∀ part ∈ (s.toList.splitOn '/').drop 1, part ≠ [] ∧ part ≠ ['.'] ∧ part ≠ ['.', '.'] ∧
      '\x00' ∉ part)

instance (s : String) : Decidable (CanonicalDir s) := by unfold CanonicalDir; infer_instance

structure StoreDir where
  path : String
  canonical : CanonicalDir path
  deriving Repr, DecidableEq

def StoreDir.parse (s : String) : Except String StoreDir :=
  if h : CanonicalDir s then .ok ⟨s, h⟩ else .error s!"invalid store directory '{s}'"

def StoreDir.withSlash (dir : StoreDir) : String :=
  if dir.path = "/" then "/" else dir.path ++ "/"

/-- Nix 2.35 checkName. The first dash-separated component cannot be '.' or '..'. -/
def ValidName (s : String) : Prop :=
  0 < s.length ∧ s.length ≤ 211 ∧
  s ≠ "." ∧ s ≠ ".." ∧ ¬(['.', '-'] <+: s.toList) ∧ ¬(['.', '.', '-'] <+: s.toList) ∧
  ∀ c ∈ s.toList, c.isAlphanum ∨ c ∈ "+-._?=".toList

instance (s : String) : Decidable (ValidName s) := by unfold ValidName; infer_instance

def ValidBase (s : String) : Prop :=
  s.toList[32]? = some '-' ∧
  (∀ c ∈ s.toList.take 32, c ∈ nix32Alphabet.toList) ∧
  ValidName (String.ofList (s.toList.drop 33))

instance (s : String) : Decidable (ValidBase s) := by unfold ValidBase; infer_instance

/-- Relative identity as used by derivation JSON. Rendering requires a store directory. -/
structure StorePath where
  base : String
  valid : ValidBase base
  deriving DecidableEq, Repr

instance : Hashable StorePath := ⟨fun p => hash p.base⟩

theorem validStoreBase_iff (bytes : ByteArray) (name : String) :
    ValidBase (storeHash bytes ++ "-" ++ name) ↔ ValidName name := by
  obtain ⟨len, chars⟩ := storeHash_spec bytes
  have hl : (storeHash bytes).toList.length = 32 := by rw [String.length_toList, len]
  have hpre : ((storeHash bytes).toList ++ "-".toList).length = 33 := by
    rw [List.length_append, hl]; decide
  unfold ValidBase
  simp only [String.toList_append]
  rw [List.drop_left' hpre, String.ofList_toList, List.append_assoc,
    List.take_left' hl, List.getElem?_append_right (by omega), hl]
  exact ⟨fun h => h.2.2, fun hn => ⟨rfl, chars, hn⟩⟩

/-- Construct a generated path from a digest and a previously checked name. -/
def StorePath.ofDigest (bytes : ByteArray) (name : String) (hn : ValidName name) : StorePath :=
  ⟨storeHash bytes ++ "-" ++ name, (validStoreBase_iff bytes name).mpr hn⟩

def StorePath.ofBase (s : String) : Except String StorePath :=
  if h : ValidBase s then .ok ⟨s, h⟩ else .error s!"invalid store basename '{s}'"

/-- A raw name from outside Lean needs one check. The digest is valid by construction. -/
def StorePath.ofDigestChecked (bytes : ByteArray) (name : String) : Except String StorePath :=
  if hn : ValidName name then .ok (.ofDigest bytes name hn)
  else .error s!"invalid store basename '{storeHash bytes}-{name}'"

theorem StorePath.ofDigestChecked_eq_ofBase (bytes : ByteArray) (name : String) :
    StorePath.ofDigestChecked bytes name = StorePath.ofBase (storeHash bytes ++ "-" ++ name) := by
  unfold StorePath.ofDigestChecked StorePath.ofBase
  split
  next h => rw [dite_eq_left ((validStoreBase_iff bytes name).mpr h)]; rfl
  next h => rw [dite_eq_right (mt (validStoreBase_iff bytes name).mp h)]; rfl

def StorePath.path (p : StorePath) (dir : StoreDir) : String := dir.withSlash ++ p.base

def StorePath.parse (dir : StoreDir) (s : String) : Except String StorePath := do
  unless s.startsWith dir.withSlash do
    throw s!"expected a path directly in '{dir.path}', got '{s}'"
  ofBase (s.drop dir.withSlash.length).toString

/-- The CLI takes two full store roots. Infer the shared directory from the first. -/
def StoreDir.ofRoot (s : String) : Except String StoreDir := do
  let some parent := (System.FilePath.mk s).parent
    | throw s!"missing store directory in '{s}'"
  parse parent.toString

abbrev DrvPath := { p : StorePath // ".drv".toList <:+ p.base.toList ∧ 37 < p.base.length }

/-- A generated derivation path has a nonempty stem before the literal suffix. -/
def DrvPath.ofDigest (bytes : ByteArray) (name : String) (hn : ValidName (name ++ ".drv"))
    (hne : 0 < name.length) : DrvPath :=
  ⟨StorePath.ofDigest bytes (name ++ ".drv") hn, by
    simp only [StorePath.ofDigest, String.toList_append, String.length_append, (storeHash_spec bytes).1]
    constructor
    · rw [← List.append_assoc]
      exact List.suffix_append _ _
    · change 37 < 32 + 1 + (name.length + 4)
      omega⟩

def StorePath.asDrv (p : StorePath) : Except String DrvPath :=
  if h : ".drv".toList <:+ p.base.toList ∧ 37 < p.base.length then .ok ⟨p, h⟩
  else .error s!"expected a derivation basename, got '{p.base}'"

end Nix
