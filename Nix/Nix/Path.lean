module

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
  (∀ c ∈ s.toList.take 32, c ∈ "0123456789abcdfghijklmnpqrsvwxyz".toList) ∧
  ValidName (String.ofList (s.toList.drop 33))

instance (s : String) : Decidable (ValidBase s) := by unfold ValidBase; infer_instance

/-- Relative identity as used by derivation JSON. Rendering requires a store directory. -/
structure StorePath where
  base : String
  valid : ValidBase base
  deriving DecidableEq, Repr

def StorePath.ofBase (s : String) : Except String StorePath :=
  if h : ValidBase s then .ok ⟨s, h⟩ else .error s!"invalid store basename '{s}'"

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

def StorePath.asDrv (p : StorePath) : Except String DrvPath :=
  if h : ".drv".toList <:+ p.base.toList ∧ 37 < p.base.length then .ok ⟨p, h⟩
  else .error s!"expected a derivation basename, got '{p.base}'"

end Nix
