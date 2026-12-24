import Sys.Map
import Sys.Target.MLIR.CLI

/-! A byte-for-byte preview for binary files. Preserve printable ASCII, tabs
and line feeds. Replace every other byte with a dot, preserving offsets. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def preview : PureFn UInt32 UInt32 where
  program := sys% (x : UInt32) do
    if (x < 32 || x > 126) && x != 9 && x != 10 then return 46
    return x
  model := fun x => if x = 9 ∨ x = 10 ∨ (32 ≤ x ∧ x ≤ 126) then x else 46
  correct := by
    intro x ρ h hist p eq
    change ρ .here = x at eq
    sys_wp
    simp only [eq]
    grind

def main : IO Unit := IO.println (CLI.map preview)
