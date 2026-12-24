import Sys.Map
import Sys.Target.MLIR.CLI

/-! Run `printf 'Hello\n' | ./Sys/Example/run Upper`.
Map ASCII a–z to A–Z and preserve every other byte, including NUL. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def upper : PureFn UInt32 UInt32 where
  program := sys% (x : UInt32) do
    if x < 97 then return x
    if x < 123 then return x - 32
    return x
  model := fun x => if 97 ≤ x ∧ x ≤ 122 then x - 32 else x
  correct := by
    intro x ρ h hist p eq
    change ρ .here = x at eq
    sys_wp
    simp only [eq]
    grind

def main : IO Unit := IO.println (CLI.map upper)
