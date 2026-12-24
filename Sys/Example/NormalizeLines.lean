import Sys.Stream
import Sys.Target.MLIR.CLI

/-! Run `./Sys/Example/run NormalizeLines input.txt output.txt`.
Normalize CR, LF and CRLF to LF, including a pair split across reads.
The output path must be new. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def normalize : Sys.Stream.Step Bool where
  program := sys% (input : Bool × UInt32) do
    if snd input == 13 then return (true, some 10)
    if fst input then
      if snd input == 10 then return (false, none UInt32)
    return (false, some (snd input))
  model := fun (cr, x) =>
    if x = 13 then (true, some 10)
    else if cr ∧ x = 10 then (false, none)
    else (false, some x)
  correct := by
    rintro ⟨cr, x⟩ ρ h hist p input
    change ρ .here = (cr, x) at input
    sys_wp
    cases cr <;> by_cases a : x = 13 <;> by_cases b : x = 10 <;>
      simp [input, a, b, Expr.someE, Expr.noneE, Expr.eval] <;> rfl

def main : IO Unit := IO.println (CLI.file false normalize)
