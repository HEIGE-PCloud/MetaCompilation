import Sys.Stream
import Sys.Target.MLIR.CLI

/-! Run `printf 'aaabbccca' | ./Sys/Example/run Squeeze` to get `abca`.
Keep the first byte in each run of equal bytes, even across reads. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def squeeze : Sys.Stream.Step (Option UInt32) where
  program := sys% (input : Option UInt32 × UInt32) do
    let x := snd input
    match fst input with
    | none => return (some x, some x)
    | some prev =>
      if prev == x then return (some x, none UInt32)
      return (some x, some x)
  model := fun (prev, x) => (some x, if prev = some x then none else some x)
  correct := by
    rintro ⟨prev, x⟩ ρ h hist p input
    cases prev <;> sys_wp <;>
      simp only [Program.matchOption, Program.wp, Expr.eval, Env.push, input]
    · exact Or.inl ⟨rfl, rfl, trivial, trivial⟩
    · rename_i prev
      refine Or.inr ⟨rfl, ?_, ?_⟩
      · intro same
        change decide (prev = x) = true at same
        rw [ite_eq_left (of_decide_eq_true same)]
        exact ⟨rfl, trivial, trivial⟩
      · intro different
        change decide (prev = x) = false at different
        rw [ite_eq_right (of_decide_eq_false different)]
        exact ⟨rfl, trivial, trivial⟩

def main : IO Unit := IO.println (CLI.stream none squeeze)
