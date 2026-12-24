module
import MLIR.Source.MutCompile
import MLIR.Source.Reverse

open MetaCompilation.Runtime

namespace MLIR.Source.Mut.Tests
open SSA

example : reverse.program.eval [] = some [] := rfl
example : reverse.program.eval [5] = some [5] := rfl
example : reverse.program.eval [1, 2, 3, 4, 5] = some [5, 4, 3, 2, 1] := rfl
example : reverseTwice.program.eval [1, 3, 5, 7] = some [1, 3, 5, 7] := rfl

-- The second expression must still observe the original left value.
private def guardedPair : Certified (fun _ => True) (fun _ _ => True) where
  program := .mapPairs fun x y => (x + y, .ifZero y 0 (x / y))
  correct := by pair_safety

example : guardedPair.program.eval [9, 10, 11, 0, 3] = some [12, 10, 11, 0, 3] := rfl

private def bad := Program.mapPairs fun x y => (x + y, x / y)

example : bad.eval [8, 0] = none := rfl
example : ¬ Correct bad (fun _ => True) (fun _ _ => True) := by
  intro valid
  obtain ⟨_, h, _⟩ := valid [8, 0] trivial
  change none = some _ at h
  contradiction

example : True := by
  fail_if_success
    have _ : Correct (.mapPairs fun x y => (x + y, x / y))
        (fun _ => True) (fun _ _ => True) := by pair_safety
  trivial

private def heap : Heap :=
  #[none, some ⟨5, false, fun i => [9, 2, 3, 99][i]?⟩, some ⟨1, true, fun _ => some 42⟩]

private def observe (f : Func .p32 Args []) :=
  match f.eval ᵖ[View.vector ⟨1⟩ 3] heap with
  | .error _ => none
  | .ok (_, h) => do
    let a ← h[1]?.join
    let b ← h[2]?.join
    return ([0, 1, 2, 3, 4].map a.cell, b.cell 0)

example : observe (compile .p32 reverse).target.code =
  some ([some 3, some 2, some 9, some 99, none], some 42) := rfl
example : observe (compile .p32 guardedPair).target.code =
  some ([some 12, some 2, some 3, some 99, none], some 42) := rfl

-- Failure in the first call propagates instead of starting the second.
example : (Program.seq bad reverse.program).eval [8, 0] = none := rfl

end MLIR.Source.Mut.Tests
