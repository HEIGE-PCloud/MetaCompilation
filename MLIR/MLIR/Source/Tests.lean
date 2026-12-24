module
import MLIR.Source.Compile
import MLIR.Source.Examples
import MLIR.SSA.Sum

open MetaCompilation.Runtime

namespace MLIR.Source.Tests
open SSA

-- The independent hand-written program is only a regression oracle for code generation.
example : Examples.sum.program.lower t = SSA.Sum.function t := rfl

example : Examples.guarded.program.eval [0, 2, 0, 5] = some 70 := rfl
example : Examples.divideAll.program.eval [2, 0] = none := rfl

-- No certificate for an unrestricted caller contract can exist here.
example : ¬ Correct Examples.divideAll.program (fun _ => True) (fun _ _ => True) := by
  intro h
  obtain ⟨y, run, _⟩ := h [0] trivial
  change none = some y at run
  contradiction

example : True := by
  fail_if_success
    have _ : Correct (.fold 1 fun a x => a / x) (fun _ => True) (fun _ _ => True) := by
      fold_safety
  trivial

-- Nested operands must keep their earlier bindings, including across a join.
private def nested : Certified (fun _ => True) (fun _ _ => True) where
  program := .fold 1 fun a x => (a + 2) * (.ifZero x 7 (x - 1)) + a
  correct := by fold_safety

private def data : Heap := #[some ⟨2, false, fun j => if j = 0 then some 0 else some 3⟩]

example : nested.program.eval [0, 3] = some 70 := rfl
example : (compile .p32 nested).target.code.eval ᵖ[View.vector ⟨0⟩ 2] data =
    .ok (ᵖ[70], data) := rfl

-- A compiled contract includes exactly the source precondition and representation.
example : ¬ inputs .p64 Examples.nonzero ᵖ[View.vector ⟨0⟩ 2] data := by
  rintro ⟨xs, r, b, pre, rep, eq⟩
  have view : View.vector ⟨0⟩ 2 = View.vector r xs.length :=
    congrArg (fun vs : Vals .p64 Args => vs.get Var.here) eq
  have len : 2 = xs.length := by simpa [View.vector] using congrArg View.sizes view
  have base : (⟨0⟩ : Ref) = r := congrArg View.base view
  subst r
  have live := rep.found
  simp [data] at live
  subst b
  have hi : 0 < xs.length := by omega
  have cell := rep.cells 0 hi
  exact pre xs[0] (List.getElem_mem hi) (Option.some.inj cell.symm)

end MLIR.Source.Tests
