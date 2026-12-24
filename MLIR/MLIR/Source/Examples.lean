module
public import MLIR.Source.Fold

/-! These examples depend only on the source language. The compiler consumes
the same certificate whether the proof used automation or a manual invariant. -/
namespace MLIR.Source.Examples
@[expose] public section

def total (xs : List U32) := BitVec.ofNat 32 (xs.map BitVec.toNat).sum

def sum : Certified (fun _ => True) (fun xs y => y = total xs) where
  program := .fold 0 fun a x => a + x
  correct := by
    fold_vc (fun done _ a => a = total done)
    case init => rfl
    case step =>
      rename_i done x rest a ih
      rw [ih]
      unfold total
      rw [List.map_append, List.sum_append, BitVec.ofNat_add]
      simp
    case exit => assumption

def guarded : Certified (fun _ => True) (fun _ _ => True) where
  program := .fold 0 fun a x => a + .ifZero x 0 (100 / x)
  correct := by fold_safety

def nonzero (xs : List U32) := ∀ x ∈ xs, x ≠ 0

def divideAll : Certified nonzero (fun _ _ => True) where
  program := .fold 100 fun a x => a / x
  correct := by
    fold_vc (fun _ rest _ => nonzero rest)
    all_goals simp_all [nonzero]

end
end MLIR.Source.Examples
