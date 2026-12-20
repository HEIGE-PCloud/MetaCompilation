module

public import Std.Data.HashSet

/-! First-use order matters for package slots and for recipe inspection. -/
public section
namespace Nix

variable {α : Type} [BEq α] [Hashable α]

private def collect (seen : Std.HashSet α) (rev : List α) : List α → List α
  | [] => rev.reverse
  | x :: xs =>
    if x ∈ seen then collect seen rev xs
    else collect (seen.insert x) (x :: rev) xs

def firstUses (xs : List α) := collect {} [] xs

private theorem collect_spec [LawfulBEq α] (xs : List α) (seen : Std.HashSet α) (rev : List α)
    (inv : ∀ x, x ∈ seen ↔ x ∈ rev) (nd : rev.Nodup) :
    (collect seen rev xs).Nodup ∧ collect seen rev xs = List.eraseDupsBy.loop (· == ·) xs rev := by
  induction xs generalizing seen rev with
  | nil =>
    refine ⟨?_, by simp [collect, List.eraseDupsBy.loop]⟩
    simp only [collect, List.Nodup, List.pairwise_reverse]
    exact List.Pairwise.imp (fun h => Ne.symm h) nd
  | cons y ys ih =>
    rw [collect, List.eraseDupsBy.loop]
    have test : (rev.any (y == ·)) = true ↔ y ∈ seen := by
      simp [List.any_eq_true, inv]
    by_cases h : y ∈ seen
    · rw [ite_eq_left h, test.mpr h]
      exact ih seen rev inv nd
    · rw [ite_eq_right h, Bool.eq_false_iff.mpr (mt test.mp h)]
      have eq : ∀ x, x ∈ seen.insert y ↔ x ∈ y :: rev := by
        intro x
        rw [Std.HashSet.mem_insert, beq_iff_eq, inv, List.mem_cons, eq_comm (a := y)]
      exact ih _ _ eq (List.nodup_cons.mpr ⟨mt (inv y).mpr h, nd⟩)

/-- The hash index preserves the exact slot order of the list specification. -/
theorem firstUses_eq_eraseDups [LawfulBEq α] (xs : List α) :
    firstUses xs = xs.eraseDups :=
  (collect_spec xs {} [] (by simp) (by simp)).2

theorem firstUses_nodup [LawfulBEq α] (xs : List α) : (firstUses xs).Nodup :=
  (collect_spec xs {} [] (by simp) (by simp)).1

@[simp] theorem mem_firstUses [LawfulBEq α] {x : α} {xs : List α} :
    x ∈ firstUses xs ↔ x ∈ xs := by
  rw [firstUses_eq_eraseDups, List.mem_eraseDups]

end Nix
