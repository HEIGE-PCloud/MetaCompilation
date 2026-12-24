module
public import MLIR.Source.Mutation

namespace MLIR.Source.Mut
@[expose] public section

/-- Each completed iteration has reversed one more element at each end. -/
def position (n i k : Nat) := if k < i ∨ n - 1 - k < i then n - 1 - k else k

def reversedEnds (orig : Slice) (i : Nat) (xs : Slice) : Prop :=
  ∀ k, k < xs.length → xs[k]? = orig[position xs.length i k]?

theorem swap_step (orig xs : Slice) (i : Nat) (inv : reversedEnds orig i xs)
    (hi : i < xs.length / 2) :
    reversedEnds orig (i+1)
      (update xs i (xs[xs.length - 1 - i]'(by omega)) (xs[i]'(by omega))) := by
  intro k hk
  rw [update_length] at hk ⊢
  obtain ⟨distinct, right⟩ := pair_bounds hi
  have left := Nat.lt_trans distinct right
  simp only [update, List.getElem?_set, List.length_set, left, right, ↓reduceIte,
    ← List.getElem?_eq_getElem, inv _ left, inv _ right, inv k hk]
  split <;> try split
  all_goals
    congr 1
    unfold position
    split <;> split <;> omega

def reverse : Certified (fun _ => True) (fun xs ys => ys = xs.reverse) where
  program := .mapPairs fun l r => (r, l)
  correct := by
    apply Obligations.sound (inv := reversedEnds)
    constructor
    case init =>
      intro xs _ k _
      simp [position]
    case step =>
      intro orig i xs _ inv hi
      exact swap_step orig xs i inv hi
    case exit =>
      intro orig xs len inv
      apply List.ext_getElem (by simp [len])
      intro k hk hr
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, inv k hk,
        List.getElem?_reverse (by omega), ← len]
      congr 1
      unfold position
      split <;> omega

/-- The caller uses only the two contracts and the list reversal law. -/
def reverseTwice : Certified (fun _ => True) (fun xs ys => ys = xs) :=
  reverse.thenDo reverse (by intros; trivial) (by
    intro xs ys zs _ first second
    rw [second, first, List.reverse_reverse])

end
end MLIR.Source.Mut
