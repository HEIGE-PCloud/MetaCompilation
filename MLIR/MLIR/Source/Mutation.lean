module
public import MLIR.Source.Fold

/-! Source-level updates to a slice. Both expressions observe the old pair.
The middle element of an odd-length slice is untouched. -/
namespace MLIR.Source.Mut
@[expose] public section

abbrev Slice := List U32
abbrev Ensures := Slice → Slice → Prop

structure Pair where
  left : Expr
  right : Expr

def Pair.make (f : Expr → Expr → Expr × Expr) : Pair :=
  let (l, r) := f .acc .item
  ⟨l, r⟩

def update (xs : Slice) (i : Nat) (l r : U32) : Slice :=
  (xs.set i l).set (xs.length - 1 - i) r

@[simp] theorem update_length (xs : Slice) (i : Nat) (l r : U32) :
    (update xs i l r).length = xs.length := by simp [update]

/-- The two accesses are disjoint for each iteration, including on odd lengths. -/
theorem pair_bounds {n i : Nat} (hi : i < n / 2) :
    i < n - 1 - i ∧ n - 1 - i < n := by omega

/-- Iteration count is the termination measure. -/
def Pair.run (p : Pair) : Nat → Nat → Slice → Option Slice
  | 0, _, xs => some xs
  | n + 1, i, xs => do
    if hi : i < xs.length / 2 then
      let x := xs[i]'(by omega)
      let y := xs[xs.length - 1 - i]'(by omega)
      let l ← p.left.eval x y
      let r ← p.right.eval x y
      p.run n (i+1) (update xs i l r)
    else none

inductive Program where
  | pairs (body : Pair)
  | seq (first second : Program)

def Program.mapPairs (f : Expr → Expr → Expr × Expr) : Program := .pairs (.make f)

def Program.eval : Program → Slice → Option Slice
  | .pairs body, xs => body.run (xs.length / 2) 0 xs
  | .seq p q, xs => (p.eval xs).bind q.eval

def Correct (p : Program) (P : Pre) (Q : Ensures) : Prop :=
  ∀ xs, P xs → ∃ ys, p.eval xs = some ys ∧ ys.length = xs.length ∧ Q xs ys

abbrev Invariant := Slice → Nat → Slice → Prop

/-- Generate the two expression obligations before applying either write. -/
def Pair.wp (p : Pair) (xs : Slice) (i : Nat) (hi : i < xs.length / 2)
    (Q : Slice → Prop) : Prop :=
  let x := xs[i]'(by omega)
  let y := xs[xs.length - 1 - i]'(by omega)
  p.left.wp x y fun l => p.right.wp x y fun r => Q (update xs i l r)

structure Obligations (p : Pair) (P : Pre) (Q : Ensures) (inv : Invariant) : Prop where
  init : ∀ xs, P xs → inv xs 0 xs
  step : ∀ orig i xs, xs.length = orig.length → inv orig i xs →
    ∀ hi : i < xs.length / 2, p.wp xs i hi (inv orig (i+1))
  exit : ∀ orig xs, xs.length = orig.length → inv orig (xs.length / 2) xs → Q orig xs

theorem Obligations.sound (vc : Obligations p P Q inv) : Correct (.pairs p) P Q := by
  intro orig pre
  have loop : ∀ n i xs, i + n = orig.length / 2 → xs.length = orig.length → inv orig i xs →
      ∃ ys, p.run n i xs = some ys ∧ ys.length = orig.length ∧ Q orig ys := by
    intro n
    induction n with
    | zero =>
      intro i xs count len h
      have eq : i = xs.length / 2 := by omega
      exact ⟨xs, rfl, len, vc.exit orig xs len (eq ▸ h)⟩
    | succ n ih =>
      intro i xs count len h
      have hi : i < xs.length / 2 := by omega
      obtain ⟨l, hl, tail⟩ := Expr.wp_sound _ _ _ _ (vc.step orig i xs len h hi)
      obtain ⟨r, hr, step⟩ := Expr.wp_sound _ _ _ _ tail
      obtain ⟨ys, run, post⟩ := ih (i+1) (update xs i l r) (by omega) (by simpa) step
      exact ⟨ys, by simp [Pair.run, hi, hl, hr, run], post⟩
  exact loop _ 0 orig (by omega) rfl (vc.init orig pre)

/-- For pointwise safety, any pair of words may be encountered. A relational
postcondition or stronger precondition can instead use Obligations.sound. -/
theorem Pair.safe (p : Pair)
    (step : ∀ x y, p.left.wp x y (fun _ => p.right.wp x y (fun _ => True))) :
    Correct (.pairs p) (fun _ => True) (fun _ _ => True) := by
  apply Obligations.sound (inv := fun _ _ _ => True)
  exact ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => step _ _, fun _ _ _ _ => trivial⟩

macro "pair_safety" : tactic => `(tactic|
  (apply Pair.safe
   intro x y
   simp only [Pair.make]
   source_wp))

structure Certified (P : Pre) (Q : Ensures) where
  program : Program
  correct : Correct program P Q

/-- Callers establish only the second precondition and the composite
postcondition. Neither callee body is needed in those proofs. -/
def Certified.thenDo (f : Certified P Q) (g : Certified R S)
    (preLink : ∀ xs ys, P xs → Q xs ys → R ys)
    (postLink : ∀ xs ys zs, P xs → Q xs ys → S ys zs → T xs zs) : Certified P T where
  program := .seq f.program g.program
  correct := by
    intro xs h
    obtain ⟨ys, first, l, q⟩ := f.correct xs h
    obtain ⟨zs, second, m, s⟩ := g.correct ys (preLink xs ys h q)
    exact ⟨zs, by simp [Program.eval, first, second], m.trans l, postLink xs ys zs h q s⟩

end
end MLIR.Source.Mut
