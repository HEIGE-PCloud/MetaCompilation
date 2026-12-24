module
public import Sys.Available

/-! Translation validation for straight-line wrapping word arithmetic.
The producer of a candidate needs no proof. A failed comparison is
inconclusive and never authorizes a replacement. -/
open MetaCompilation.Runtime

namespace Sys.Validate
@[expose] public section

abbrev Terms (Γ : List Ty) := List (Expr Γ .u32 × UInt32)

def value (ρ : Env Γ) : Terms Γ → UInt32
  | [] => 0
  | (x, k) :: rest => x.eval ρ * k + value ρ rest

def insert (x : Expr Γ .u32) (k : UInt32) : Terms Γ → Terms Γ
  | [] => [(x, k)]
  | (y, j) :: rest =>
    if x = y then (x, k + j) :: rest else (y, j) :: insert x k rest

theorem value_insert (ρ : Env Γ) (x : Expr Γ .u32) (k : UInt32) (ts : Terms Γ) :
    value ρ (insert x k ts) = x.eval ρ * k + value ρ ts := by
  induction ts with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨y, j⟩ := head
    simp only [insert]
    split
    · subst y
      simp only [value, UInt32.mul_add, UInt32.add_assoc]
    · simp only [value, ih]
      rw [← UInt32.add_assoc, UInt32.add_comm (_ * j), UInt32.add_assoc]

/-- Exhausting the normalization budget treats the remaining expression
as an opaque term. This can only cause the checker to miss an equality. -/
def collect : Nat → Expr Γ .u32 → UInt32 → Terms Γ → Terms Γ
  | d + 1, .add x y, k, ts => collect d x k (collect d y k ts)
  | d + 1, .mul x (.const n), k, ts => collect d x (n * k) ts
  | _ + 1, .const n, k, ts => insert (.const 1) (n * k) ts
  | _, x, k, ts => insert x k ts

theorem value_collect (ρ : Env Γ) (d : Nat) (e : Expr Γ .u32) (k : UInt32) (ts : Terms Γ) :
    value ρ (collect d e k ts) = e.eval ρ * k + value ρ ts := by
  induction d, e, k, ts using collect.induct <;>
    simp only [collect, *, value_insert, Expr.eval, UInt32.add_mul, UInt32.add_assoc,
      UInt32.mul_assoc, UInt32.one_mul]

def check (x y : Expr Γ .u32) : Bool :=
  decide (collect 64 x 1 [] = collect 64 y 1 [])

theorem sound (x y : Expr Γ .u32) (ok : check x y = true) (ρ : Env Γ) :
    y.eval ρ = x.eval ρ := by
  have eq := congrArg (value ρ) (of_decide_eq_true ok).symm
  simpa [value_collect, value] using eq

def accept (x y : Expr Γ .u32) (ok : check x y = true := by decide) :
    Replacement (.ret x) P where
  program := .ret y
  correct ρ h _ n := by simp only [Program.denote, sound x y ok ρ]
  preserves _ _ _ := trivial

end
end Sys.Validate
