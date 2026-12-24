module
public import Sys.Pass

open MetaCompilation.Runtime

namespace Sys.Expr
@[expose] public section

/-- Evaluate literal pairs with the same fixed-width operations as Sys. -/
def binary (op : UInt32 → UInt32 → Value b) (lit : Value b → Expr Γ b)
    (mk : Expr Γ .u32 → Expr Γ .u32 → Expr Γ b)
    (x y : Expr Γ .u32) : Expr Γ b :=
  match x, y with
  | .const i, .const j => lit (op i j)
  | _, _ => mk x y

theorem binary_eval (ρ : Env Γ) (op : UInt32 → UInt32 → Value b) (lit : Value b → Expr Γ b)
    (mk : Expr Γ .u32 → Expr Γ .u32 → Expr Γ b)
    (hl : ∀ z, eval ρ (lit z) = z)
    (hm : ∀ x y, eval ρ (mk x y) = op (eval ρ x) (eval ρ y))
    (x y : Expr Γ .u32) :
    eval ρ (binary op lit mk x y) = op (eval ρ x) (eval ρ y) := by
  unfold binary
  split
  · exact hl _
  · exact hm _ _

def combine (op : BoolOp) (x y : Expr Γ .bool) : Expr Γ .bool :=
  match x, y with
  | .bool a, .bool b => .bool (op.eval a b)
  | _, _ => .logic op x y

def invert (x : Expr Γ .bool) : Expr Γ .bool :=
  match x with
  | .bool b => .bool (!b)
  | .negate y => y
  | _ => .negate x

theorem eval_combine (ρ : Env Γ) (op : BoolOp) (x y : Expr Γ .bool) :
    eval ρ (combine op x y) = op.eval (eval ρ x) (eval ρ y) := by
  unfold combine
  split <;> rfl

theorem eval_invert (ρ : Env Γ) (x : Expr Γ .bool) :
    eval ρ (invert x) = !(eval ρ x) := by
  unfold invert
  split <;> simp [eval]

def simplify : Expr Γ t → Expr Γ t
  | .integer k x => .integer k x
  | .logic op x y => combine op x.simplify y.simplify
  | .negate x => invert x.simplify
  | .intOp op x y => .intOp op x.simplify y.simplify
  | .intShift left x y => .intShift left x.simplify y.simplify
  | .intCmp equal x y => .intCmp equal x.simplify y.simplify
  | .intCast dest x => .intCast dest x.simplify
  | .fromWord dest x => .fromWord dest x.simplify
  | .toWord x => .toWord x.simplify
  | .shl x y => binary (· <<< ·) .const .shl x.simplify y.simplify
  | .shr x y => binary (· >>> ·) .const .shr x.simplify y.simplify
  | .band x y => binary (· &&& ·) .const .band x.simplify y.simplify
  | .bor x y => binary (· ||| ·) .const .bor x.simplify y.simplify
  | .bxor x y => binary (· ^^^ ·) .const .bxor x.simplify y.simplify
  | .sub x y => binary (· - ·) .const .sub x.simplify y.simplify
  | .eq x y => binary (fun i j => decide (i = j)) .bool .eq x.simplify y.simplify
  | .lt x y => binary (fun i j => decide (i < j)) .bool .lt x.simplify y.simplify
  | .add x y => binary (· + ·) .const .add x.simplify y.simplify
  | .mul x y => binary (· * ·) .const .mul x.simplify y.simplify
  | .pair x y => .pair x.simplify y.simplify
  | .fst x => .fst x.simplify
  | .snd x => .snd x.simplify
  | .singleton x => .singleton x.simplify
  | e => e

@[simp] theorem eval_simplify (ρ : Env Γ) (e : Expr Γ t) : eval ρ e.simplify = eval ρ e := by
  induction e <;> simp only [simplify, eval_combine, eval_invert, eval, *] <;>
    rw [binary_eval _ _ _ _ (fun _ => rfl) (fun _ _ => rfl)] <;> simp_all

end
end Sys.Expr
