module
public import Sys.Pass

open MetaCompilation.Runtime

namespace Sys
@[expose] public section

abbrev Subst (Γ Δ : List Ty) := ∀ {t}, Var Γ t → Expr Δ t

def Expr.subst (σ : Subst Γ Δ) : Expr Γ a → Expr Δ a
  | .var v => σ v
  | .const x => .const x
  | .unit => .unit
  | .bool b => .bool b
  | .pair x y => .pair (x.subst σ) (y.subst σ)
  | .fst p => .fst (p.subst σ)
  | .snd p => .snd (p.subst σ)
  | .singleton c => .singleton (c.subst σ)
  | .integer k x => .integer k x
  | .logic op x y => .logic op (x.subst σ) (y.subst σ)
  | .negate x => .negate (x.subst σ)
  | .intOp op x y => .intOp op (x.subst σ) (y.subst σ)
  | .intShift left x y => .intShift left (x.subst σ) (y.subst σ)
  | .intCmp equal x y => .intCmp equal (x.subst σ) (y.subst σ)
  | .intCast dest x => .intCast dest (x.subst σ)
  | .fromWord dest x => .fromWord dest (x.subst σ)
  | .toWord x => .toWord (x.subst σ)
  | .shl x y => .shl (x.subst σ) (y.subst σ)
  | .shr x y => .shr (x.subst σ) (y.subst σ)
  | .band x y => .band (x.subst σ) (y.subst σ)
  | .bor x y => .bor (x.subst σ) (y.subst σ)
  | .bxor x y => .bxor (x.subst σ) (y.subst σ)
  | .sub x y => .sub (x.subst σ) (y.subst σ)
  | .eq x y => .eq (x.subst σ) (y.subst σ)
  | .lt x y => .lt (x.subst σ) (y.subst σ)
  | .add x y => .add (x.subst σ) (y.subst σ)
  | .mul x y => .mul (x.subst σ) (y.subst σ)

theorem Expr.eval_subst {σ : Subst Γ Δ} {ρ : Env Γ} {η : Env Δ}
    (hs : ∀ {t} (v : Var Γ t), (σ v).eval η = ρ v) (x : Expr Γ a) :
    (x.subst σ).eval η = x.eval ρ := by
  induction x <;> simp only [subst, eval, *]

/-- Independent, pure folds over the same unsigned iteration range. -/
structure Reduction (Γ : List Ty) (a : Ty) where
  init : Expr Γ a
  step : Expr (.u32 :: a :: Γ) a

namespace Reduction
variable (n : Expr Γ .u32) (l : Reduction Γ a) (r : Reduction Γ b)

def weaken : Subst Γ (a :: Γ) := fun v => .var (.there v)

def underStep : Subst (.u32 :: b :: Γ) (.u32 :: b :: a :: Γ)
  | _, .here => .var .here
  | _, .there .here => .var (.there .here)
  | _, .there (.there v) => .var (.there (.there (.there v)))

def separate : Program Γ (.prod a b) :=
  .bind (.fold n l.init (.ret l.step))
    (.bind (.fold (n.subst weaken) (r.init.subst weaken) (.ret (r.step.subst underStep)))
      (.ret (.pair (.var (.there .here)) (.var .here))))

def focus (proj : Expr (.u32 :: c :: Γ) a) :
    Subst (.u32 :: a :: Γ) (.u32 :: c :: Γ)
  | _, .here => .var .here
  | _, .there .here => proj
  | _, .there (.there v) => .var (.there (.there v))

def fused : Program Γ (.prod a b) :=
  .fold n (.pair l.init r.init) (.ret (.pair
    (l.step.subst (focus (.fst (.var (.there .here)))))
    (r.step.subst (focus (.snd (.var (.there .here)))))))

def iterate (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, x => x
  | k + 1, i, x => iterate f k (i + 1) (f i x)

theorem pure_fold (f : Nat → α → α) (k i : Nat) (x : α) :
    foldFrom (fun j y => pure (f j y)) k i x = pure (iterate f k i x) := by
  induction k generalizing i x <;> simp only [foldFrom, iterate, pure_bind, *]

theorem pair_iterate (f : Nat → α → α) (g : Nat → β → β) (k i : Nat) (x : α) (y : β) :
    iterate (fun j (z : α × β) => (f j z.1, g j z.2)) k i (x, y) =
      (iterate f k i x, iterate g k i y) := by
  induction k generalizing i x y <;> simp only [iterate, *]

theorem eval_weaken (ρ : Env Γ) (x : Value a) (e : Expr Γ b) :
    (e.subst weaken).eval (ρ.push x) = e.eval ρ :=
  Expr.eval_subst (fun _ => rfl) e

theorem eval_under (ρ : Env Γ) (x : Value a) (i : Nat) (y : Value b)
    (e : Expr (.u32 :: b :: Γ) t) :
    (e.subst underStep).eval (Env.iter (ρ.push x) i y) = e.eval (ρ.iter i y) := by
  apply Expr.eval_subst
  intro _ v
  match v with
  | .here | .there .here | .there (.there _) => rfl

theorem eval_focus (ρ : Env Γ) (i : Nat) (y : Value b) (proj : Expr (.u32 :: b :: Γ) a)
    (e : Expr (.u32 :: a :: Γ) t) :
    (e.subst (focus proj)).eval (ρ.iter i y) =
      e.eval (ρ.iter i (proj.eval (ρ.iter i y))) := by
  apply Expr.eval_subst
  intro _ v
  match v with
  | .here | .there .here | .there (.there _) => rfl

theorem fuse_denote (ρ : Env Γ) :
    (fused n l r).denote ρ = (separate n l r).denote ρ := by
  simp only [fused, separate, Program.denote, Expr.eval, eval_under, eval_weaken, eval_focus,
    pure_fold, pure_bind]
  exact congrArg (fun z => (pure z : Sys (Value (.prod a b))))
    (pair_iterate (fun i x => l.step.eval (ρ.iter i x)) (fun i y => r.step.eval (ρ.iter i y))
      (n.eval ρ).toNat 0 (l.init.eval ρ) (r.init.eval ρ))

def fuse : Replacement (separate n l r) P where
  program := fused n l r
  correct ρ _ _ _ := by rw [fuse_denote]
  preserves _ _ _ := trivial

end Reduction
end
end Sys
