module
public import MLIR.Source.Fold
public import MLIR.SSA.Arith
public import MLIR.SSA.SCF

open MetaCompilation.Runtime

namespace MLIR.Source
open SSA Var
@[expose] public section

def Binary.lower : Binary → Arith.Binary
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .divu

theorem Binary.lower_correct {op : Binary} {x y z : U32} (ok : op.eval x y = some z) :
    op.lower.apply x y = .ok z := by
  cases op <;> simp only [eval, lower, Arith.Binary.apply] at *
  all_goals (try split at ok) <;> simp_all

def eqWord : SSA.Op t [word, word] [flag] :=
  .simple (fun ᵖ[x, y] h => .ok (ᵖ[if x = y then 1 else 0], h))
    fun xs => s!"arith.cmpi eq, {operands xs} : i32"

abbrev Reg (Γ : Ctx) := Var Γ word
abbrev Code (t : Target) (Γ : Ctx) := SSA.Block t Γ [word]

/-- The continuation can still use earlier registers after a subexpression
introduces SSA bindings. Its first argument renames those registers. -/
abbrev Cont (t : Target) (Γ : Ctx) :=
  ∀ {Δ : Ctx}, (Reg Γ → Reg Δ) → Reg Δ → Code t Δ

def finish : Cont t Γ := fun _ result => .ret ᵖ[result]

def Expr.lower (e : Expr) (a x : Reg Γ) (k : Cont t Γ) : Code t Γ :=
  match e with
  | .acc => k id a
  | .item => k id x
  | .lit n => .letE (Arith.const 32 n) ᵖ[] (k there here)
  | .binary op l r =>
    l.lower a x fun σ u =>
      r.lower (σ a) (σ x) fun τ v =>
        .letE (Arith.binary op.lower 32) ᵖ[τ u, v] (k (there ∘ τ ∘ σ) here)
  | .ifZero c yes no =>
    c.lower a x fun σ u =>
      .letE (Arith.const 32 0) ᵖ[] <|
      .letE eqWord ᵖ[there u, here] <|
      .ifE here
        (yes.lower (there (there (σ a))) (there (there (σ x))) finish)
        (no.lower (there (there (σ a))) (there (there (σ x))) finish)
        (k (there ∘ there ∘ there ∘ σ) here)

abbrev Result (t : Target) := Except Fault (Vals t [word] × Heap)

def Continues (k : Cont t Γ) (ρ : Vals t Γ) (h : Heap) (y : U32) (out : Result t) : Prop :=
  ∀ {Δ} (σ : Reg Γ → Reg Δ) (v : Reg Δ) (ρ' : Vals t Δ),
    (∀ i, ρ'.get (σ i) = ρ.get i) → ρ'.get v = y → (k σ v).eval ρ' h = out

theorem finish_ok (ρ : Vals t Γ) (h : Heap) (y : U32) :
    Continues finish ρ h y (.ok (ᵖ[y], h)) := by
  intro Δ σ v ρ' _ hv
  simp only [finish, SSA.Block.eval, Pack.select, hv]

theorem Expr.lower_correct (e : Expr) (a x : Reg Γ) (k : Cont t Γ)
    (ρ : Vals t Γ) (h : Heap) {y : U32} {out : Result t}
    (ok : e.eval (ρ.get a) (ρ.get x) = some y)
    (next : Continues k ρ h y out) : (e.lower a x k).eval ρ h = out := by
  induction e generalizing Γ y out with
  | acc => exact next id a ρ (fun _ => rfl) (Option.some.inj ok)
  | item => exact next id x ρ (fun _ => rfl) (Option.some.inj ok)
  | lit n => exact next there here (.cons n ρ) (fun _ => rfl) (Option.some.inj ok)
  | binary op l r il ir =>
    cases hl : l.eval (ρ.get a) (ρ.get x) with
    | none => simp [eval, hl] at ok
    | some u =>
      cases hr : r.eval (ρ.get a) (ρ.get x) with
      | none => simp [eval, hl, hr] at ok
      | some v =>
        simp only [eval, hl, hr, bind, Option.bind] at ok
        rw [lower]
        apply il _ _ _ _ hl
        intro Δ σ i δ hs hi
        rw [← hs a, ← hs x] at hr
        apply ir _ _ _ _ hr
        intro Θ τ j θ ht hj
        simp only [SSA.Block.letE, SSA.Block.eval, Pack.select, ht, hi, hj, Arith.binary,
          SSA.Op.simple, Binary.lower_correct ok, bind, Except.bind, pure, Except.pure]
        exact next _ here (.cons y θ) (fun z => (ht (σ z)).trans (hs z)) rfl
  | ifZero c yes no ic iy ino =>
    cases hc : c.eval (ρ.get a) (ρ.get x) with
    | none => simp [eval, hc] at ok
    | some u =>
      simp only [eval, hc, bind, Option.bind] at ok
      rw [lower]
      apply ic _ _ _ _ hc
      intro Δ σ i δ hs hi
      rw [← hs a, ← hs x] at ok
      let ctx : Vals t (flag :: word :: Δ) := .cons (if u = 0 then 1 else 0) (.cons 0 δ)
      have branch : (if u = 0 then
          (yes.lower (there (there (σ a))) (there (there (σ x))) finish).eval ctx h
        else
          (no.lower (there (there (σ a))) (there (there (σ x))) finish).eval ctx h) =
          .ok (ᵖ[y], h) := by
        split at ok <;> rename_i htest
        · rw [ite_eq_left htest]
          exact iy _ _ _ _ ok (finish_ok _ _ _)
        · rw [ite_eq_right htest]
          exact ino _ _ _ _ ok (finish_ok _ _ _)
      have tail := next (there ∘ there ∘ there ∘ σ) here (.cons y ctx) (fun z => hs z) rfl
      by_cases hz : u = 0#32 <;>
        simp [SSA.Block.letE, SSA.Block.ifE, SSA.Block.eval, Pack.select, Pack.get,
          Pack.append, eqWord, Arith.const, SSA.Op.simple, SCF.choose, hi, ctx, hz,
          bind, Except.bind] at branch tail ⊢ <;> erw [branch] <;> exact tail

end
end MLIR.Source
