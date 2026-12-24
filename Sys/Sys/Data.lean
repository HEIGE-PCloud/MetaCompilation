module
public import Sys.Representation

open MetaCompilation.Runtime

namespace Sys
@[expose] public section

open Representation
variable {Γ : List Ty} {t a b : Ty}

def Expr.inl (b : Ty) [pad : Padding b] (x : Expr Γ a) : Expr Γ (.prod .u32 (.prod a b)) :=
  .pair (.const 0) (.pair x pad.term)

def Expr.inr (a : Ty) [pad : Padding a] (y : Expr Γ b) : Expr Γ (.prod .u32 (.prod a b)) :=
  .pair (.const 1) (.pair pad.term y)

def Expr.noneE (a : Ty) [pad : Padding a] : Expr Γ (.prod .u32 a) :=
  .pair (.const 0) pad.term

def Expr.someE (x : Expr Γ a) : Expr Γ (.prod .u32 a) :=
  .pair (.const 1) x

/-- Keep pattern arity in the type even when the body ignores its binders. -/
structure Arm (Γ : List Ty) (t : Ty) (arity : Nat) (scope : RecScope := none) where
  body : Program Γ t scope

def Arm.binders (n : Nat) (p : Program Γ t δ) : Arm Γ t n δ := ⟨p⟩

def Program.matchOption (e : Expr Γ (.prod .u32 a)) (no : Program Γ t δ)
    (yes : Program (a :: Γ) t δ) : Program Γ t δ :=
  .switch (.fst e) no (.bind (.ret (.snd e)) yes)

def Program.matchSum (e : Expr Γ (.prod .u32 (.prod a b))) (l : Program (a :: Γ) t δ)
    (r : Program (b :: Γ) t δ) : Program Γ t δ :=
  .switch (.fst e) (.bind (.ret (.fst (.snd e))) l) (.bind (.ret (.snd (.snd e))) r)

variable {α β : Type} (u : Representation α) (v : Representation β)
  [p : Padding u.shape] [q : Padding v.shape] (ρ : Env Γ)

theorem Expr.eval_inl (e : Expr Γ u.shape) (x : α) (h : e.eval ρ = u.pack x) :
    (e.inl v.shape).eval ρ = (choice u v).pack (.inl x) := by
  simp only [inl, eval, h, q.eval]; rfl

theorem Expr.eval_inr (e : Expr Γ v.shape) (y : β) (h : e.eval ρ = v.pack y) :
    (e.inr u.shape).eval ρ = (choice u v).pack (.inr y) := by
  simp only [inr, eval, h, p.eval]; rfl

theorem Expr.eval_some (e : Expr Γ u.shape) (x : α) (h : e.eval ρ = u.pack x) :
    e.someE.eval ρ = (optional u).pack (some x) := by
  simp only [someE, eval, h]; rfl

theorem Expr.eval_none :
    (Expr.noneE u.shape).eval ρ = (optional u).pack none := by
  simp only [noneE, eval, p.eval]; rfl

theorem Program.denote_matchOption (e : Expr Γ (optional u).shape)
    (no : Program Γ t) (yes : Program (u.shape :: Γ) t)
    (x : Option α) (h : (optional u).decode (e.eval ρ) = some x) :
    (matchOption e no yes).denote ρ =
      match x with
      | none => no.denote ρ
      | some a => yes.denote (Env.push ρ (u.pack a)) := by
  have eq := ((optional u).canonical _ _ h).symm
  cases x <;> simp only [pure_bind, matchOption, denote, Expr.eval, eq] <;> rfl

theorem Program.denote_matchSum (e : Expr Γ (choice u v).shape)
    (l : Program (u.shape :: Γ) t) (r : Program (v.shape :: Γ) t)
    (x : Sum α β) (h : (choice u v).decode (e.eval ρ) = some x) :
    (matchSum e l r).denote ρ =
      match x with
      | .inl a => l.denote (Env.push ρ (u.pack a))
      | .inr b => r.denote (Env.push ρ (v.pack b)) := by
  have eq := ((choice u v).canonical _ _ h).symm
  cases x <;> simp only [pure_bind, matchSum, denote, Expr.eval, eq] <;> rfl

end
end Sys
