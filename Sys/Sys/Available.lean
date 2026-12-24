module
public import Sys.Rename

/-! Previously bound pure expressions remain available across effects.
The cache contains no reads, calls, checked operations or allocations. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

deriving instance DecidableEq for Ty
deriving instance DecidableEq for MetaCompilation.Runtime.Var
deriving instance DecidableEq for Expr

def Renaming.drop : Renaming (a :: Γ) Γ
  | _, .here => none
  | _, .there v => some v

theorem Renaming.drop_rel (ρ : Env Γ) (x : Value a) :
    Renaming.Rel drop (ρ.push x) ρ := by
  intro t v w eq
  cases v <;> cases eq
  rfl

structure Available (Γ : List Ty) where
  find : ∀ {t}, Expr Γ t → Option (Var Γ t)

namespace Available
def empty : Available Γ := ⟨fun _ => none⟩

def Valid (c : Available Γ) (ρ : Env Γ) :=
  ∀ {t} (e : Expr Γ t) v, c.find e = some v → ρ v = e.eval ρ

theorem empty_valid (ρ : Env Γ) : empty.Valid ρ := by
  intro t e v eq
  contradiction

def push (c : Available Γ) (known : Option (Expr Γ a)) : Available (a :: Γ) where
  find {t} e := do
    let prev ← e.remap Renaming.drop
    if ht : a = t then
      if known = some (ht.symm ▸ prev) then
        return ht ▸ (Var.here : Var (a :: Γ) a)
    return .there (← c.find prev)

theorem Valid.push {c : Available Γ} {ρ : Env Γ} (hc : c.Valid ρ)
    {known : Option (Expr Γ a)} {x : Value a} (hx : ∀ e, known = some e → e.eval ρ = x) :
    (c.push known).Valid (ρ.push x) := by
  intro t e v hv
  simp only [Available.push, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨prev, hp, eq⟩ := hv
  rw [← Expr.remap_eval (Renaming.drop_rel ρ x) hp]
  by_cases ht : a = t
  · subst t
    rw [dite_eq_left rfl] at eq
    split at eq
    · rename_i found
      cases eq
      exact (hx prev found).symm
    · obtain ⟨w, hw, heq⟩ := Option.bind_eq_some_iff.mp eq
      cases heq
      exact hc prev w hw
  · rw [dite_eq_right ht] at eq
    obtain ⟨w, hw, heq⟩ := Option.bind_eq_some_iff.mp eq
    cases heq
    exact hc prev w hw

def prefer (c : Available Γ) (x fallback : Expr Γ a) : Expr Γ a :=
  match c.find x with
  | some v => .var v
  | none => fallback

theorem Valid.prefer {c : Available Γ} {ρ : Env Γ} (hc : c.Valid ρ)
    (x y : Expr Γ a) (eq : y.eval ρ = x.eval ρ) :
    (c.prefer x y).eval ρ = x.eval ρ := by
  unfold Available.prefer
  split
  · exact hc _ _ (by assumption)
  · exact eq

def visit (c : Available Γ) : Expr Γ a → Expr Γ a
  | .var v => .var v
  | .const x => .const x
  | .unit => .unit
  | .bool b => .bool b
  | .pair x y => c.prefer (.pair x y) (.pair (c.visit x) (c.visit y))
  | .fst p => c.prefer (.fst p) (.fst (c.visit p))
  | .snd p => c.prefer (.snd p) (.snd (c.visit p))
  | .singleton x => c.prefer (.singleton x) (.singleton (c.visit x))
  | .integer k x => .integer k x
  | .logic op x y => c.prefer (.logic op x y) (.logic op (c.visit x) (c.visit y))
  | .negate x => c.prefer (.negate x) (.negate (c.visit x))
  | .intOp op x y => c.prefer (.intOp op x y) (.intOp op (c.visit x) (c.visit y))
  | .intShift left x y => c.prefer (.intShift left x y) (.intShift left (c.visit x) (c.visit y))
  | .intCmp equal x y => c.prefer (.intCmp equal x y) (.intCmp equal (c.visit x) (c.visit y))
  | .intCast dest x => c.prefer (.intCast dest x) (.intCast dest (c.visit x))
  | .fromWord dest x => c.prefer (.fromWord dest x) (.fromWord dest (c.visit x))
  | .toWord x => c.prefer (.toWord x) (.toWord (c.visit x))
  | .shl x y => c.prefer (.shl x y) (.shl (c.visit x) (c.visit y))
  | .shr x y => c.prefer (.shr x y) (.shr (c.visit x) (c.visit y))
  | .band x y => c.prefer (.band x y) (.band (c.visit x) (c.visit y))
  | .bor x y => c.prefer (.bor x y) (.bor (c.visit x) (c.visit y))
  | .bxor x y => c.prefer (.bxor x y) (.bxor (c.visit x) (c.visit y))
  | .sub x y => c.prefer (.sub x y) (.sub (c.visit x) (c.visit y))
  | .eq x y => c.prefer (.eq x y) (.eq (c.visit x) (c.visit y))
  | .lt x y => c.prefer (.lt x y) (.lt (c.visit x) (c.visit y))
  | .add x y => c.prefer (.add x y) (.add (c.visit x) (c.visit y))
  | .mul x y => c.prefer (.mul x y) (.mul (c.visit x) (c.visit y))

theorem Valid.visit {c : Available Γ} {ρ : Env Γ} (hc : c.Valid ρ)
    (x : Expr Γ a) : (c.visit x).eval ρ = x.eval ρ := by
  induction x <;> simp only [Available.visit] <;> apply hc.prefer <;> simp only [Expr.eval, *]

end Available
end
end Sys
