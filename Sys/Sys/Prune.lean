module
public import Sys.Available

open MetaCompilation.Runtime

namespace Sys.Program
@[expose] public section

/-- Replace aliases by the original variable. For any other pure binding
the renaming succeeds only when the result is unused. -/
def alias : Expr Γ a → Renaming (a :: Γ) Γ
  | .var w => fun v => match v with
    | .here => some w
    | .there u => some u
  | _ => Renaming.drop

theorem alias_rel (ρ : Env Γ) (e : Expr Γ a) :
    Renaming.Rel (alias e) (ρ.push (e.eval ρ)) ρ := by
  cases e <;> try exact Renaming.drop_rel _ _
  intro t v w eq
  cases v <;> cases eq <;> rfl

def prune : Program Γ a δ → Program Γ a δ
  | .bind (.ret e) next =>
    match next.remap (alias e) with
    | some smaller => smaller
    | none => .bind (.ret e) next
  | .branch (.bool true) yes _ => yes
  | .branch (.bool false) _ no => no
  | .switch (.const n) l r =>
    if n = 0 then l else if n = 1 then r else .switch (.const n) l r
  | .fold (.const 0) init _ => .ret init
  | x => x

theorem prune_denote {self : RecMeaning δ} (x : Program Γ a δ) (ρ : Env Γ) : x.prune.denote ρ self = x.denote ρ self := by
  unfold prune
  split
  · split
    · rename_i eq
      simp only [denote, pure_bind]
      exact remap_denote (alias_rel ρ _) eq
    · rfl
  · rfl
  · rfl
  · split
    · simp_all [denote, Expr.eval]
    · split <;> simp_all [denote, Expr.eval]
  · rfl
  · rfl

theorem prune_supported (x : Program Γ a δ) (h : x.Supported p t) : x.prune.Supported p t := by
  unfold prune
  split
  · split
    · rename_i eq
      exact remap_supported eq h.2
    · exact h
  · exact h.1
  · exact h.2
  · split
    · exact h.1
    · split
      · exact h.2
      · exact h
  · trivial
  · exact h

end
end Sys.Program
