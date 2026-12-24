module
public import Sys.Safety

/-! Bounded general recursion. A successful entry needs room for the
current frame and all its descendants on any one call path. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

def Args.collect : (Δ : List Ty) → (∀ {a}, Var Δ a → Var Γ a) → Args Γ Δ
  | [], _ => .nil
  | _ :: rest, f => .cons (f .here) (collect rest (fun i => f (.there i)))

theorem Args.eval_collect (ρ : Env Γ) (Δ : List Ty) (f : ∀ {a}, Var Δ a → Var Γ a) :
    @Eq (Env Δ) ((collect Δ f).eval ρ) (fun {_} i => ρ (f i)) := by
  induction Δ with
  | nil => funext a i; cases i
  | cons t rest ih =>
    funext a i
    cases i with
    | here => rfl
    | there j => exact congrArg (fun env : Env rest => env j) (ih (fun i => f (.there i)))

def Program.recFun (depth : Nat) (body : Program Γ a (some (Γ, a))) : Program Γ a :=
  .recursive depth body (Args.collect Γ (fun i => i))

/-- Prove the function contract once, assuming it for smaller invocations.
The precondition and rank may depend on the current heap and history. -/
theorem Program.recFun_correct {depth : Nat} {body : Program Γ a (some (Γ, a))}
    {p : Policy} {P : Env Γ → Heap → History → Prop}
    {Q : Env Γ → Heap → History → Post (Value a)}
    (rank : Env Γ → Heap → History → Nat)
    (bound : ∀ ρ h hist, P ρ h hist → rank ρ h hist < depth)
    (step : ∀ (self : Env Γ → Sys (Value a)) ρ h hist, P ρ h hist →
      (∀ η heap events, rank η heap events < rank ρ h hist → P η heap events →
        (self η).Triple p heap events (Q η heap events)) →
      (body.denote ρ self).Triple p h hist (Q ρ h hist)) :
    ∀ (ρ : Env Γ) h hist, P @ρ h hist → ((recFun depth body).denote ρ).Triple p h hist (Q @ρ h hist) := by
  have run (n : Nat) : ∀ ρ h hist, rank ρ h hist < n → P ρ h hist →
      (recursiveMeaning (fun call env => body.denote env call) n ρ).Triple p h hist (Q ρ h hist) := by
    induction n with
    | zero => intro _ _ _ impossible; omega
    | succ n ih =>
      intro ρ h hist fits pre
      simp only [recursiveMeaning, descend]
      apply step _ _ _ _ pre
      intro η heap events smaller
      exact ih η heap events (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ fits))
  intro ρ h hist pre
  rw [recFun, denote, Args.eval_collect]
  exact run depth ρ h hist (bound ρ h hist pre) pre

/-- Use the smaller-call hypothesis from `recFun_correct`. Try scoped
arithmetic rules on the decrease and precondition. Keep the continuation
and any unsolved conditions available for ordinary Lean proofs. -/
macro "sys_recur " ih:ident : tactic => `(tactic|
  (refine Sys.Triple.mono ($ih _ _ _ ?decrease ?precondition) ?_
   case' decrease => simp (config := {failIfUnchanged := false}) only [Args.eval, Env.push] <;> try grind
   case' precondition => simp (config := {failIfUnchanged := false}) only [Args.eval, Env.push] <;> try grind))

end
end Sys
