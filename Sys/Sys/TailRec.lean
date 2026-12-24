module

public import Sys.Safety

/-! Tail calls in Sys. A step either returns its answer or supplies the
arguments of the next call. The first step is unconditional, so even a
maximal initial measure needs only a word-sized loop count. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

abbrev TailShape (a b : Ty) := Ty.prod .bool (.prod b a)

def Program.tailRec (bound : Expr Γ .u32) (start : Expr Γ a)
    (step : Program [a] (TailShape a b)) : Program Γ b :=
  .bind (.ret (.pair bound start)) <|
  .bind (.ret (.snd (.var .here))) <|
  .bind (.call step (.cons .here .nil)) <|
  .bind (.fold (.fst (.var (.there (.there .here)))) (.var .here)
    (.branch (.fst (.var (.there .here))) (.ret (.var (.there .here)))
      (.bind (.ret (.snd (.snd (.var (.there .here))))) (.call step (.cons .here .nil))))) <|
  .bind (.check true (.fst (.var .here))) <|
  .ret (.fst (.snd (.var (.there .here))))

namespace Tail

variable (step : α → Sys (Bool × β × α))

def finish (z : Bool × β × α) : Sys β := do
  check true z.1
  return z.2.1

def run : Nat → α → Sys β
  | 0, x => step x >>= finish
  | n + 1, x => do
    let z ← step x
    if z.1 then return z.2.1 else run n z.2.2

def advance (_ : Nat) (z : Bool × β × α) : Sys (Bool × β × α) :=
  if z.1 then pure z else step z.2.2

theorem stopped (n i : Nat) (z : Bool × β × α) (done : z.1 = true) :
    foldFrom (advance step) n i z = pure z := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [foldFrom, advance, done, ih]

theorem lower (n i : Nat) (x : α) :
    (step x >>= fun z => foldFrom (advance step) n i z >>= finish) = run step n x := by
  induction n generalizing i x with
  | zero => simp [foldFrom, run]
  | succ n ih =>
    rw [run]
    apply congrArg (fun k => step x >>= k)
    funext z
    cases e : z.1
    · simp [foldFrom, advance, e, bind_assoc, ih]
    · rw [stopped step _ _ z e]
      simp [finish, check, e]

theorem run_rule (I : α → Heap → History → Prop) (rank : α → Nat)
    {Q : Post β} {n : Nat} (init : I x h hist ∧ rank x ≤ n)
    (next : ∀ args heap log, I args heap log →
      (step args).Triple p heap log fun z after events =>
        if z.1 then Q z.2.1 after events else I z.2.2 after events ∧ rank z.2.2 < rank args) :
    (run step n x).Triple p h hist Q := by
  induction n generalizing x h hist with
  | zero =>
    rw [run]
    apply Triple.bind
    apply (next _ _ _ init.1).mono
    rintro ⟨stop, ans, args⟩ heap events ok
    cases stop <;> simp at ok
    · omega
    · simp [finish, check]
      exact triple_pure ok
  | succ n ih =>
    rw [run]
    apply Triple.bind
    apply (next _ _ _ init.1).mono
    rintro ⟨stop, ans, args⟩ heap events ok
    cases stop <;> simp at ok ⊢
    · exact ih ⟨ok.1, by omega⟩
    · exact triple_pure ok

end Tail

variable {bound : Expr Γ .u32} {start : Expr Γ a} {step : Program [a] (TailShape a b)}

theorem Program.tailRec_denote (ρ : Env Γ) :
    (Program.tailRec bound start step).denote ρ =
      Tail.run (fun x => step.denote (Env.push Env.empty x)) (bound.eval ρ).toNat (start.eval ρ) := by
  simp only [Program.tailRec, Program.denote, Expr.eval, Args.eval, Env.iter, Env.push, pure_bind]
  exact Tail.lower (α := Value a) (β := Value b) (fun x => step.denote (Env.push Env.empty x))
    (bound.eval ρ).toNat 0 (start.eval ρ)

/-- Verify one call, including all changes to the heap and request history. -/
theorem Program.tailRec_rule {ρ : Env Γ} {Q : Post (Value b)}
    (I : Value a → Heap → History → Prop) (rank : Value a → Nat)
    (init : I (start.eval ρ) h hist ∧ rank (start.eval ρ) ≤ (bound.eval ρ).toNat)
    (next : ∀ args heap log, I args heap log →
      (step.denote (Env.push Env.empty args)).Triple p heap log fun z after events =>
        if z.1 then Q z.2.1 after events else I z.2.2 after events ∧ rank z.2.2 < rank args) :
    ((Program.tailRec bound start step).denote ρ).Triple p h hist Q := by
  rw [tailRec_denote]
  exact Tail.run_rule _ I rank init next

end
end Sys
