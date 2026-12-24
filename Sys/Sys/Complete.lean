module
public import Sys.Eval

/-! Executing the interpreter symbolically is another way to discharge
source verification conditions. A handler may inspect the full history.
It can choose any permitted reply at a node and follow any handler later. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

private theorem Trace.future {p : Policy} {a b : p.Handler} (t : Trace α n)
    (agree : ∀ later q, hist.length ≤ later.length → a later q = b later q) :
    t.run a hist = t.run b hist := by
  induction t generalizing hist with
  | cut | done | fault => rfl
  | tau _ ih => exact ih agree
  | ask q k ih =>
    simp only [run, agree hist q (Nat.le_refl _)]
    exact ih _ (fun later req lt => agree later req (Nat.le_trans (Nat.le_succ _) lt))

theorem Trace.valid_of_runs (t : Trace α n) (p : Policy) (hist : History) (Q : Post α)
    (all : ∀ handler : p.Handler, match t.run handler hist with
      | (_, none) => True
      | (_, some (.error _)) => False
      | (events, some (.ok (x, h))) => Q x h events) : t.Valid p Q hist := by
  induction t generalizing hist with
  | cut | done | fault => exact all p.fallback
  | tau _ ih => exact ih hist all
  | ask q k ih =>
    intro r allowed
    apply ih
    intro handler
    classical
    let choose : p.Handler := fun past req =>
      if same : (past, req) = (hist, q) then
        (show {answer : req.Reply // p.permits past req answer} from by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          exact ⟨r, allowed⟩)
      else handler past req
    have here : (choose hist q).val = r := by simp [choose]
    have rest : (k r).run choose (⟨q, r⟩ :: hist) = (k r).run handler (⟨q, r⟩ :: hist) := by
      apply Trace.future
      intro later req lt
      have diff : later ≠ hist := by intro eq; simp [eq] at lt; omega
      simp [choose, diff]
    specialize all choose
    simp only [run, here, rest] at all
    exact all

theorem Program.triple_of_eval (code : Program Γ t) (ρ : Env Γ) (h : Heap) (Q : Post (Value t))
    (all : ∀ handler : p.Handler, ∃ x after hist,
      code.eval handler ρ h [] = (hist, .ok (x, after)) ∧ Q x after hist) :
    (code.denote ρ).Triple p h [] Q := by
  intro n
  apply Trace.valid_of_runs
  intro handler
  obtain ⟨x, after, hist, ok, post⟩ := all handler
  obtain ⟨m, done⟩ := (code.finishes handler ρ h []).run
  rw [ok] at done
  cases e : ((code.denote ρ).observe n h).run handler [] with
  | mk events result =>
    cases result with
    | none => trivial
    | some out =>
      have later := run_mono (x := code.denote ρ ()) (handler := handler) (h := h) (n := n) e m
      rw [Nat.add_comm, run_mono done n] at later
      change (hist, some (Except.ok (x, after))) = (events, some out) at later
      cases later
      exact post

end
end Sys
