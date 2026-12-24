module

public import MLIR.Semantics
public import MetaCompilation.Runtime.Execution

open MetaCompilation.Runtime

namespace MLIR
@[expose] public section

/-- Pack the current typing context together with its matching environment.
A let instruction extends both for the next step. -/
inductive Frame where
  | start (p : Block Γ) (ρ : Inputs Γ) (h : Heap)

namespace Frame

def resume (r : Except Fault (α × Heap)) (k : α → Heap → Frame) : Step Frame :=
  match r with
  | .ok (x, h) => .next (k x h)
  | .error f => .stop (.error f)

/-- Each step performs one instruction. In particular, a branch enters only
the chosen block. Operation semantics are shared with the direct evaluator. -/
def step : Frame → Step Frame
  | .start (.ret x) ρ h => .stop (.ok (ρ x, h))
  | .start (.letE op body) ρ h =>
    resume (op.eval ρ h) fun x h' => .start body (Env.push ρ x) h'
  | .start (.store (n := n) x a i body) ρ h =>
    resume (Heap.store n (ρ a) (ρ i) (ρ x) h) fun _ h' => .start body ρ h'
  | .start (.dealloc (n := n) a body) ρ h =>
    resume (Heap.dealloc n (ρ a) h) fun _ h' => .start body ρ h'
  | .start (.branch c yes no) ρ h =>
    .next (.start (if ρ c = true then yes else no) ρ h)

def machine : Machine Frame := ⟨step⟩

private theorem finishes_resume {s : Frame} (r : Except Fault (α × Heap))
    (k : α → Heap → Frame) (result : α → Heap → Outcome)
    (e : step s = resume r k)
    (ih : ∀ x h, machine.Finishes (k x h) (result x h)) :
    machine.Finishes s (r >>= fun (x, h) => result x h) := by
  cases r with
  | error => exact .stop e
  | ok v => exact .next e (ih v.1 v.2)

theorem finishes_eval (p : Block Γ) (ρ : Inputs Γ) (h : Heap) :
    machine.Finishes (.start p ρ h) (p.eval ρ h) := by
  induction p generalizing h with
  | ret x => exact .stop rfl
  | letE op body ih =>
    exact finishes_resume (op.eval ρ h)
      (fun x h' => .start body (Env.push ρ x) h')
      (fun x h' => body.eval (Env.push ρ x) h') rfl (fun x => ih (Env.push ρ x))
  | @store Γ n x a i body ih =>
    exact finishes_resume (Heap.store n (ρ a) (ρ i) (ρ x) h)
      (fun _ => .start body ρ) (fun _ => body.eval ρ) rfl (fun _ => ih ρ)
  | @dealloc Γ n a body ih =>
    exact finishes_resume (Heap.dealloc n (ρ a) h)
      (fun _ => .start body ρ) (fun _ => body.eval ρ) rfl (fun _ => ih ρ)
  | branch c yes no iy ino =>
    by_cases hc : ρ c = true
    · simp only [Block.eval, Block.evalWith, hc]
      exact .next (by simp [machine, step, hc]) (iy ρ h)
    · simp only [Block.eval, Block.evalWith, hc]
      exact .next (by simp [machine, step, hc]) (ino ρ h)

theorem finishes_iff_eval (p : Block Γ) (ρ : Inputs Γ) (h : Heap) (r : Outcome) :
    machine.Finishes (.start p ρ h) r ↔ p.eval ρ h = r := by
  constructor
  · exact machine.deterministic (finishes_eval p ρ h)
  · rintro rfl; exact finishes_eval p ρ h

/-- Every finite block returns or faults. Safety alone suffices for a
normal return on this fragment, even though a general machine can diverge. -/
theorem safe_iff_eval (p : Block Γ) (ρ : Inputs Γ) (h : Heap) :
    machine.Safe (.start p ρ h) ↔ ∃ x h', p.eval ρ h = .ok (x, h') := by
  simp only [Machine.Safe, finishes_iff_eval]
  cases p.eval ρ h with
  | error => simp
  | ok v => cases v; simp

end Frame
end
end MLIR
