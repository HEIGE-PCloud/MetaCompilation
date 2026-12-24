module

public import MLIR.Safety

/-! Observable requests at the boundary of the sequential machine. A handler
chooses a permitted reply using the previous events. Safety quantifies over
all such choices, including different replies to repeated requests. -/
namespace MLIR
@[expose] public section

inductive Request where
  | allocate (words : UInt32)
  | foreign (name : String) (x y : UInt32)
  | call (name : String) (args : List Word) (before : Heap)

abbrev Request.Reply : Request → Type
  | .allocate _ => Bool
  | .foreign .. => UInt32
  | .call .. => Outcome

abbrev Event := Sigma Request.Reply
/-- Newest event first, so extending the history is constant time. -/
abbrev History := List Event

/-- A policy must admit a reply for every request. This prevents a policy
with no possible executions from certifying an unsafe program. -/
structure Policy where
  permits : History → (q : Request) → q.Reply → Prop
  fallback : ∀ h q, {answer : q.Reply // permits h q answer}

abbrev Policy.Handler (p : Policy) := ∀ h q, {answer : q.Reply // p.permits h q answer}

def Policy.reliable : Policy where
  permits _ q := match q with
    | .allocate _ => fun ok => ok = true
    | .foreign .. => fun _ => True
    | .call .. => fun _ => True
  fallback _ q := match q with
    | .allocate _ => ⟨true, rfl⟩
    | .foreign .. => ⟨0, trivial⟩
    | .call _ _ before => ⟨.ok (0, before), trivial⟩

def Policy.unrestricted : Policy where
  permits _ _ _ := True
  fallback _ q := ⟨(Policy.reliable.fallback [] q).val, trivial⟩

inductive Action (σ : Type) where
  | silent (step : Step σ)
  | ask (q : Request) (resume : q.Reply → Step σ)

def Action.perform (act : Action σ) {p : Policy} (handler : p.Handler) (h : History) :
    History × Step σ :=
  match act with
  | .silent step => (h, step)
  | .ask q resume =>
    let reply := (handler h q).val
    (⟨q, reply⟩ :: h, resume reply)

structure System (σ : Type) where
  action : σ → Action σ

namespace System

/-- Keep the history even on a fault or fuel exhaustion. -/
def run (sys : System σ) {p : Policy} (handler : p.Handler) :
    Nat → σ → History → History × Option Outcome
  | 0, _, h => (h, none)
  | n + 1, s, h =>
    match (sys.action s).perform handler h with
    | (h', .stop r) => (h', some r)
    | (h', .next t) => run sys handler n t h'

def Safe (sys : System σ) (p : Policy) (s : σ) : Prop :=
  ∀ (handler : p.Handler) n f, (sys.run handler n s []).2 ≠ some (.error f)

end System

namespace Frame

def allocation : Frame → Option UInt32
  | .start (.letE (.alloc n) _) _ _ => some n
  | _ => none

/-- Ask before allocation. A refusal terminates this fragment immediately.
No ordinary instruction can observe a fabricated reference on failure. -/
def system : System Frame where
  action s := match s.allocation with
    | none => .silent s.step
    | some n => .ask (.allocate n) fun ok =>
      if ok then s.step else .stop (.error .allocationFailed)

theorem run_reliable (handler : Policy.reliable.Handler) (n : Nat) (s : Frame) (h : History) :
    (system.run handler n s h).2 = machine.run n s := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih =>
    have agree : ((system.action s).perform handler h).2 = machine.step s := by
      simp only [system, machine]
      cases s.allocation with
      | none => rfl
      | some size =>
        have yes : (handler h (.allocate size)).val = true := (handler h (.allocate size)).property
        simp [Action.perform, yes]
    rw [System.run, Machine.run, ← agree]
    cases (system.action s).perform handler h with
    | mk history move => cases move with
      | stop => rfl
      | next t => exact ih t history

theorem safe_reliable (s : Frame) :
    system.Safe Policy.reliable s ↔ machine.Safe s := by
  rw [Machine.safe_iff_run]
  constructor
  · intro safe n f
    rw [← run_reliable Policy.reliable.fallback n s []]
    exact safe _ n f
  · intro safe handler n f
    rw [run_reliable]
    exact safe n f

/-- An allocation at the current instruction needs an assumption about
the environment. Refusal is a one-step counterexample. -/
theorem unsafe_if_denied {s : Frame} {n : UInt32} (req : s.allocation = some n)
    {p : Policy} (allowed : p.permits [] (.allocate n) false) :
    ¬ system.Safe p s := by
  let deny : p.Handler := fun h q => match h, q with
    | [], .allocate k =>
      if eq : k = n then ⟨false, eq.symm ▸ allowed⟩ else p.fallback [] (.allocate k)
    | h, q => p.fallback h q
  intro safe
  apply safe deny 1 .allocationFailed
  simp [System.run, system, req, Action.perform, deny]

end Frame

theorem Verified.safe_reliable {P : Pre Γ} (p : Verified P) (ρ : Inputs Γ) (h : Heap)
    (pre : P ρ h) : Frame.system.Safe Policy.reliable (.start p.code ρ h) :=
  (Frame.safe_reliable _).mpr (p.safe ρ h pre)

end
end MLIR
