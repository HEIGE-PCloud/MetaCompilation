module

public import Sys.VM

/-! An executable device and privilege model. An interrupt controller
buffers one word. The environment can offer another when the slot is free.
All operations are model transitions, with no privileged host execution. -/
open MetaCompilation.Runtime

namespace Sys.VM
@[expose] public section

inductive Mode where
  | user | handler
  deriving DecidableEq

structure Machine where
  mode : Mode := .user
  table : List UInt32 := []
  pending : Option UInt32 := none
  accepted : List UInt32 := []
  delivered : List UInt32 := []

inductive Action where
  | arrive (word : UInt32)
  | interrupt
  | readDevice
  | install (table : List UInt32)
  | resume
  | translateUser (address : UInt32)

inductive Reply where
  | ok | denied | busy
  | value (x : UInt32)
  | address (physical : Nat)
  deriving DecidableEq

def step (s : Machine) : Action → Machine × Reply
  | .arrive word =>
    match s.pending with
    | none => ({s with pending := some word, accepted := s.accepted ++ [word]}, .ok)
    | some _ => (s, .busy)
  | .interrupt =>
    if s.mode = .user ∧ s.pending.isSome then ({s with mode := .handler}, .ok) else (s, .busy)
  | .readDevice =>
    if s.mode = .handler then
      match s.pending with
      | some x => ({s with pending := none, delivered := s.delivered ++ [x]}, .value x)
      | none => (s, .busy)
    else (s, .denied)
  | .install table =>
    if s.mode = .handler then ({s with table}, .ok) else (s, .denied)
  | .resume =>
    if s.mode = .handler then ({s with mode := .user}, .ok) else (s, .denied)
  | .translateUser addr =>
    let physical := resolve s.table addr
    if physical = 0 then (s, .denied) else (s, .address physical)

def Machine.Valid (s : Machine) : Prop := s.accepted = s.delivered ++ s.pending.toList

theorem Machine.Valid.step_ok {s : Machine} (v : s.Valid) (a : Action) : (step s a).1.Valid := by
  unfold Valid at *
  cases a <;> simp only [step] <;> split <;> simp_all
  split <;> simp_all

theorem user_isolation (s : Machine) (user : s.mode = .user) (table : List UInt32) :
    step s (.install table) = (s, .denied) ∧ step s .readDevice = (s, .denied) ∧
      step s .resume = (s, .denied) := by simp [step, user]

/-- Use the same success and failure convention at the compiled lookup
boundary and in the interrupt model. -/
theorem lookup_reply (s : Machine) {ρ : Env [.slice, .u32]}
    (post : (lookupSpec s.table).post ρ h hist result after events) :
    step s (.translateUser (ρ (.there .here))) =
      (s, if result.toNat = 0 then .denied else .address result.toNat) := by
  simp only [step, post.1]
  split <;> rfl

/-- A successful translation is tied to a present, user-accessible entry in
the current table. An absent page never obtains a physical address. -/
theorem authorized (s : Machine) (addr : UInt32)
    (ok : (step s (.translateUser addr)).2 = .address pa) :
    ∃ e, s.table[addr.toNat / 4096]? = some e ∧ e.toNat % 4 = 3 ∧
      pa / 4096 = e.toNat / 4096 ∧ pa % 4096 = addr.toNat % 4096 := by
  simp only [step] at ok
  split at ok
  · contradiction
  · rename_i allowed
    cases ok
    unfold resolve at *
    cases h : s.table[addr.toNat / 4096]? with
    | none => simp [h, mapping] at allowed
    | some e =>
      rw [h] at allowed
      exact ⟨e, rfl, mapping_frame allowed⟩

def run (s : Machine) (actions : List Action) : Machine :=
  actions.foldl (fun m a => (step m a).1) s

theorem run_valid {s : Machine} (v : s.Valid) (actions : List Action) : (run s actions).Valid := by
  induction actions generalizing s with
  | nil => exact v
  | cons a as ih => exact ih (v.step_ok a)

/-- Safety for every finite prefix of a service of arbitrary duration. -/
theorem service_prefix (stream : Nat → Action) (n : Nat) :
    (run {} ((List.range n).map stream)).Valid := run_valid (s := {}) rfl _

theorem handle_one (s : Machine) (user : s.mode = .user) (ready : s.pending = some x) :
    run s [.interrupt, .readDevice, .resume] =
      {s with pending := none, delivered := s.delivered ++ [x]} := by
  simp [run, step, user, ready]

example : (run {} [.arrive 7, .arrive 9, .interrupt, .readDevice, .resume,
    .arrive 8, .interrupt, .readDevice, .resume]).delivered = [7, 8] := by decide

end
end Sys.VM
