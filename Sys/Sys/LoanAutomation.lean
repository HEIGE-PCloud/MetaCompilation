module
public import Sys.Audit
public import Sys.Automation

open MetaCompilation.Runtime

namespace Sys.Loan
@[expose] public section

/-- A concrete conflict names the opening and offending operations
in the inferred memory trace. -/
structure Conflict where
  opening : Nat
  site : Nat
  loan : Claim
  operation : Event
  deriving Repr, DecidableEq

def inspect (opening site : Nat) (loan : Claim) : List Event → Option Conflict
  | [] => none
  | op :: rest =>
    if opening < site ∧ op.Allowed opening loan then inspect opening (site + 1) loan rest
    else some ⟨opening, site, loan, op⟩

def diagnose (site : Nat) : List Event → Option Conflict
  | [] => none
  | e :: rest =>
    match e.effect with
    | .lend loan =>
      match inspect site (site + 1) loan (rest.take (extent site rest)) with
      | none => diagnose (site + 1) rest
      | some conflict => some conflict
    | _ => diagnose (site + 1) rest

theorem inspect_ok : inspect opening site loan es = none ↔ Guard opening site loan es := by
  induction es generalizing site with
  | nil => simp [inspect, Guard]
  | cons op es ih =>
    rw [inspect, Guard, at_iff]
    split <;> simp_all

theorem diagnose_ok : diagnose site es = none ↔ ValidFrom site es := by
  induction es generalizing site with
  | nil => simp [diagnose, ValidFrom]
  | cons e es ih =>
    rw [diagnose, ValidFrom]
    cases e.effect with
    | lend loan =>
      simp only [← inspect_ok]
      cases inspect site (site + 1) loan (es.take (extent site es)) <;> simp [ih]
    | _ => simp [ih]

def State.conflict (st : State) : Option Conflict := diagnose 0 st.events

theorem State.conflict_free (st : State) : st.conflict = none ↔ st.Valid := diagnose_ok

/-- Normalize the instrumented program. Supply memory equations for
symbolic inputs and unfold the source definitions used at call sites. -/
macro "sys_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [Program.analyze, initial, input, Origin.paths, Origin.fst, Origin.snd,
     Program.audit, Program.effect, Program.eval, Program.read, Program.write,
     Program.free, Args.eval, Env.iter, Env.push, Expr.eval, Names.args, Names.push,
     Names.expr, attach, Result.bind, State.lend, State.access, Accept, ReturnLive,
     Bool.false_eq_true, ite_true, ite_false, UInt32.ofBitVec_toBitVec]))

/-- Infer each lifetime, then try to separate the ranges at each site.
An unproved site retains the opening, site number, claim and operation. -/
macro "sys_loans" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [State.Valid, State.events, Origin.paths, ValidFrom,
     extent, Guard, Claim.ofWindow, Window.cut, Slice.full]
   repeat' first
     | assumption
     | rfl
     | apply And.intro
     | (solve | simp [at_iff, Event.Allowed, Effect.Allowed, Claim.Compatible, Claim.Apart] <;> omega)))

theorem Checked.trace {code : Program Γ t} (checked : Checked code p P Q)
    (pre : P ρ h) (handler : p.Handler) :
    ∃ x after hist st, code.analyze handler ρ h = (hist, .ok ((x, st), after)) ∧
      st.Valid ∧ st.conflict = none ∧ ReturnLive (a := t) x after ∧ Q ρ h x after hist := by
  have ok := checked _ _ pre handler
  cases e : code.analyze handler ρ h with
  | mk hist result =>
    rw [e] at ok
    rcases result with fault | ⟨⟨x, st⟩, after⟩
    · exact False.elim ok
    · exact ⟨x, after, hist, st, rfl, ok.1, st.conflict_free.mpr ok.1, ok.2⟩

theorem grant (handler : Policy.reliable.Handler) (hist : History) (n : UInt32) :
    (handler hist (.allocate n)).val = true := (handler hist (.allocate n)).property

theorem boundedGrant (handler : (allocator t).Handler) (hist : History) (n : UInt32) :
    (handler hist (.allocate n)).val = decide (4 * n.toNat < t.limit) :=
  (handler hist (.allocate n)).property

/-- Discharge simple local allocation proofs directly. Symbolic accesses
into caller memory can use sys_trace and explicit memory lemmas instead. -/
macro "sys_check" : tactic => `(tactic|
  (intro ρ h pre handler
   sys_trace
   all_goals simp (config := {failIfUnchanged := false}) [grant, boundedGrant, IndexWidth.limit,
     IndexWidth.bits, Window.sub, Window.cut, Window.width, Window.store, Window.load, Slice.full,
     Slice.length, Slice.store, Slice.load, Heap.lookup, Heap.store, Heap.load, Heap.dealloc,
     Slice.index, Bind.bind, Except.bind, Pure.pure, Except.pure, Array.setIfInBounds, Array.set_push]
   all_goals sys_loans))


end
end Sys.Loan
