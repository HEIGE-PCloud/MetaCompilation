module

public import MetaCompilation.Runtime.Effects

/-! The meaning of a source program. A finite observation records every
possible reply at each request. Only the interpreter chooses a handler. -/
open MetaCompilation.Runtime
@[expose] public section

inductive Sys.Trace (α : Type) : Nat → Type where
  | cut : Trace α 0
  | done (x : α) (heap : Heap) : Trace α (n + 1)
  | fault (f : Fault) : Trace α (n + 1)
  | tau (next : Trace α n) : Trace α (n + 1)
  | ask (q : Request) (resume : q.Reply → Trace α n) : Trace α (n + 1)

def Sys.Trace.trim : {n : Nat} → Trace α (n + 1) → Trace α n
  | 0, _ => .cut
  | _ + 1, .done x h => .done x h
  | _ + 1, .fault f => .fault f
  | _ + 1, .tau t => .tau t.trim
  | _ + 1, .ask q k => .ask q fun r => (k r).trim

/-- Larger budgets must describe the same computation on every prefix. -/
structure Sys (α : Type) where
  observe : (n : Nat) → Heap → Sys.Trace α n
  coherent : ∀ n h, (observe (n + 1) h).trim = observe n h

namespace Sys

@[ext] theorem ext {x y : Sys α} (h : ∀ n s, x.observe n s = y.observe n s) : x = y := by
  cases x; cases y
  congr
  exact funext fun n => funext (h n)

@[simp] theorem observe_zero (x : Sys α) (h : Heap) : x.observe 0 h = .cut := by
  cases x.observe 0 h; rfl

/-- An atomic state transition consumes no silent steps. -/
def atomic (f : Exec α) : Sys α where
  observe
    | 0, _ => .cut
    | _ + 1, h => match f h with
      | .ok (x, h') => .done x h'
      | .error e => .fault e
  coherent n h := by cases n <;> cases e : f h <;> simp [Trace.trim, e]

def ret (x : α) : Sys α := atomic fun h => .ok (x, h)

def Trace.bind (k : α → Sys β) : {n : Nat} → Trace α n → Trace β n
  | _, .cut => .cut
  | n + 1, .done x h => (k x).observe (n + 1) h
  | _, .fault e => .fault e
  | _, .tau t => .tau (t.bind k)
  | _, .ask q resume => .ask q fun r => (resume r).bind k

theorem Trace.trim_bind (k : α → Sys β) (t : Trace α (n + 1)) :
    (t.bind k).trim = t.trim.bind k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases t with
    | done x h => exact (k x).coherent _ h
    | fault => rfl
    | tau t => exact congrArg Trace.tau (ih t)
    | ask q r => exact congrArg (Trace.ask q) (funext fun x => ih (r x))

def bind (x : Sys α) (k : α → Sys β) : Sys β where
  observe n h := (x.observe n h).bind k
  coherent n h := by rw [Trace.trim_bind, x.coherent]

instance : Monad Sys where
  pure := ret
  bind := bind

private theorem Trace.bind_ret (t : Trace α n) : t.bind ret = t := by
  induction t with
  | cut | done | fault => rfl
  | tau _ ih => exact congrArg Trace.tau ih
  | ask q _ ih => exact congrArg (Trace.ask q) (funext ih)

private theorem Trace.bind_assoc (k : α → Sys β) (g : β → Sys γ) (t : Trace α n) :
    (t.bind k).bind g = t.bind (fun a => Sys.bind (k a) g) := by
  induction t with
  | cut | done | fault => rfl
  | tau _ ih => exact congrArg Trace.tau ih
  | ask q _ ih => exact congrArg (Trace.ask q) (funext ih)

instance : LawfulMonad Sys := LawfulMonad.mk' Sys
  (id_map := fun x => ext fun n h => (x.observe n h).bind_ret)
  (pure_bind := by
    intro α β x f
    apply ext
    intro n h
    cases n with
    | zero => simp
    | succ => rfl)
  (bind_assoc := fun x k g => ext fun n h => (x.observe n h).bind_assoc k g)

def ask (q : Request) : Sys q.Reply where
  observe
    | 0, _ => .cut
    | n + 1, h => .ask q fun r => (ret r).observe n h
  coherent n h := by
    cases n with
    | zero => rfl
    | succ n => exact congrArg (Trace.ask q) (funext fun r => (ret r).coherent n h)

def Trace.run {p : Policy} (handler : p.Handler) :
    {n : Nat} → Trace α n → History → History × Option (Except Fault (α × Heap))
  | _, .cut, hist => (hist, none)
  | _, .done x h, hist => (hist, some (.ok (x, h)))
  | _, .fault f, hist => (hist, some (.error f))
  | _, .tau t, hist => t.run handler hist
  | _, .ask q k, hist =>
    let r := (handler hist q).val
    (k r).run handler (⟨q, r⟩ :: hist)

def run (x : Sys α) {p : Policy} (handler : p.Handler) (n : Nat) (h : Heap) :=
  (x.observe n h).run handler []

def Safe (x : Sys α) (p : Policy) (h : Heap) : Prop :=
  ∀ (handler : p.Handler) n f, (x.run handler n h).2 ≠ some (.error f)

def Terminates (x : Sys α) (p : Policy) (h : Heap) : Prop :=
  ∀ handler : p.Handler, ∃ n a h', (x.run handler n h).2 = some (.ok (a, h'))

private theorem Trace.run_trim {t : Trace α (n + 1)} {p : Policy} {handler : p.Handler}
    (finished : t.trim.run handler hist = (out, some r)) :
    t.run handler hist = (out, some r) := by
  induction n generalizing hist with
  | zero => simp [trim, run] at finished
  | succ n ih =>
    cases t with
    | done | fault => exact finished
    | tau next => exact ih (t := next) finished
    | ask q k => exact ih (t := k (handler hist q).val) (hist := ⟨q, (handler hist q).val⟩ :: hist) finished

/-- Once a handler has produced an outcome, more fuel preserves the full history too. -/
theorem run_mono {x : Sys α} {p : Policy} {handler : p.Handler}
    (finished : x.run handler n h = (hist, some r)) (extra : Nat) :
    x.run handler (n + extra) h = (hist, some r) := by
  induction extra with
  | zero => exact finished
  | succ k ih =>
    rw [Nat.add_succ]
    apply Trace.run_trim
    rw [x.coherent]
    exact ih

/-- Embed deterministic small steps. Each transition uses one silent step. -/
def machineTrace (m : Machine σ) : (n : Nat) → σ → Trace Word n
  | 0, _ => .cut
  | n + 1, s => match m.step s with
    | .next s' => .tau (machineTrace m n s')
    | .stop (.ok (x, h)) => .done x h
    | .stop (.error e) => .fault e

def ofMachine (m : Machine σ) (start : Heap → σ) : Sys Word where
  observe n h := machineTrace m n (start h)
  coherent n h := by
    generalize start h = s
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      cases e : m.step s with
      | next s' =>
        simp [machineTrace, e, Trace.trim]
        exact ih s'
      | stop r => cases r <;> simp [machineTrace, e, Trace.trim]

theorem run_ofMachine (m : Machine σ) (start : Heap → σ) {p : Policy} (handler : p.Handler)
    (n : Nat) (h : Heap) :
    (ofMachine m start).run handler n h = ([], m.run n (start h)) := by
  change (machineTrace m n (start h)).run handler [] = _
  generalize start h = s
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : m.step s with
    | next s' => simp [machineTrace, e, Machine.run, Trace.run, ih]
    | stop r => cases r <;> simp [machineTrace, e, Machine.run, Trace.run]

theorem safe_ofMachine (m : Machine σ) (start : Heap → σ) (p : Policy) (h : Heap) :
    (ofMachine m start).Safe p h ↔ m.Safe (start h) := by
  rw [Machine.safe_iff_run]
  constructor
  · intro safe n f
    simpa [run_ofMachine] using safe p.fallback n f
  · intro safe handler n f
    simpa [run_ofMachine] using safe n f

end Sys
end
