module

public import Nix.Plan
import Std.Data.HashMap

open Nix
namespace Nixpkgs

@[expose] public section

/-- Dependency positions follow the declaration order, including repeated names. -/
structure Vertex (β : Nat → Type) where
  deps : List String
  build : β deps.length

abbrev RuntimeBuilder (n : Nat) := (Fin n → Output) → Plan Output
abbrev Node := Vertex RuntimeBuilder

/-- A recipe takes one output per dependency. -/
def Builder : Nat → Type
  | 0 => Plan Output
  | n + 1 => Output → Builder n

private def applyBuilder : (n : Nat) → Builder n → (Fin n → Output) → Plan Output
  | 0, make, _ => make
  | n + 1, make, args => applyBuilder n (make (args 0)) (fun i => args i.succ)

/-- Check arity even for bootstrap recipes that do not have a stdenv yet. -/
@[no_expose] def Node.recipe (deps : List String) (make : Builder deps.length) : Node :=
  ⟨deps, applyBuilder deps.length make⟩

namespace Node

def leaf (make : Unit → Plan Output) : Node := ⟨[], fun _ => make ()⟩

def one (a : String) (make : Output → Plan Output) : Node :=
  ⟨[a], fun d => make (d 0)⟩

def two (a b : String) (make : Output → Output → Plan Output) : Node :=
  ⟨[a, b], fun d => make (d 0) (d 1)⟩

def imported (out : Output) : Node := leaf fun _ => pure out

end Node

namespace Vertex
export Node (leaf one two imported recipe)
end Vertex

/-- Only the part reachable from the selected roots needs to be finite. -/
abbrev GraphOf (β : Nat → Type) := String → Except String (Option (Vertex β))
abbrev Graph := GraphOf RuntimeBuilder

namespace Graph

def insert (g : Graph) (name : String) (node : Node) : Graph :=
  fun key => if key == name then .ok (some node) else g key

/-- Look up a second collection on a miss. Cache its index once per graph.
The cache has no role in the lookup equation or the reachability proofs. -/
def fallback (g : Graph) (rest : Thunk (Except String Graph)) : Graph :=
  fun key => do
    if let some node ← g key then return some node
    (← rest.get) key

theorem fallback_apply (g : Graph) (later : Unit → Except String Graph) (key : String) :
    g.fallback (Thunk.mk later) key = (do
      if let some node ← g key then return some node
      (← later ()) key) := by rfl

/-- A key is reachable if requested directly or referenced by a reachable node.
This relation also includes missing keys, cycles and failed lookups. -/
inductive Reachable (g : Graph) (roots : List String) : String → Prop where
  | root {key} : key ∈ roots → Reachable g roots key
  | dep {key child node} : Reachable g roots key → g key = .ok (some node) →
      child ∈ node.deps → Reachable g roots child

/-- Changing definitions outside the requested closure preserves reachability.
Agreement is required only on the original graph's reachable keys. -/
theorem reachable_congr {g h : Graph} {roots : List String}
    (agree : ∀ k, Reachable g roots k → g k = h k) (k : String) :
    Reachable g roots k ↔ Reachable h roots k := by
  constructor
  · intro hk
    induction hk with
    | root mem => exact .root mem
    | dep parent found mem ih => exact .dep ih ((agree _ parent).symm.trans found) mem
  · intro hk
    induction hk with
    | root mem => exact .root mem
    | dep _ found mem ih => exact .dep ih ((agree _ ih).trans found) mem

inductive Error where
  | invalid (path : List String) (message : String)
  | missing (path : List String)
  | cycle (path : List String)
  deriving Repr, DecidableEq

instance : ToString Error where
  toString
    | .invalid path msg => String.intercalate " → " path ++ ": " ++ msg
    | .missing path => "missing package on dependency path " ++ String.intercalate " → " path
    | .cycle path => "package dependency cycle " ++ String.intercalate " → " path

/-- A schedule of n nodes has n output slots. Each new node can read only
slots allocated by its predecessors. -/
inductive ScheduleOf (β : Nat → Type) : Nat → Type where
  | empty : ScheduleOf β 0
  | push (prev : ScheduleOf β n) (name : String) (node : Vertex β)
      (args : Vector (Fin n) node.deps.length) : ScheduleOf β (n + 1)

abbrev Schedule := ScheduleOf RuntimeBuilder

namespace ScheduleOf

/-- Inspect the package order without constructing any recipes. -/
def order (s : ScheduleOf β n) : List String :=
  go s []
where
  go {m : Nat} : ScheduleOf β m → List String → List String
    | .empty, acc => acc
    | .push prev name _ _, acc => go prev (name :: acc)

/-- Pair every scheduled name with its actual output slot, visiting the
newest first. This includes nodes used only as dependencies. -/
def foldOutputs (s : ScheduleOf β n) (values : Vector Output n)
    (init : α) (f : α → String → Output → α) : α :=
  go s (Nat.le_refl n) init
where
  go {m : Nat} : ScheduleOf β m → m ≤ n → α → α
    | .empty, _, acc => acc
    | .push prev name _ _, h, acc =>
      go prev (Nat.le_of_succ_le h) (f acc name (values.get ⟨_, h⟩))

/-- Thread the continuation backwards through the schedule so that plan
construction does not repeatedly traverse the already assembled prefix. -/
def emit : Schedule n → (Vector Output n → Plan α) → Plan α
  | .empty, k => k #v[]
  | .push prev _ node args, k =>
    prev.emit fun values => do
      let out ← node.build (fun i => values.get (args.get i))
      k (values.push out)

/-- Reference semantics. Execute each node in order under the given handler. -/
def eval {m : Type → Type} [Monad m] (handle : Recipe → m Output) :
    Schedule n → m (Vector Output n)
  | .empty => pure #v[]
  | .push prev _ node args => do
    let values ← prev.eval handle
    let out ← (node.build (fun i => values.get (args.get i))).run handle
    return values.push out

theorem run_emit {m : Type → Type} [Monad m] [LawfulMonad m]
    (handle : Recipe → m Output) (s : Schedule n) (k : Vector Output n → Plan α) :
    (s.emit k).run handle = (s.eval handle >>= fun vs => (k vs).run handle) := by
  induction s with
  | empty => simp [emit, eval]
  | push prev name node args ih => simp [emit, eval, ih, Plan.run_bind, bind_assoc]

end ScheduleOf

structure ProgramOf (β : Nat → Type) where
  size : Nat
  schedule : ScheduleOf β size
  targets : List (Fin size)

abbrev Program := ProgramOf RuntimeBuilder

def Program.toPlan (p : Program) : Plan (List Output) :=
  p.schedule.emit fun vs => pure (p.targets.map vs.get)

/-- The compiled plan has the same effects and selected results as direct
execution of the schedule, for any lawful handler monad. -/
theorem Program.run_toPlan {m : Type → Type} [Monad m] [LawfulMonad m]
    (handle : Recipe → m Output) (p : Program) :
    p.toPlan.run handle = (p.schedule.eval handle >>= fun vs => pure (p.targets.map vs.get)) := by
  unfold toPlan
  rw [ScheduleOf.run_emit]
  rfl

end Graph
end

namespace Graph

private inductive Mark where
  | visiting
  | done (slot : Nat)

private structure State (β : Nat → Type) where
  size : Nat
  steps : ScheduleOf β size
  marks : Std.HashMap String Mark

private def State.slot (s : State β) (name : String) : Except Error (Fin s.size) := do
  if let some (.done i) := s.marks[name]? then
    if h : i < s.size then return ⟨i, h⟩
  throw (.missing [name])

private inductive Task (β : Nat → Type) where
  | visit (name : String) (ancestors : List String)
  | finish (name : String) (node : Vertex β)

/-- Explicit DFS stack. Each visit either reuses a slot, reports an error,
or defers the node until all its dependencies have been assigned slots.
A lookup function can describe an infinite chain of distinct names, hence
the finite reachable graph assumption. -/
private def walk (g : GraphOf β) (todo : List (Task β)) (s : State β) : Except Error (State β) :=
  match todo with
  | [] => .ok s
  | .visit name ancestors :: rest =>
    match s.marks[name]? with
    | some (.done _) => walk g rest s
    | some .visiting =>
      let cycle := ancestors.takeWhile (· != name)
      .error (.cycle (name :: cycle.reverse ++ [name]))
    | none =>
      let path := name :: ancestors
      match g name with
      | .error msg => .error (.invalid path.reverse msg)
      | .ok none => .error (.missing path.reverse)
      | .ok (some node) =>
        let deps := node.deps.map (Task.visit · path)
        walk g (deps ++ .finish name node :: rest)
          { s with marks := s.marks.insert name .visiting }
  | .finish name node :: rest =>
    let names : Vector String node.deps.length := ⟨node.deps.toArray, by simp⟩
    match names.mapM s.slot with
    | .error e => .error e
    | .ok args =>
      walk g rest ⟨s.size + 1, .push s.steps name node args, s.marks.insert name (.done s.size)⟩
partial_fixpoint

/-- Resolve every requested target before invoking any node builder. -/
public def scheduleWith (g : GraphOf β) (targets : List String) : Except Error (ProgramOf β) := do
  let s ← walk g (targets.map (Task.visit · [])) ⟨0, .empty, {}⟩
  return ⟨s.size, s.steps, ← targets.mapM s.slot⟩

public def schedule (g : Graph) (targets : List String) : Except Error Program :=
  scheduleWith g targets

/-- Emit one plan for the selected roots, preserving order and multiplicity. -/
public def compile (g : Graph) (targets : List String) : Except Error (Plan (List Output)) :=
  (schedule g targets).map Program.toPlan

end Graph
end Nixpkgs
