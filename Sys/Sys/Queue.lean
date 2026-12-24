module

public import MetaCompilation.Runtime.Atomic

/-! Single producer, single consumer bounded ring. The endpoints have private
cursors. A per-slot acquire-release RMW transfers access to an ordinary word.
Counters and the input stream are ghost data. Only the residues are physical. -/
open MetaCompilation.Runtime

namespace Sys.Queue
@[expose] public section

theorem separate {i j n : Nat} (lt : i < j) (near : j < i + n) :
    i % n ≠ j % n := by
  intro eq
  have ni := Nat.mod_lt i (show 0 < n by omega)
  have e : (i % n + (j - i)) % n = i % n := by
    rw [Nat.mod_add_mod, Nat.add_sub_of_le (by omega), eq]
  by_cases small : i % n + (j - i) < n
  · rw [Nat.mod_eq_of_lt small] at e
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt small), Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem same_slot {i j n : Nat} (eq : i % n = j % n)
    (left : i < j + n) (right : j < i + n) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | e | gt
  · exact (separate lt right eq).elim
  · exact e
  · exact (separate gt left eq.symm).elim

scoped grind_pattern same_slot => i % n, j % n where i =/= j

inductive Phase where
  | idle | acquired | accessed
  deriving DecidableEq

structure State where
  head : Nat
  tail : Nat
  reader : Phase
  writer : Phase
  full : Nat → Bool
  data : Nat → UInt32
  result : UInt32

def empty : State := ⟨0, 0, .idle, .idle, fun _ => false, fun _ => 0, 0⟩

def put (f : Nat → α) (i : Nat) (x : α) := fun j => if i = j then x else f j

structure Valid (n : Nat) (input : Nat → UInt32) (s : State) : Prop where
  positive : 0 < n
  order : s.head ≤ s.tail
  bound : s.tail ≤ s.head + n
  flags : ∀ i, s.head ≤ i → i < s.head + n → (s.full (i % n) = true ↔ i < s.tail)
  contents : ∀ i, s.head ≤ i → i < s.tail → s.data (i % n) = input i
  read : s.reader ≠ .idle → s.head < s.tail
  write : s.writer ≠ .idle → s.tail < s.head + n
  loaded : s.reader = .accessed → s.result = input s.head
  pending : s.writer = .accessed → s.data (s.tail % n) = input s.tail

variable {n : Nat} {input : Nat → UInt32} {s t : State}

theorem initial (positive : 0 < n) : Valid n input empty := by
  constructor <;> simp [empty, positive]

theorem Valid.probeWrite (v : Valid n input s) :
    s.full (s.tail % n) = false ↔ s.tail < s.head + n := by
  have := v.positive
  rcases Nat.lt_or_eq_of_le v.bound with room | full
  · have := v.flags _ v.order room
    grind
  · have flag := v.flags s.head (by omega) (by omega)
    rw [full, Nat.add_mod_right]
    grind

theorem Valid.probeRead (v : Valid n input s) :
    s.full (s.head % n) = true ↔ s.head < s.tail :=
  v.flags _ (Nat.le_refl _) (Nat.lt_add_of_pos_right v.positive)

theorem Valid.exclusive (v : Valid n input s) (r : s.reader ≠ .idle) (w : s.writer ≠ .idle) :
    s.head % n ≠ s.tail % n := separate (v.read r) (v.write w)

/-- Ownership of a slot is stable between a successful probe and its
exchange, even if the other thread steps in between. The exchange is
the only transition that can hand the slot to the other endpoint. -/
theorem Valid.tokens (v : Valid n input s) :
    (s.reader ≠ .idle → s.full (s.head % n) = true) ∧
    (s.writer ≠ .idle → s.full (s.tail % n) = false) :=
  ⟨fun h => v.probeRead.mpr (v.read h), fun h => v.probeWrite.mpr (v.write h)⟩

/-- The two probes read the flag with atomic OR of zero. Publication and
reclamation exchange it. An unsuccessful try leaves the state unchanged. -/
inductive Step (n : Nat) (input : Nat → UInt32) : State → Option UInt32 → State → Prop where
  | probePush {s : State} (idle : s.writer = .idle) (free : s.full (s.tail % n) = false) :
    Step n input s none {s with writer := .acquired}
  | busyPush {s : State} (idle : s.writer = .idle) (busy : s.full (s.tail % n) = true) : Step n input s none s
  | store {s : State} (ready : s.writer = .acquired) :
    Step n input s none {s with writer := .accessed, data := put s.data (s.tail % n) (input s.tail)}
  | publish {s : State} (written : s.writer = .accessed) :
    Step n input s none {s with writer := .idle, tail := s.tail + 1, full := put s.full (s.tail % n) true}
  | probePop {s : State} (idle : s.reader = .idle) (ready : s.full (s.head % n) = true) :
    Step n input s none {s with reader := .acquired}
  | busyPop {s : State} (idle : s.reader = .idle) (busy : s.full (s.head % n) = false) : Step n input s none s
  | load {s : State} (ready : s.reader = .acquired) :
    Step n input s none {s with reader := .accessed, result := s.data (s.head % n)}
  | reclaim {s : State} (read : s.reader = .accessed) :
    Step n input s (some s.result) {s with reader := .idle, head := s.head + 1, full := put s.full (s.head % n) false}

theorem Valid.step (v : Valid n input s) (act : Step n input s out t) : Valid n input t := by
  have probeW := v.probeWrite
  have probeR := v.probeRead
  cases act with
  | busyPop | busyPush => exact v
  | probePush => exact {v with write := fun _ => probeW.mp (by assumption), pending := by simp}
  | probePop => exact {v with read := fun _ => probeR.mp (by assumption), loaded := by simp}
  | load ready =>
    have used := v.read (by simp [ready])
    exact {v with read := fun _ => used, loaded := fun _ => v.contents _ (Nat.le_refl _) used}
  | store ready =>
    have space := v.write (by simp [ready])
    refine {v with write := fun _ => space, pending := by simp [put], contents := ?_}
    intro i lo hi
    change s.head ≤ i at lo
    change i < s.tail at hi
    simp only [put, ite_eq_right (separate (n := n) hi (by omega)).symm]
    exact v.contents i lo hi
  | publish written =>
    have space := v.write (by simp [written])
    have val := v.pending written
    obtain ⟨pos, order, bound, flags, contents, read, _, loaded, _⟩ := v
    constructor <;> simp (config := {failIfUnchanged := false}) only [put] <;> grind
  | reclaim read =>
    have used := v.read (by simp [read])
    obtain ⟨pos, order, bound, flags, contents, _, write, _, pending⟩ := v
    have wrap := Nat.add_mod_right s.head n
    constructor <;> simp (config := {failIfUnchanged := false}) only [put] <;> grind

def delivered (input : Nat → UInt32) : Nat → List UInt32
  | 0 => []
  | n + 1 => delivered input n ++ [input n]

theorem delivered_length (input : Nat → UInt32) (n : Nat) :
    (delivered input n).length = n := by
  induction n <;> simp_all [delivered]

/-- Arbitrary finite interleavings, including failed probes. A value becomes
visible to the caller only when the consumer releases the slot. -/
inductive Runs (n : Nat) (input : Nat → UInt32) : State → List UInt32 → Prop where
  | start : Runs n input empty []
  | next {s t out xs} (prev : Runs n input s xs) (act : Step n input s out t) :
    Runs n input t (xs ++ out.toList)

theorem Runs.fifo (run : Runs n input s xs) (pos : 0 < n) :
    Valid n input s ∧ xs = delivered input s.head := by
  induction run with
  | start => exact ⟨initial pos, rfl⟩
  | next prev act ih =>
    obtain ⟨v, rfl⟩ := ih
    refine ⟨v.step act, ?_⟩
    cases act with
    | reclaim read => simp [delivered, v.loaded read]
    | _ => simp

theorem Runs.access (run : Runs n input s xs) (pos : 0 < n) :
    s.head % n < n ∧ s.tail % n < n ∧
    (s.reader ≠ .idle → s.writer ≠ .idle → s.head % n ≠ s.tail % n) :=
  ⟨Nat.mod_lt _ pos, Nat.mod_lt _ pos, (run.fifo pos).1.exclusive⟩

theorem Runs.count (run : Runs n input s xs) (pos : 0 < n) :
    xs.length ≤ s.tail ∧ s.tail ≤ xs.length + n := by
  obtain ⟨v, rfl⟩ := run.fifo pos
  rw [delivered_length]
  exact ⟨v.order, v.bound⟩

end
end Sys.Queue
