module

public import Sys.QueueNative

/-! Relate a completed Sys call to one attempt of the interleaving model.
These theorems concern the concrete source contract between interference
points. The concurrent model also permits another endpoint between steps. -/
open MetaCompilation.Runtime

namespace Sys.Queue
@[expose] public section

def image (n : Nat) (f : Nat → UInt32) := (List.range n).map f

theorem image_get {n i : Nat} (f : Nat → UInt32) (hi : i < n) :
    (image n f)[i]? = some (f i) := by simp [image, hi]

theorem image_set (n i : Nat) (f : Nat → UInt32) (x : UInt32) :
    (image n f).set i x = image n (put f i x) := by
  apply List.ext_getElem (by simp [image])
  intro j left right
  by_cases eq : i = j
  · subst i; simp [image, put]
  · simp [image, put, eq]

def bit (b : Bool) : UInt32 := if b then 1 else 0
def flags (n : Nat) (s : State) := image n (fun j => bit (s.full j))
def payload (n : Nat) (s : State) := image n s.data

theorem set_bit (n i : Nat) (f : Nat → Bool) (b : Bool) :
    (image n (fun j => bit (f j))).set i (bit b) =
      image n (fun j => bit (put f i b j)) := by
  rw [image_set]
  congr 1
  funext j
  simp only [put]
  split <;> rfl

variable {s : State} {n : Nat} {input : Nat → UInt32} {xs : List UInt32}

def pushed (n : Nat) (input : Nat → UInt32) (s : State) : State :=
  {s with
    writer := .idle
    tail := s.tail + 1
    full := put s.full (s.tail % n) true
    data := put s.data (s.tail % n) (input s.tail)}

def popped (n : Nat) (s : State) : State :=
  {s with
    reader := .idle
    head := s.head + 1
    full := put s.full (s.head % n) false
    result := s.data (s.head % n)}

theorem Runs.push (run : Runs n input s xs) (idle : s.writer = .idle)
    (free : s.full (s.tail % n) = false) : Runs n input (pushed n input s) xs := by
  have done := ((run.next (.probePush idle free)).next (.store rfl)).next (.publish rfl)
  simpa [pushed] using done

theorem Runs.pop (run : Runs n input s xs) (idle : s.reader = .idle)
    (full : s.full (s.head % n) = true) :
    Runs n input (popped n s) (xs ++ [s.data (s.head % n)]) := by
  have done := ((run.next (.probePop idle full)).next (.load rfl)).next (.reclaim rfl)
  simpa [popped] using done

theorem Runs.push_matches (run : Runs n input s xs) (pos : 0 < n)
    (idle : s.writer = .idle) {ρ : Env [.slice, .slice, .u32, .u32]}
    (cursor : (ρ (.there (.there .here))).toNat = s.tail % n)
    (value : ρ (.there (.there (.there .here))) = input s.tail)
    (post : (pushSpec (flags n s) (payload n s)).post ρ h hist r after events) :
    ∃ t, Runs n input t xs ∧ t.tail = s.tail + r.toNat ∧
      (r = 1 ↔ s.tail < s.head + n) ∧
      (ρ .here).Models after (flags n t) ∧ (ρ (.there .here)).Models after (payload n t) := by
  have room := (run.fifo pos).1.probeWrite
  have ok := post.2
  simp only [flags, payload, cursor, value, image_get _ (Nat.mod_lt _ pos)] at ok
  cases flag : s.full (s.tail % n) with
  | true =>
    simp [flag, bit] at ok
    obtain ⟨rfl, f, d⟩ := ok
    exact ⟨s, run, by simp, by simp [← room, flag], f, d⟩
  | false =>
    simp [flag, bit] at ok
    obtain ⟨rfl, f, d⟩ := ok
    refine ⟨_, run.push idle flag, rfl, by simp [← room, flag], ?_, ?_⟩
    · rw [flags, pushed, ← set_bit]
      exact f
    · rw [payload, pushed, ← image_set]
      exact d

theorem Runs.pop_matches (run : Runs n input s xs) (pos : 0 < n)
    (idle : s.reader = .idle) {ρ : Env [.slice, .slice, .u32, .slice]}
    (cursor : (ρ (.there (.there .here))).toNat = s.head % n)
    (post : (popSpec (flags n s) (payload n s) prev).post ρ h hist r after events) :
    ∃ t, Runs n input t (if r = 1 then xs ++ [input s.head] else xs) ∧
      t.head = s.head + r.toNat ∧ (r = 1 ↔ s.head < s.tail) ∧
      (ρ .here).Models after (flags n t) ∧ (ρ (.there .here)).Models after (payload n t) ∧
      (ρ (.there (.there (.there .here)))).Models after [if r = 1 then input s.head else prev] := by
  have v := (run.fifo pos).1
  have ready := v.probeRead
  obtain ⟨d, ok⟩ := post.2
  simp only [flags, payload, cursor, image_get _ (Nat.mod_lt _ pos)] at ok
  cases flag : s.full (s.head % n) with
  | false =>
    simp [flag, bit] at ok
    obtain ⟨rfl, f, out⟩ := ok
    exact ⟨s, by simpa using run, by simp, by simp [← ready, flag], f, d, by simpa using out⟩
  | true =>
    have val := v.contents s.head (Nat.le_refl _) (ready.mp flag)
    simp [flag, bit, val] at ok
    obtain ⟨rfl, f, out⟩ := ok
    refine ⟨popped n s, ?_, rfl, by simp [← ready, flag], ?_, d, by simpa using out⟩
    · simpa [val] using run.pop idle flag
    · rw [flags, popped, ← set_bit]
      exact f

end
end Sys.Queue
