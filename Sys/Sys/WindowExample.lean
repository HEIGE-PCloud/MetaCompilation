module
public import Sys.LoanAutomation

open MetaCompilation.Runtime

namespace Sys.Windows
open Loan
@[expose] public section

/-- Return a one-word mutable reborrow of the right member of a pair. -/
def right := sys% (s : Slice, i : UInt32) do
  let pair ← borrowMut s i 2
  narrow pair 1 1

def update := sys% (s : Slice, i : UInt32, delta : UInt32) do
  let word ← call right s i
  let shared ← reborrow word 0 1
  let x ← peek shared 0
  poke word 0 (x + delta)
  get s (i + 1)

def Ready (s : Slice) (i : UInt32) (h : Heap) :=
  ∃ xs, s.Models h xs ∧ i.toNat + 1 < xs.length

theorem pair_facts {s : Slice} {i : UInt32} (rep : s.Models h xs) (bound : i.toNat + 1 < xs.length) :
    ∃ pair word, s.full.sub i 2 h = .ok (pair, h) ∧ pair.sub 1 1 h = .ok (word, h) ∧
      word.source = s ∧ word.start = i.toNat + 1 ∧ word.count = 1 ∧ pair.source = s ∧
      pair.start = i.toNat ∧ pair.count = 2 ∧ ∃ b, Heap.lookup h s.base s.size = .ok b := by
  obtain ⟨len, b, found, size, _⟩ := rep
  have lookup : Heap.lookup h s.base s.size = .ok b := by simp [Heap.lookup, found, size]
  have fit : i.toNat + (2 : UInt32).toNat ≤ s.full.count.toNat := by
    change i.toNat + 2 ≤ s.size.toNat; omega
  let pair := s.full.cut i 2 fit
  have one : (1 : UInt32).toNat + (1 : UInt32).toNat ≤ pair.count.toNat :=
    Nat.le_refl 2
  refine ⟨pair, pair.cut 1 1 one, Window.sub_ok.mpr ⟨b, lookup, fit, rfl, rfl⟩,
    Window.sub_ok.mpr ⟨b, lookup, one, rfl, rfl⟩, rfl, ?_, rfl, rfl, ?_, rfl, b, lookup⟩
  all_goals simp [Window.cut, Slice.full, pair]

theorem right_checked :
    Checked right Policy.unrestricted
      (fun ρ h => Ready (ρ .here) (ρ (.there .here)) h)
      (fun ρ h dst after hist =>
        dst.source = ρ .here ∧ dst.start = (ρ (.there .here)).toNat + 1 ∧
        dst.count = 1 ∧ after = h ∧ hist = []) := by
  rintro ρ h ⟨xs, rep, bound⟩ handler
  unfold right
  obtain ⟨pair, word, a, b, src, start, count, parent, offset, two, buf, lookup⟩ := pair_facts rep bound
  sys_trace
  simp only [a, b, src, start, count, lookup]
  sys_loans

theorem update_checked :
    Checked update Policy.unrestricted
      (fun ρ h => Ready (ρ .here) (ρ (.there .here)) h)
      (fun ρ h result after hist => hist = [] ∧ ∀ xs, (ρ .here).Models h xs →
        ∃ j : Nat, j = (ρ (.there .here)).toNat + 1 ∧
          ∃ lt : j < xs.length, result = xs[j] + ρ (.there (.there .here)) ∧
            (ρ .here).Models after (xs.set j result)) := by
  rintro ρ h ⟨xs, rep, bound⟩ handler
  let i := ρ (.there .here)
  let delta := ρ (.there (.there .here))
  let s := ρ .here
  let j := i + 1
  obtain ⟨pair, word, a, b, src, start, count, parent, offset, two, buf, lookup⟩ := pair_facts rep bound
  have exactJ : j.toNat = i.toNat + 1 := by
    have small := (ρ .here).size.toNat_lt
    rw [rep.1] at small
    change i.toNat + 1 < xs.length at bound
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
  have lt : j.toNat < xs.length := by rw [exactJ]; exact bound
  have child : word.sub 0 1 h = .ok (word, h) := by
    have ok : (0 : UInt32).toNat + (1 : UInt32).toNat ≤ word.count.toNat := by rw [count]; decide
    refine Window.sub_ok.mpr ⟨buf, by rw [src]; exact lookup, ok, ?_, rfl⟩
    cases word
    simp_all [Window.cut]
  have read : word.load 0 h = .ok (xs[j.toNat].toBitVec, h) := by
    have load := rep.load j lt
    unfold Slice.load Slice.index at load
    simpa [Window.load, count, src, start, exactJ, i] using load
  let y := xs[j.toNat] + delta
  obtain ⟨after, store, updated, _⟩ := rep.store j y lt
  have write : word.store 0 y h = .ok ((), after) := by
    unfold Slice.store Slice.index at store
    rw [exactJ] at store
    simpa [Window.store, count, src, start] using store
  have final : s.load j after = .ok (y.toBitVec, after) := by
    simpa [List.getElem_set, s, lt] using updated.load j (by simpa using lt)
  unfold update right
  sys_trace
  simp only [a, b, child, read, UInt32.ofBitVec_toBitVec]
  erw [write]
  simp only [s, j, i] at final
  simp only [final]
  refine ⟨?_, trivial, trivial, ?_⟩
  · sys_loans
  · intro ys other
    rw [← rep.unique other]
    exact ⟨j.toNat, exactJ, lt, rfl, updated⟩


/-- A dynamic half-open range, including the empty range at the end. -/
def sum := sys% (s : Slice, start : UInt32, count : UInt32) do
  let window ← borrow s start count
  let n ← width window
  fold n 0 fun i acc => do
    let x ← peek window i
    return acc + x

def selected (xs : List UInt32) (start count : UInt32) :=
  (xs.drop start.toNat).take count.toNat

def sumSpec : Contract sum Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs ∧
    (ρ (.there .here)).toNat + (ρ (.there (.there .here))).toNat ≤ xs.length
  post := fun ρ h hist total after events => after = h ∧ events = hist ∧
    ∀ xs, (ρ .here).Models h xs →
      total = (selected xs (ρ (.there .here)) (ρ (.there (.there .here)))).foldl (· + ·) 0
  correct := by
    rintro ρ h hist ⟨xs, rep, bound⟩
    let s := ρ .here
    let start := ρ (.there .here)
    let count := ρ (.there (.there .here))
    let ys := selected xs start count
    have room : start.toNat + count.toNat ≤ s.full.count.toNat := by
      change _ ≤ (ρ .here).size.toNat
      rw [rep.1]
      exact bound
    let w := s.full.cut start count room
    have len : ys.length = count.toNat := by
      change start.toNat + count.toNat ≤ xs.length at bound
      simp [ys, selected]; omega
    obtain ⟨b, found, size, cells⟩ := rep.2
    have lookup : Heap.lookup h s.base s.size = .ok b := by
      simp [Heap.lookup, s, found, size]
    have width : w.width h = .ok (count, h) := by
      change (do
        let _ ← Heap.lookup h s.base s.size
        return (count, h)) = _
      rw [lookup]; rfl
    unfold sum
    sys_wp
    refine ⟨w, h, Window.sub_ok.mpr ⟨b, lookup, room, rfl, rfl⟩, _, _, width, ?_⟩
    sys_loop (fun i acc mid events => mid = h ∧ events = hist ∧
      acc = (ys.take i).foldl (· + ·) 0)
    · exact ⟨rfl, rfl, rfl⟩
    · rintro i hi _ mid _ ⟨rfl, rfl, rfl⟩
      have lt : i < ys.length := by rwa [len]
      have index : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt
        (Nat.lt_trans hi count.toNat_lt)
      have absolute : start.toNat + i < xs.length := by
        change start.toNat + count.toNat ≤ xs.length at bound
        omega
      have load : w.load (UInt32.ofNat i) mid = .ok (ys[i].toBitVec, mid) := by
        have small : start.toNat + i < 2^64 := by
          have := start.toNat_lt
          have := count.toNat_lt
          omega
        have valid : start.toNat + i < s.size.toNat := by
          change _ < (ρ .here).size.toNat
          rwa [rep.1]
        simp only [Window.load, w, Window.cut, Slice.full, Nat.zero_add, index, ite_eq_left hi,
          Heap.load, lookup, Bind.bind, Except.bind, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
          ite_eq_left valid, cells _ absolute]
        simp [ys, selected, List.getElem_take, List.getElem_drop]
      sys_wp
      refine ⟨_, _, load, ?_⟩
      simp only [List.take_succ_eq_append_getElem lt, List.foldl_append]
      exact ⟨trivial, rfl⟩
    · rintro acc _ _ ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      intro other same
      rw [← rep.unique same, ← len, List.take_length]


end
end Sys.Windows
