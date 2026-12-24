module
public import Sys.Vector

/-! Build a vector by repeated push, read it back in order and dispose
of the last backing allocation. Track every grant and every retired slot. -/
open MetaCompilation.Runtime

namespace Sys.Vec
@[expose] public section

def fromSlice := sys% (src : Slice) do
  let n ← length src
  let empty ← allocSlice 0
  fold n empty fun i v => do
    let x ← get src i
    call push v i x

def exampleProgram := sys% (src : Slice) do
  let n ← length src
  let v ← call fromSlice src
  let result ← fold n 0 fun i acc => do
    let x ← call atIndex v i
    return acc * 31 + x
  call dispose v
  return result

structure Tracks (h : Heap) (hist : History) (s : Slice) (mid : Heap)
    (events : History) : Prop where
  newId : h.size ≤ s.base.id
  accounting : mid.size + hist.length = h.size + events.length
  frame : ∀ j, j < h.size → mid[j]? = h[j]?
  retired : ∀ j, h.size ≤ j → j < mid.size → s.base.id ≠ j → mid[j]? = some none

theorem Tracks.step {h mid after : Heap} {s dst : Slice} {hist events more : History}
    (old : Tracks h hist s mid events) (live : s.base.id < mid.size)
    (change : Change s mid events dst after more) : Tracks h hist dst after more := by
  obtain ⟨freshId, count, frame, retired⟩ := old
  rcases change with ⟨rfl, size, rfl, keep⟩ | ⟨move, rfl⟩
  · exact ⟨freshId, by omega, fun j lt => (keep j (by omega)).trans (frame _ lt),
      fun j lo hi ne => (keep j ne).trans (retired j lo (by omega) ne)⟩
  · obtain ⟨id, size, dead, keep⟩ := move
    refine ⟨by omega, by rw [List.length_cons]; omega, ?_, ?_⟩
    · intro j lt
      exact (keep j (by omega) (by omega)).trans (frame _ lt)
    · intro j lo hi ne
      by_cases eq : s.base.id = j
      · rwa [← eq]
      exact (keep j (by omega) eq).trans (retired j lo (by omega) eq)

def Enough (t : IndexWidth) (n : Nat) := ∀ i, i < n → CanGrow t i

theorem enough (n : Nat) (small : n ≤ 2^28) (t : IndexWidth) : Enough t n := by
  intro i hi
  cases t <;> simp only [CanGrow, growth, IndexWidth.limit, IndexWidth.bits] <;> split <;> omega

private theorem srcLive {s : Slice} {h : Heap} {xs : List UInt32} (rep : s.Models h xs) :
    s.base.id < h.size := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨_, _, found, _⟩ := rep
  simp [Array.getElem?_eq_none bad] at found

def fromSliceSpec (xs : List UInt32) (t : IndexWidth) : Contract fromSlice (allocator t) where
  pre := fun ρ h _ => (ρ .here).Models h xs ∧ Enough t xs.length
  post := fun _ h hist v mid events => Owns v mid xs ∧ Tracks h hist v mid events
  correct := by
    rintro ρ h hist ⟨rep, space⟩
    unfold fromSlice
    sys_wp
    sys_slice rep
    refine ⟨by cases t <;> simp [allocator, IndexWidth.limit, IndexWidth.bits], fun _ => ?_⟩
    sys_loop (fun i v heap events => Owns v heap (xs.take i) ∧ Tracks h hist v heap events)
    · refine ⟨fresh_owns h 0, ⟨Nat.le_refl _, by simp; omega, ?_, ?_⟩⟩
      · intro j lt
        simp [Array.getElem?_push, Nat.ne_of_lt lt]
      · intro j lo hi ne
        rw [Array.size_push] at hi
        exact absurd (Nat.le_antisymm lo (Nat.le_of_lt_succ hi)) ne
    · rintro i hi s mid events ⟨own, tracked⟩
      have index : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt
        (Nat.lt_trans hi (ρ .here).size.toNat_lt)
      rw [rep.1] at hi
      have src : (ρ .here).Models mid xs := by
        obtain ⟨b, found, ok⟩ := rep.2
        exact ⟨rep.1, b, by rw [tracked.frame _ (srcLive rep), found], ok⟩
      sys_wp
      refine ⟨_, _, src.load (UInt32.ofNat i) (by rwa [index]), ?_⟩
      apply (pushSpec (xs.take i) t).use
      · have len : (xs.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi)]
        exact ⟨own, index.trans len.symm, fun _ => len.symm ▸ space i hi⟩
      rintro dst next more ⟨contents, change⟩
      refine ⟨?_, tracked.step own.live change⟩
      rw [List.take_succ_eq_append_getElem hi]
      simp only [Args.eval, Env.push, index] at contents
      exact contents
    · rintro v heap events ⟨own, tracked⟩
      rw [rep.1, List.take_length] at own
      exact ⟨own, tracked⟩

def checksum (xs : List UInt32) := xs.foldl (fun acc x => acc * 31 + x) 0

/-- Every slot added by the computation has been released, with exactly
one slot per request. The caller's allocations are unchanged. -/
structure Clean (h : Heap) (hist : History) (after : Heap) (events : History) : Prop where
  accounting : after.size + hist.length = h.size + events.length
  frame : ∀ j, j < h.size → after[j]? = h[j]?
  retired : ∀ j, h.size ≤ j → j < after.size → after[j]? = some none

def exampleSpec (t : IndexWidth) : Contract exampleProgram (allocator t) where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs ∧ Enough t xs.length
  post := fun ρ h hist result after events =>
    Clean h hist after events ∧ ∀ xs, (ρ .here).Models h xs → result = checksum xs
  correct := by
    rintro ρ h hist ⟨xs, rep, space⟩
    unfold exampleProgram
    sys_wp
    sys_slice rep
    apply (fromSliceSpec xs t).use ⟨rep, space⟩
    rintro v mid events ⟨own, tracked⟩
    sys_loop (fun i acc heap trace =>
      heap = mid ∧ trace = events ∧ acc = checksum (xs.take i))
    · exact ⟨rfl, rfl, rfl⟩
    · rintro i hi _ _ _ ⟨rfl, rfl, rfl⟩
      have index : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt
        (Nat.lt_trans hi (ρ .here).size.toNat_lt)
      rw [rep.1] at hi
      sys_wp
      apply (atSpec xs (allocator t)).use
      · exact ⟨own, show (UInt32.ofNat i).toNat < xs.length by rwa [index]⟩
      rintro x heap trace ⟨read, rfl, rfl⟩
      simp only [Args.eval, Env.push, index, List.getElem?_eq_getElem hi, Option.some.injEq] at read
      rw [List.take_succ_eq_append_getElem hi, ← read]
      simp only [checksum, List.foldl_append]
      exact ⟨trivial, trivial, rfl⟩
    · rintro acc _ _ ⟨rfl, rfl, rfl⟩
      apply (disposeSpec xs (allocator t)).use
      · exact own
      rintro _ after trace ⟨rfl, dead, rfl⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact (congrArg (· + hist.length) Array.size_setIfInBounds).trans tracked.accounting
      · intro j lt
        have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le lt tracked.newId)
        exact (Array.getElem?_setIfInBounds_ne ne).trans (tracked.frame _ lt)
      · intro j lo hi
        by_cases eq : v.base.id = j
        · subst j; exact dead
        exact (Array.getElem?_setIfInBounds_ne eq).trans
          (tracked.retired _ lo (by simpa [dropBuffer, Args.eval, Env.push] using hi) eq)
      · intro ys other
        rw [← rep.unique other, rep.1, List.take_length]


end
end Sys.Vec
