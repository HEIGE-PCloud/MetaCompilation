module
public import Sys.LinkedOps
public import Sys.ABI

open MetaCompilation.Runtime

namespace Sys.Linked
open Sys.Sep
@[expose] public section

def build := sys% (src : Slice) do
  let n ← length src
  let arena ← allocSlice (n + n + 1)
  let start ← fold n 0 fun i prev => do
    let value ← get src i
    let p := i + i + 1
    set arena p value
    set arena (p + 1) prev
    return p
  set arena 0 start
  return arena

def FitsArena (t : IndexWidth) (n : Nat) :=
  2 * n + 1 < 2^32 ∧ 4 * (2 * n + 1) < t.limit

def capacity (n : UInt32) := n + n + 1

theorem capacity_exact {n : UInt32} (small : FitsArena t n.toNat) :
    (capacity n).toNat = 2 * n.toNat + 1 := by
  have bound := small.1
  simp only [capacity, UInt32.toNat_add, show (1 : UInt32).toNat = 1 by rfl]
  omega

private def Earlier (xs : List Node) (i : Nat) : Prop :=
  ∀ x ∈ xs, (x.addr + 1).toNat < 2 * i + 1

private theorem clear {s : Slice} {xs : List Node} (old : (chain s xs).holds h)
    (early : Earlier xs i) (bound : 2 * i + 1 ≤ j) :
    ¬ (chain s xs).perm.read ⟨s.base, j⟩ := by
  intro read
  obtain ⟨x, mem, field⟩ := chain_read.mp read
  have lt := early x mem
  have next := (chain_valid old mem).next
  rcases field with eq | eq <;> simp at eq <;> omega

private theorem prepend {s : Slice} {xs : List Node}
    (alive : Live s h) (old : (chain s xs).holds h) (early : Earlier xs i)
    (p : UInt32) (addr : p.toNat = 2 * i + 1) (room : 2 * i + 2 < s.size.toNat)
    (v : UInt32) :
    ∃ mid after, s.store p v h = .ok ((), mid) ∧ s.store (p + 1) (head xs) mid = .ok ((), after) ∧
      (chain s (⟨p, v⟩ :: xs)).holds after ∧ Earlier (⟨p, v⟩ :: xs) (i + 1) ∧
      Live s after ∧ Frame s h after := by
  have valid : Valid s p := by unfold Valid; omega
  have next := valid.next
  have off := clear old early (Nat.le_of_eq addr.symm)
  have offNext := clear old early (show 2 * i + 1 ≤ (p + 1).toNat by omega)
  obtain ⟨mid, data, payload, first⟩ := put alive p v (by omega)
  obtain ⟨after, link, ptr, last⟩ := put (live payload) (p + 1) (head xs) (by omega)
  have left := last.keepsWord payload (by omega)
  have tail := last.keepsChain (first.keepsChain old off) offNext
  refine ⟨_, _, data, link, ⟨node_compatible.mpr ⟨off, offNext⟩,
    node_iff.mpr ⟨valid, left, ptr⟩, tail⟩, ?_, live ptr, first.toFrame.trans last.toFrame⟩
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · change (p + 1).toNat < _; omega
  · have := early x mem; omega

def New (h : Heap) (s : Slice) (after : Heap) :=
  s.base.id = h.size ∧ after.size = h.size + 1 ∧ ∀ j, j < h.size → after[j]? = h[j]?

theorem New.step {h mid after : Heap} (new : New h s mid) (frame : Frame s mid after) :
    New h s after :=
  ⟨new.1, frame.size.trans new.2.1, fun j lt =>
    (frame.other _ (by rw [new.1]; omega)).trans (new.2.2 _ lt)⟩

theorem New.source {src : Slice} {h mid : Heap}
    (new : New h s mid) (rep : src.Models h xs) : src.Models mid xs := by
  obtain ⟨len, b, found, rest⟩ := rep
  have lt : src.base.id < h.size := by
    apply Nat.lt_of_not_ge
    intro bad
    simp [Array.getElem?_eq_none bad] at found
  exact ⟨len, b, by rw [new.2.2 _ lt, found], rest⟩

private def building (h : Heap) (hist : History) (s : Slice) (xs : List UInt32) (i : Nat) :
    Post UInt32 := fun acc mid events =>
  ∃ ns : List Node, ns.map Node.value = (xs.take i).reverse ∧ acc = head ns ∧
    (chain s ns).holds mid ∧ Earlier ns i ∧ Live s mid ∧ New h s mid ∧
    events = ⟨.allocate s.size, true⟩ :: hist

def buildSpec (xs : List UInt32) (t : IndexWidth) : Contract build (allocator t) where
  pre := fun ρ h _ => (ρ .here).Models h xs ∧ FitsArena t xs.length
  post := fun ρ h hist s after events =>
    s.size = capacity (ρ .here).size ∧ New h s after ∧ events = ⟨.allocate s.size, true⟩ :: hist ∧
    ∃ ns : List Node, ns.map Node.value = xs.reverse ∧ Models s after ns
  correct := by
    rintro ρ h hist ⟨rep, space⟩
    let n := (ρ .here).size
    let arena : Slice := ⟨⟨h.size⟩, capacity n⟩
    have cap : (capacity n).toNat = 2 * xs.length + 1 := by
      have len : n.toNat = xs.length := rep.1
      rw [capacity_exact (t := t) (by rwa [len]), len]
    have fit : 4 * (capacity n).toNat < t.limit := by rw [cap]; exact space.2
    unfold build
    sys_wp
    sys_slice rep
    refine ⟨?_, fun _ => ?_⟩
    · change ¬ (allocator t).permits hist (.allocate (capacity n)) false
      simp [allocator, fit]
    sys_loop (building h hist arena xs)
    · refine ⟨[], rfl, rfl, trivial, by simp [Earlier], ?_, ⟨rfl, Array.size_push _, ?_⟩, rfl⟩
      · exact ⟨⟨capacity n, true, fun _ => none⟩, by simp [arena, n, capacity], rfl, rfl⟩
      · intro j lt
        simp [Array.getElem?_push, Nat.ne_of_lt lt]
    · rintro i hi acc mid events ⟨ns, values, rfl, chainOK, earlier, alive, new, trace⟩
      have idx : (UInt32.ofNat i).toNat = i :=
        UInt32.toNat_ofNat_of_lt (Nat.lt_trans hi (ρ .here).size.toNat_lt)
      rw [rep.1] at hi
      let p := UInt32.ofNat i + UInt32.ofNat i + 1
      have addr : p.toNat = 2 * i + 1 := by
        have small := space.1
        simp only [p, UInt32.toNat_add, idx, show (1 : UInt32).toNat = 1 by rfl]
        omega
      have room : 2 * i + 2 < arena.size.toNat := by change _ < (capacity n).toNat; omega
      obtain ⟨_, _, data, link, nodes, early, liveNext, change⟩ :=
        prepend alive chainOK earlier p addr room xs[i]
      sys_wp
      refine ⟨_, _, (new.source rep).load (UInt32.ofNat i) (by rwa [idx]), ?_⟩
      simp only [idx]
      refine ⟨_, data, _, link, ⟨p, xs[i]⟩ :: ns, ?_, rfl, nodes, early,
        liveNext, new.step change, trace⟩
      rw [List.take_succ_eq_append_getElem hi, List.reverse_append, List.map_cons, values]
      rfl
    · rintro acc mid events ⟨ns, values, rfl, chainOK, _, alive, new, trace⟩
      rw [rep.1, List.take_length] at values
      obtain ⟨_, step, root, update⟩ := put alive 0 (head ns)
        (by change 0 < (capacity n).toNat; omega)
      exact ⟨_, step, rfl, new.step update.toFrame, trace, ns, values, root, update.root chainOK⟩

end
end Sys.Linked
