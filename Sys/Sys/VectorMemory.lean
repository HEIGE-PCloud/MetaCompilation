module
public import Sys.Slice

/-! A vector owns a whole allocation. Its logical contents are exactly
the initialized prefix. Even an empty vector requires a live, owned header. -/
open MetaCompilation.Runtime

namespace Sys.Vec
@[expose] public section

def buffer (cap : UInt32) (xs : List UInt32) : Buffer :=
  ⟨cap, true, fun i => xs[i]?.map UInt32.toBitVec⟩

def Owns (s : Slice) (h : Heap) (xs : List UInt32) : Prop :=
  xs.length ≤ s.size.toNat ∧ h[s.base.id]? = some (some (buffer s.size xs))

def fresh (h : Heap) (cap : UInt32) : Slice := ⟨⟨h.size⟩, cap⟩

def dropBuffer (s : Slice) (h : Heap) : Heap := h.setIfInBounds s.base.id none

variable {s : Slice} {xs : List UInt32} {h h' : Heap}

theorem Owns.live (own : Owns s h xs) : s.base.id < h.size := by
  apply Nat.lt_of_not_ge
  intro bad
  have := own.2
  simp [Array.getElem?_eq_none bad] at this

theorem Owns.frame (own : Owns s h xs) (same : h'[s.base.id]? = h[s.base.id]?) :
    Owns s h' xs := ⟨own.1, same.trans own.2⟩

theorem Owns.length (own : Owns s h xs) : s.length h = .ok (s.size, h) := by
  simp [Slice.length, Heap.lookup, own.2, buffer, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem Owns.load (own : Owns s h xs) (i : UInt32) (bound : i.toNat < xs.length) :
    s.load i h = .ok (xs[i.toNat].toBitVec, h) := by
  simp [Slice.load, Heap.load, Heap.lookup, own.2, buffer, Bind.bind, Except.bind,
    Slice.index_exact, Nat.lt_of_lt_of_le bound own.1, List.getElem?_eq_getElem bound]

theorem Owns.spare (own : Owns s h xs) (i : UInt32)
    (lo : xs.length ≤ i.toNat) (hi : i.toNat < s.size.toNat) :
    s.load i h = .error .uninitialized := by
  simp [Slice.load, Heap.load, Heap.lookup, own.2, buffer, Bind.bind, Except.bind,
    Slice.index_exact, hi, List.getElem?_eq_none lo]

theorem Owns.release (own : Owns s h xs) :
    Heap.dealloc s.size s.base h = .ok ((), dropBuffer s h) := by
  simp [Heap.dealloc, Heap.lookup, own.2, buffer, Bind.bind, Except.bind, dropBuffer]

theorem Owns.dead (own : Owns s h xs) : (dropBuffer s h)[s.base.id]? = some none := by
  simp [dropBuffer, own.live]

theorem stale (dead : h[s.base.id]? = some none) (i x : UInt32) :
    s.load i h = .error .invalidRef ∧ s.store i x h = .error .invalidRef ∧
    Heap.dealloc s.size s.base h = .error .invalidRef ∧ ∀ ys, ¬ Owns s h ys := by
  simp [Owns, Slice.load, Slice.store, Heap.load, Heap.store, Heap.dealloc,
    Heap.lookup, dead, Bind.bind, Except.bind]

theorem fresh_owns (h : Heap) (cap : UInt32) :
    Owns (fresh h cap) (h.push (some ⟨cap, true, fun _ => none⟩)) [] := by
  simp [Owns, fresh, buffer]

theorem Owns.append (own : Owns s h xs) (i x : UInt32)
    (eq : i.toNat = xs.length) (room : xs.length < s.size.toNat) :
    ∃ after, s.store i x h = .ok ((), after) ∧ Owns s after (xs ++ [x]) ∧
      after.size = h.size ∧ ∀ j, s.base.id ≠ j → after[j]? = h[j]? := by
  refine ⟨h.setIfInBounds s.base.id (some (buffer s.size (xs ++ [x]))), ?_,
    ⟨by simpa using Nat.succ_le_of_lt room, by simp [own.live]⟩, Array.size_setIfInBounds,
    fun _ ne => Array.getElem?_setIfInBounds_ne ne⟩
  have cells : (fun j => if j = xs.length then some x.toBitVec else xs[j]?.map UInt32.toBitVec) =
      (fun j => (xs ++ [x])[j]?.map UInt32.toBitVec) := by
    funext j
    rcases Nat.lt_trichotomy j xs.length with lt | rfl | gt
    · simp [List.getElem?_append_left lt, Nat.ne_of_lt lt]
    · simp
    · rw [List.getElem?_eq_none (by omega : xs.length ≤ j),
        List.getElem?_eq_none (by simp; omega : (xs ++ [x]).length ≤ j)]
      simp [Nat.ne_of_gt gt]
  simp [Slice.store, Heap.store, Heap.lookup, own.2, buffer, Bind.bind, Except.bind,
    Slice.index_exact, eq, room, cells]

end
end Sys.Vec
