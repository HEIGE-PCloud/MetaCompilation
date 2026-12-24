module
public import Sys.Slice

/-! Exact contents of a live allocation. A word may be uninitialized.
Writes preserve its size, ownership bit and unrelated allocations. -/
open MetaCompilation.Runtime

namespace Sys.Storage
@[expose] public section

abbrev Cells := Nat → Option Word

def Raw (s : Slice) (h : Heap) (owned : Bool) (f : Cells) :=
  h[s.base.id]?.join = some (Buffer.mk s.size owned f)

structure Frame (s : Slice) (h h' : Heap) : Prop where
  size : h'.size = h.size
  other : ∀ j, s.base.id ≠ j → h'[j]? = h[j]?

theorem Frame.refl (s : Slice) (h : Heap) : Frame s h h := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.trans (f : Frame s h h') (g : Frame s h' h'') : Frame s h h'' :=
  ⟨g.size.trans f.size, fun j ne => (g.other j ne).trans (f.other j ne)⟩

def Cells.write (f : Cells) (i : Nat) (v : UInt32) : Cells :=
  fun j => if j = i then some v.toBitVec else f j

theorem Raw.write {s : Slice} (raw : Raw s h owned f) (i x : UInt32)
    (atIndex : i.toNat = j) (bound : j < s.size.toNat) :
    ∃ h', s.store i x h = .ok ((), h') ∧ Raw s h' owned (Cells.write f j x) ∧ Frame s h h' := by
  unfold Raw at raw
  have live : s.base.id < h.size := by
    apply Nat.lt_of_not_ge
    intro bad
    simp [Array.getElem?_eq_none bad] at raw
  let b := Buffer.mk s.size owned (Cells.write f j x)
  refine ⟨h.setIfInBounds s.base.id (some b), ?_, ?_, Array.size_setIfInBounds,
    fun _ ne => Array.getElem?_setIfInBounds_ne ne⟩
  · simp [Slice.store, Heap.store, Heap.lookup, raw, Slice.index_exact, atIndex, bound,
      b, Bind.bind, Except.bind]
    rfl
  · simp [Raw, live, b]

theorem Raw.load {s : Slice} (raw : Raw s h owned f) (i : UInt32)
    (atIndex : i.toNat = j) (bound : j < s.size.toNat) (word : f j = some x) :
    s.load i h = .ok (x, h) := by
  unfold Raw at raw
  simp [Slice.load, Heap.load, Heap.lookup, raw, Slice.index_exact, atIndex, bound,
    word, Bind.bind, Except.bind]

theorem Raw.unique (a : Raw s h own f) (b : Raw s h other g) : own = other ∧ f = g := by
  cases Option.some.inj (a.symm.trans b)
  exact ⟨rfl, rfl⟩

theorem Raw.length {s : Slice} (raw : Raw s h own f) : s.length h = .ok (s.size, h) := by
  unfold Raw at raw
  simp [Slice.length, Heap.lookup, raw, Bind.bind, Except.bind, Pure.pure, Except.pure]

end
end Sys.Storage
