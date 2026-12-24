module

public import Sys.Program

/-! The source view of a live, fully initialized slice. The list describes
the logical contents without exposing the SSA layout in a contract. -/
open MetaCompilation.Runtime

namespace Sys.Slice
@[expose] public section

theorem index_exact (i : UInt32) : (index i).toNat = i.toNat := by
  rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := i.toNat_lt
  omega

def Models (s : Slice) (h : Heap) (xs : List UInt32) : Prop :=
  s.size.toNat = xs.length ∧ ∃ b, h[s.base.id]?.join = some b ∧ b.size = s.size ∧
    ∀ j (hj : j < xs.length), b.cell j = some xs[j].toBitVec

variable {s : Slice} {h : Heap} {xs : List UInt32}

theorem Models.length (rep : s.Models h xs) :
    s.length h = .ok (s.size, h) := by
  obtain ⟨_, b, found, size, _⟩ := rep
  simp [Slice.length, Heap.lookup, found, size, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem Models.load (rep : s.Models h xs) (i : UInt32) (hi : i.toNat < xs.length) :
    s.load i h = .ok (xs[i.toNat].toBitVec, h) := by
  obtain ⟨len, b, found, size, cells⟩ := rep
  simp [Slice.load, Heap.load, Heap.lookup, found, size, Bind.bind, Except.bind,
    index_exact, len, hi, cells i.toNat hi]

/-- A write changes exactly one logical position, preserves ownership,
and leaves the rest of the heap untouched. -/
theorem Models.store (rep : s.Models h xs) (i x : UInt32) (hi : i.toNat < xs.length) :
    ∃ h', s.store i x h = .ok ((), h') ∧ s.Models h' (xs.set i.toNat x) ∧
      h'.size = h.size ∧
      (h'[s.base.id]?.join.map Buffer.owned = h[s.base.id]?.join.map Buffer.owned) ∧
      ∀ j, s.base.id ≠ j → h'[j]? = h[j]? := by
  obtain ⟨len, b, found, size, cells⟩ := rep
  have live : s.base.id < h.size := by
    apply Decidable.byContradiction
    intro dead
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt dead)] at found
  let updated := {b with cell := fun j => if j = i.toNat then some x.toBitVec else b.cell j}
  refine ⟨h.setIfInBounds s.base.id (some updated), ?_, ⟨by simp [len], updated, ?_, size, ?_⟩,
    Array.size_setIfInBounds, ?_, fun j ne => Array.getElem?_setIfInBounds_ne ne⟩
  · simp [Slice.store, Heap.store, Heap.lookup, found, size, Bind.bind, Except.bind,
      index_exact, len, hi, updated]
  · simp [live]
  · intro j hj
    have bound : j < xs.length := by simpa using hj
    by_cases eq : j = i.toNat
    · subst j; simp [updated]
    · simp [updated, eq, Ne.symm eq, cells j bound]
  · rw [found]
    simp [live, updated]

theorem Models.unique (left : s.Models h xs) (right : s.Models h ys) : xs = ys := by
  obtain ⟨lx, b, found, _, cells⟩ := left
  obtain ⟨ly, c, found', _, cells'⟩ := right
  have eq := Option.some.inj (found.symm.trans found')
  subst c
  apply List.ext_getElem (lx.symm.trans ly)
  intro j h₁ h₂
  exact UInt32.toBitVec_inj.mp (Option.some.inj ((cells j h₁).symm.trans (cells' j h₂)))

@[grind →] theorem Models.size_eq (rep : s.Models h xs) : s.size.toNat = xs.length := rep.1

-- Only compare two descriptions of the same slice at the same heap.
grind_pattern Models.unique => s.Models h xs, s.Models h ys where xs =/= ys

/-- A loop counter below the slice size fits in a Sys word. -/
theorem Models.loadAt (rep : s.Models h xs) (i : Nat) (hi : i < xs.length) :
    s.load (UInt32.ofNat i) h = .ok (xs[i].toBitVec, h) := by
  have fit : (UInt32.ofNat i).toNat = i := by grind
  simpa only [fit] using rep.load (UInt32.ofNat i) (by rwa [fit])

/-- Lift one store to the list model, keeping the new heap as a witness. -/
theorem Models.storeAt (rep : s.Models h xs) (i : Nat) (x : UInt32) (hi : i < xs.length) :
    ∃ h', s.store (UInt32.ofNat i) x h = .ok ((), h') ∧ s.Models h' (xs.set i x) := by
  have fit : (UInt32.ofNat i).toNat = i := by grind
  obtain ⟨h', ok, model, _⟩ := rep.store (UInt32.ofNat i) x (by rwa [fit])
  exact ⟨h', ok, by simpa only [fit] using model⟩

/-- Consume the existential heap in a store verification condition. -/
theorem Models.storeAt_wp (rep : s.Models h xs) (i : Nat) (x : UInt32)
    {Q : Heap → Prop} (hi : i < xs.length) (next : ∀ h', s.Models h' (xs.set i x) → Q h') :
    ∃ h', s.store (UInt32.ofNat i) x h = .ok ((), h') ∧ Q h' := by
  obtain ⟨h', ok, model⟩ := rep.storeAt i x hi
  exact ⟨h', ok, next h' model⟩

end
end Sys.Slice
