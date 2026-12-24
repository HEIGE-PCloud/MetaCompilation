module
public import MLIR.SSA.Vector

open MetaCompilation.Runtime

namespace MLIR.SSA
@[expose] public section

/-- The only permitted change is to the first n cells of r. In particular,
uninitialized cells beyond the slice and tombstones at other IDs are preserved. -/
structure PreservesOutside (r : Ref) (n : Nat) (h : Heap) (b : Buffer)
    (h' : Heap) (b' : Buffer) : Prop where
  size : h'.size = h.size
  others : ∀ k, k ≠ r.id → h'[k]? = h[k]?
  capacity : b'.size = b.size
  ownership : b'.owned = b.owned
  tail : ∀ k, n ≤ k → b'.cell k = b.cell k

theorem PreservesOutside.refl (r : Ref) (n : Nat) (h : Heap) (b : Buffer) :
    PreservesOutside r n h b h b :=
  ⟨rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩

theorem PreservesOutside.trans (p : PreservesOutside r n h b h' b')
    (q : PreservesOutside r n h' b' h'' b'') : PreservesOutside r n h b h'' b'' :=
  ⟨q.size.trans p.size, fun k ne => (q.others k ne).trans (p.others k ne),
    q.capacity.trans p.capacity, q.ownership.trans p.ownership,
    fun k ge => (q.tail k ge).trans (p.tail k ge)⟩

variable {t : Target} {h : Heap} {r : Ref} {b : Buffer} {xs : List Word}

/-- The concrete store establishes the new list representation and a frame
condition. No ownership or non-aliasing assumption is needed for a single write. -/
theorem VectorRep.store (p : VectorRep t h r b xs) (i : Nat) (hi : i < xs.length) (x : Word) :
    ∃ h' b', VectorRep t h' r b' (xs.set i x) ∧ PreservesOutside r xs.length h b h' b' ∧
      ∀ run, (MemRef.store (t := t) [none]).eval
        ᵖ[x, View.vector r xs.length, BitVec.ofNat t.bits i] run h = .ok (.nil, h') := by
  let b' := { b with cell := fun j => if j = i then some x else b.cell j }
  have live : r.id < h.size := by
    by_cases present : r.id < h.size
    · exact present
    have found := p.found
    rw [Array.getElem?_eq_none (by omega)] at found
    cases found
  refine ⟨h.setIfInBounds r.id (some b'), b', ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, p.fits, ?_⟩
    · simp [live]
    · simpa using p.capacity
    · intro j hj
      rw [List.getElem_set]
      by_cases eq : i = j
      · subst j; simp [b']
      · simp [b', eq, Ne.symm eq, p.cells j (by simpa using hj)]
  · refine ⟨by simp, ?_, rfl, rfl, ?_⟩
    · intro k ne
      simp [Ne.symm ne]
    · intro k ge
      simp [b', show k ≠ i by omega]
  · intro run
    have cap := Nat.lt_of_lt_of_le hi p.capacity
    have small : i < 2^64 := by have := b.size.toNat_lt; omega
    have addr : MemRef.address (View.vector r xs.length) .identity [i] = .ok i := by
      simp [MemRef.address, View.vector, MemRef.contiguous, hi]
    change (do
      let a ← MemRef.resolve t [none] .identity (View.vector r xs.length) h
      let j ← MemRef.address (View.vector r xs.length) .identity [(BitVec.ofNat t.bits i).toNat]
      let (_, h') ← Heap.store a.size r (BitVec.ofNat 64 j) x h
      pure ((.nil : Vals t []), h')) = _
    simp only [p.resolve, p.index i (Nat.le_of_lt hi), addr, Heap.store, Heap.lookup, p.found,
      ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, cap,
      bind, Except.bind, pure, Except.pure, b']

end
end MLIR.SSA
