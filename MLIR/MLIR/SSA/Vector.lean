module
public import MLIR.SSA.MemRef

open MetaCompilation.Runtime

namespace MLIR.SSA
@[expose] public section

/-- A logical slice represented by the initialized prefix of a live allocation. -/
structure VectorRep (t : Target) (h : Heap) (r : Ref) (b : Buffer) (xs : List Word) : Prop where
  found : h[r.id]?.join = some b
  capacity : xs.length ≤ b.size.toNat
  fits : 4 * b.size.toNat < t.limit
  cells : ∀ i (hi : i < xs.length), b.cell i = some xs[i]

variable {t : Target} {h : Heap} {r : Ref} {b : Buffer} {xs : List Word}

theorem VectorRep.bound (p : VectorRep t h r b xs) : xs.length < t.limit := by
  have := p.capacity
  have := p.fits
  omega

theorem VectorRep.index (p : VectorRep t h r b xs) (i : Nat) (hi : i ≤ xs.length) :
    (BitVec.ofNat t.bits i).toNat = i := by
  have hpow : t.limit ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hi p.bound) hpow)]

theorem VectorRep.resolve (p : VectorRep t h r b xs) :
    MemRef.resolve t [none] .identity (View.vector r xs.length) h = .ok b := by
  simp [MemRef.resolve, View.vector, p.found, MemRef.matchesShape, MemRef.validLayout,
    p.capacity, Nat.not_le.mpr p.bound, Nat.not_le.mpr p.fits]

theorem VectorRep.load (p : VectorRep t h r b xs) (i : Nat) (hi : i < xs.length) (run) :
    (MemRef.load (t := t) [none]).eval ᵖ[View.vector r xs.length, BitVec.ofNat t.bits i] run h =
      .ok (ᵖ[xs[i]], h) := by
  have cap := Nat.lt_of_lt_of_le hi p.capacity
  apply MemRef.load_ok [none] ᵖ[BitVec.ofNat t.bits i] p.resolve _ p.found cap (p.cells i hi)
  simp only [MemRef.subscripts, p.index i (Nat.le_of_lt hi)]
  simp [MemRef.address, View.vector, MemRef.contiguous, hi]

theorem VectorRep.dim (p : VectorRep t h r b xs) (run) :
    (MemRef.dim (t := t) [none]).eval ᵖ[View.vector r xs.length, 0] run h =
      .ok (ᵖ[BitVec.ofNat t.bits xs.length], h) := by
  simp only [MemRef.dim, Op.simple, p.resolve, bind, Except.bind]
  rfl

end
end MLIR.SSA
