module

public import Sys.Target.MLIR.Lower
public import Sys.Slice

/-! Successful source accesses establish all dynamic checks for the
one-dimensional memref representation. -/
open MetaCompilation.Runtime
open MLIR

namespace Sys
open SSA
@[expose] public section

variable {t : Target} {r : Ref} {h h' : Heap} {x : Word}

theorem index_exact (t : Target) (i : UInt32) :
    (BitVec.ofNat t.bits i.toNat).toNat = i.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  cases t <;> simp only [IndexWidth.bits] <;> have := i.toNat_lt <;> omega

theorem Slice.resolve (fit : 4 * n.toNat < t.limit) (ok : Heap.lookup h r n = .ok b) :
    MemRef.resolve t [none] .identity (View.vector r n.toNat) h = .ok b ∧ b.size = n := by
  unfold Heap.lookup at ok
  split at ok
  · contradiction
  · rename_i entry found
    split at ok
    · rename_i size
      cases ok
      have len : n.toNat < t.limit := by omega
      simp [MemRef.resolve, View.vector, found, size, MemRef.matchesShape,
        MemRef.validLayout, Nat.not_le.mpr fit, Nat.not_le.mpr len]
    · contradiction

namespace Slice
variable {s : Slice} {i y : UInt32}

private theorem address (t : Target) (s : Slice) (i : UInt32) (bound : i.toNat < s.size.toNat) :
    MemRef.address (View.vector s.base s.size.toNat) .identity
      (MemRef.subscripts (t := t) [none] ᵖ[BitVec.ofNat t.bits i.toNat]) = .ok i.toNat := by
  simp only [MemRef.subscripts, Sys.index_exact]
  simp [MemRef.address, View.vector, MemRef.contiguous, bound]

theorem dim_ok (fit : Fits t (a := .slice) s) (e : s.length h = .ok (y, h')) (run) :
    (MemRef.dim (t := t) [none]).eval ᵖ[View.vector s.base s.size.toNat, 0] run h =
      .ok (ᵖ[BitVec.ofNat t.bits y.toNat], h') := by
  cases lookup : Heap.lookup h s.base s.size with
  | error f => simp [length, lookup, Bind.bind, Except.bind] at e
  | ok b =>
    have valid := (resolve fit lookup).1
    simp [length, lookup, Bind.bind, Except.bind, Pure.pure, Except.pure] at e
    rcases e with ⟨rfl, rfl⟩
    simp only [MemRef.dim, SSA.Op.simple, valid, Bind.bind, Except.bind]
    rfl

theorem load_ok (fit : Fits t (a := .slice) s) (e : s.load i h = .ok (x, h')) (run) :
    (MemRef.load (t := t) [none]).eval
      ᵖ[View.vector s.base s.size.toNat, BitVec.ofNat t.bits i.toNat] run h = .ok (ᵖ[x], h') := by
  cases lookup : Heap.lookup h s.base s.size with
  | error f => simp [load, Heap.load, lookup, Bind.bind, Except.bind] at e
  | ok b =>
    obtain ⟨valid, size⟩ := resolve fit lookup
    have bound : i.toNat < s.size.toNat := by
      apply Decidable.byContradiction
      intro bad
      simp [load, Heap.load, lookup, Bind.bind, Except.bind, index_exact, bad] at e
    change (do
      let b ← MemRef.resolve t [none] .identity (View.vector s.base s.size.toNat) h
      let j ← MemRef.address (View.vector s.base s.size.toNat) .identity
        (MemRef.subscripts (t := t) [none] ᵖ[BitVec.ofNat t.bits i.toNat])
      let (y, h') ← Heap.load b.size s.base (BitVec.ofNat 64 j) h
      pure ((ᵖ[y] : Vals t [word]), h')) = _
    simp only [valid, address t s i bound, size, Bind.bind, Except.bind]
    unfold load index at e
    rw [e]
    rfl

theorem store_ok (fit : Fits t (a := .slice) s) (e : s.store i y h = .ok ((), h')) (run) :
    (MemRef.store (t := t) [none]).eval
      ᵖ[y.toBitVec, View.vector s.base s.size.toNat, BitVec.ofNat t.bits i.toNat] run h = .ok (ᵖ[], h') := by
  cases lookup : Heap.lookup h s.base s.size with
  | error f => simp [store, Heap.store, lookup, Bind.bind, Except.bind] at e
  | ok b =>
    obtain ⟨valid, size⟩ := resolve fit lookup
    have bound : i.toNat < s.size.toNat := by
      apply Decidable.byContradiction
      intro bad
      simp [store, Heap.store, lookup, Bind.bind, Except.bind, index_exact, bad] at e
    change (do
      let b ← MemRef.resolve t [none] .identity (View.vector s.base s.size.toNat) h
      let j ← MemRef.address (View.vector s.base s.size.toNat) .identity
        (MemRef.subscripts (t := t) [none] ᵖ[BitVec.ofNat t.bits i.toNat])
      let (_, h') ← Heap.store b.size s.base (BitVec.ofNat 64 j) y.toBitVec h
      pure ((ᵖ[] : Vals t []), h')) = _
    simp only [valid, address t s i bound, size, Bind.bind, Except.bind]
    unfold store index at e
    rw [e]
    rfl

theorem rmw_ok {x arg : UInt32} (fit : Fits t (a := .slice) s)
    (ok : Slice.rmw kind s i arg h = .ok (x, h')) (run) :
    (MemRef.rmw (t := t) kind).eval ᵖ[arg.toBitVec, View.vector s.base s.size.toNat,
      BitVec.ofNat t.bits i.toNat] run h = .ok (ᵖ[x.toBitVec], h') := by
  cases read : s.load i h with
  | error => simp [Slice.rmw, read, Bind.bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨old, mid⟩ := pair
    cases write : s.store i (.ofBitVec (kind.update old arg.toBitVec)) mid with
    | error => simp [Slice.rmw, read, write, Bind.bind, Except.bind] at ok
    | ok pair =>
      obtain ⟨_, after⟩ := pair
      simp [Slice.rmw, read, write, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
      obtain ⟨rfl, rfl⟩ := ok
      have stored := store_ok fit write
      simp only [MemRef.rmw, SSA.Op.simple, load_ok fit read, stored,
        Bind.bind, Except.bind, Pure.pure, Except.pure]

end Slice

theorem Slice.release_ok {n : UInt32} (fit : 4 * n.toNat < t.limit)
    (e : Heap.dealloc n r h = .ok ((), h')) (run) :
    (MemRef.dealloc (t := t)).eval ᵖ[View.vector r n.toNat] run h = .ok (ᵖ[], h') := by
  cases lookup : Heap.lookup h r n with
  | error f => simp [Heap.dealloc, lookup, Bind.bind, Except.bind] at e
  | ok b =>
    obtain ⟨valid, size⟩ := Slice.resolve fit lookup
    simp only [MemRef.dealloc, SSA.Op.simple, Bind.bind, Except.bind]
    erw [valid]
    simp only [size]
    erw [e]
    rfl

theorem Slice.alloc_ok {n : UInt32} (fit : 4 * n.toNat < t.limit) (h : Heap) (run) :
    (MemRef.alloc (t := t)).eval ᵖ[BitVec.ofNat t.bits n.toNat] run h =
      .ok (ᵖ[View.vector ⟨h.size⟩ n.toNat], h.push (some ⟨n, true, fun _ => none⟩)) := by
  simp only [MemRef.alloc, SSA.Op.simple]
  erw [Sys.index_exact t n, ite_eq_right (not_or_intro (Nat.not_le.mpr n.toNat_lt)
    (Nat.not_le.mpr fit)), UInt32.ofNat_toNat]
  rfl

theorem Cell.alloc_ok (h : Heap) (run) :
    (MemRef.alloc (t := t)).eval ᵖ[1] run h =
      .ok (ᵖ[View.vector ⟨h.size⟩ 1], h.push (some ⟨1, true, fun _ => none⟩)) := by
  cases t <;> rfl

end
end Sys
