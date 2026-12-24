module
public import Sys.Target.MLIR.Memory

open MetaCompilation.Runtime
open MLIR

namespace Sys.Window
open SSA
@[expose] public section

variable {t : Target} {w dst : Window} {s : Slice} {h h' : Heap} {i n : UInt32}

private theorem layout (w : Window) :
    MemRef.validLayout w.view .strided w.source.size.toNat = true := by
  have := w.within
  simp [MemRef.validLayout, view, MemRef.span, MemRef.insertAxis, List.foldlM]
  split <;> omega

theorem resolve (fit : 4 * w.source.size.toNat < t.limit)
    (ok : Heap.lookup h w.source.base w.source.size = .ok b) :
    MemRef.resolve t [none] .strided w.view h = .ok b ∧ b.size = w.source.size := by
  unfold Heap.lookup at ok
  split at ok
  · contradiction
  · rename_i entry found
    split at ok
    · rename_i size
      cases ok
      have len : w.count.toNat < t.limit := by have := w.within; omega
      have pos : 1 < t.limit := by cases t <;> decide
      have valid := layout w
      unfold view at valid
      simp [MemRef.resolve, view, found, size, MemRef.matchesShape, valid,
        Nat.not_le.mpr fit, Nat.not_le.mpr len, Nat.not_le.mpr pos]
    · contradiction

private theorem one (t : Target) : (1 : BitVec t.bits).toNat = 1 := by cases t <;> rfl

theorem borrow_ok (fit : Fits t (a := .slice) s)
    (ok : s.full.sub i n h = .ok (dst, h')) (run) :
    (MemRef.subview (t := t) .identity).eval
      ᵖ[View.vector s.base s.size.toNat, BitVec.ofNat t.bits i.toNat,
        BitVec.ofNat t.bits n.toNat, 1] run h = .ok (ᵖ[dst.view], h') := by
  obtain ⟨b, lookup, bound, rfl, rfl⟩ := sub_ok.mp ok
  have valid := (Slice.resolve (r := s.base) (n := s.size) fit lookup).1
  change i.toNat + n.toNat ≤ s.size.toNat at bound
  simp only [MemRef.subview, SSA.Op.simple, Bind.bind, Except.bind]
  erw [valid]
  simp only [index_exact, one]
  simp [View.vector, Nat.not_lt_of_ge bound, view, cut, Slice.full,
    Pure.pure, Except.pure]

theorem reborrow_ok (fit : 4 * w.source.size.toNat < t.limit)
    (ok : w.sub i n h = .ok (dst, h')) (run) :
    (MemRef.subview (t := t) .strided).eval
      ᵖ[w.view, BitVec.ofNat t.bits i.toNat, BitVec.ofNat t.bits n.toNat, 1] run h =
        .ok (ᵖ[dst.view], h') := by
  obtain ⟨b, lookup, bound, rfl, rfl⟩ := sub_ok.mp ok
  have valid := (resolve (w := w) fit lookup).1
  simp only [MemRef.subview, SSA.Op.simple, Bind.bind, Except.bind]
  erw [valid]
  simp only [index_exact, one]
  simp [view, Nat.not_lt_of_ge bound, cut, Pure.pure, Except.pure]

theorem dim_ok (fit : 4 * w.source.size.toNat < t.limit) (e : w.width h = .ok (n, h')) (run) :
    (MemRef.dim (t := t) [none] .strided).eval ᵖ[w.view, 0] run h =
      .ok (ᵖ[BitVec.ofNat t.bits n.toNat], h') := by
  cases lookup : Heap.lookup h w.source.base w.source.size with
  | error f => simp [width, lookup, Bind.bind, Except.bind] at e
  | ok b =>
    have valid := (resolve (w := w) fit lookup).1
    simp [width, lookup, Bind.bind, Except.bind, Pure.pure, Except.pure] at e
    rcases e with ⟨rfl, rfl⟩
    simp only [MemRef.dim, SSA.Op.simple, valid, Bind.bind, Except.bind]
    rfl

private theorem address (t : Target) (bound : i.toNat < w.count.toNat) :
    MemRef.address w.view .strided
      (MemRef.subscripts (t := t) [none] ᵖ[BitVec.ofNat t.bits i.toNat]) =
      .ok (w.start + i.toNat) := by
  simp only [MemRef.subscripts, index_exact]
  simp [MemRef.address, view, bound]

theorem load_ok (fit : 4 * w.source.size.toNat < t.limit)
    (e : w.load i h = .ok (x, h')) (run) :
    (MemRef.load (t := t) [none] .strided).eval
      ᵖ[w.view, BitVec.ofNat t.bits i.toNat] run h = .ok (ᵖ[x], h') := by
  unfold load at e
  split at e
  · rename_i bound
    cases lookup : Heap.lookup h w.source.base w.source.size with
    | error f => simp [Heap.load, lookup, Bind.bind, Except.bind] at e
    | ok b =>
      obtain ⟨valid, size⟩ := resolve (w := w) fit lookup
      change (do
        let b ← MemRef.resolve t [none] .strided w.view h
        let j ← MemRef.address w.view .strided
          (MemRef.subscripts (t := t) [none] ᵖ[BitVec.ofNat t.bits i.toNat])
        let (x, h') ← Heap.load b.size w.view.base (BitVec.ofNat 64 j) h
        pure ((ᵖ[x] : Vals t [word]), h')) = _
      simp only [valid, address t bound, size, Bind.bind, Except.bind]
      erw [e]
      rfl
  · contradiction

theorem store_ok (fit : 4 * w.source.size.toNat < t.limit)
    (e : w.store i y h = .ok ((), h')) (run) :
    (MemRef.store (t := t) [none] .strided).eval
      ᵖ[y.toBitVec, w.view, BitVec.ofNat t.bits i.toNat] run h = .ok (ᵖ[], h') := by
  unfold store at e
  split at e
  · rename_i bound
    cases lookup : Heap.lookup h w.source.base w.source.size with
    | error f => simp [Heap.store, lookup, Bind.bind, Except.bind] at e
    | ok b =>
      obtain ⟨valid, size⟩ := resolve (w := w) fit lookup
      change (do
        let b ← MemRef.resolve t [none] .strided w.view h
        let j ← MemRef.address w.view .strided
          (MemRef.subscripts (t := t) [none] ᵖ[BitVec.ofNat t.bits i.toNat])
        let (_, h') ← Heap.store b.size w.view.base (BitVec.ofNat 64 j) y.toBitVec h
        pure ((ᵖ[] : Vals t []), h')) = _
      simp only [valid, address t bound, size, Bind.bind, Except.bind]
      erw [e]
      rfl
  · contradiction

end
end Sys.Window
