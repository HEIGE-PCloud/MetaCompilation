module
public import Sys.Target.MLIR.Memory

open MetaCompilation.Runtime
open MLIR

namespace Sys
open SSA
@[expose] public section

theorem vector_load_ok {s : Slice} {t : Target} {q : Quad} {i : UInt32}
    (fit : 4 * s.size.toNat < t.limit) (ok : Quad.load s.size s.base i.toNat h = .ok q) :
    ∀ run, (SIMD.load (t := t)).eval ᵖ[View.vector s.base s.size.toNat, BitVec.ofNat t.bits i.toNat]
      run h = .ok (ᵖ[q], h) := by
  intro run
  have valid := not_or_intro (Nat.not_le.mpr s.size.toNat_lt) (Nat.not_le.mpr fit)
  simp only [SIMD.load, View.vector, ite_eq_right valid, index_exact, UInt32.ofNat_toNat, ok, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem dot4_ok {ρ : Env DotArgs} (fit : Env.Fits t ρ)
    (ok : dot4 ρ h = .ok (x, h')) :
    (SIMD.dot (t := t)).eval (inputs t ρ) h = .ok (ᵖ[x.toBitVec], h') := by
  let a := ρ .here
  let i := ρ (.there .here)
  let b := ρ (.there (.there .here))
  let j := ρ (.there (.there (.there .here)))
  cases left : Quad.load a.size a.base i.toNat h with
  | error f =>
    unfold a i at left
    simp [dot4, left, Bind.bind, Except.bind] at ok
  | ok l =>
    cases right : Quad.load b.size b.base j.toNat h with
    | error f =>
      unfold a i at left
      unfold b j at right
      simp [dot4, left, right, Bind.bind, Except.bind] at ok
    | ok r =>
      have lrun := vector_load_ok (s := a) (i := i) (fit .here) left
      have rrun := vector_load_ok (s := b) (i := j) (fit (.there (.there .here))) right
      unfold a i at left lrun
      unfold b j at right rrun
      simp [dot4, left, right, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
      obtain ⟨rfl, rfl⟩ := ok
      simp only [SIMD.dot, Func.single, Func.eval, SSA.Block.letE, SSA.Block.eval, inputs,
        Pack.select, Pack.get, Pack.append, encode, Arith.toIndex, UInt32.toNat_toBitVec,
        SIMD.mul, SIMD.reduce, SSA.Op.simple, lrun, rrun, Bind.bind, Except.bind]
      rfl

end
end Sys
