module
public import MLIR.Source.Lower
public import MLIR.SSA.Vector
public import MLIR.SSA.Func

open MetaCompilation.Runtime

namespace MLIR.Source
open SSA Var
@[expose] public section

abbrev Args := [MemRef.vector]

/-- Bind the lower bound, stride, length and initial accumulator. The loop
body sees the induction variable and previous accumulator before these locals. -/
def Program.lower (p : Program) (t : Target) : Func t Args [word] := .single <|
  .letE (Arith.index 0) ᵖ[] <|
  .letE (Arith.index 1) ᵖ[] <|
  .letE (MemRef.dim [none]) ᵖ[there (there here), there here] <|
  .letE (Arith.const 32 p.init) ᵖ[] <|
  .forE (there (there (there here))) (there here) (there (there here)) ᵖ[here]
    (.letE (MemRef.load [none]) ᵖ[there (there (there (there (there (there here))))), here]
      (p.body.lower (there (there here)) here finish))
    (.ret ᵖ[here])

/-- Simulate the source fold over the suffix beginning at i. Each step
consumes one element and preserves the entire backing heap. -/
theorem Expr.simulate (e : Expr) (xs : List U32) (h : Heap) (body : SCF.Body t [word])
    (step : ∀ i (hi : i < xs.length) a b, e.eval a xs[i] = some b →
      body ᵖ[BitVec.ofNat t.bits i, a] h = .ok (ᵖ[b], h))
    (n i : Nat) (count : i + n = xs.length) (a y : U32)
    (ok : e.run (xs.drop i) a = some y) :
    SCF.iterate body 1 n i ᵖ[a] h = .ok (ᵖ[y], h) := by
  induction n generalizing i a with
  | zero =>
    simp only [Nat.add_zero] at count
    rw [count, List.drop_length, run] at ok
    rw [Option.some.inj ok]
    rfl
  | succ n ih =>
    have hi : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hi, run] at ok
    cases he : e.eval a xs[i] with
    | none => simp [he] at ok
    | some b =>
      rw [SCF.iterate, step i hi a b he]
      exact ih (i + 1) (by omega) b (by simpa [he] using ok)

theorem Program.lower_correct (p : Program) {xs : List U32} {h : Heap} {r : Ref} {b : Buffer}
    (rep : VectorRep t h r b xs) {y : U32} (ok : p.eval xs = some y) :
    (p.lower t).eval ᵖ[View.vector r xs.length] h = .ok (ᵖ[y], h) := by
  have one : (1 : BitVec t.bits).toNat = 1 := by cases t <;> decide
  have zero : (0 : BitVec t.bits).toNat = 0 := by cases t <;> decide
  simp only [lower, Func.single, Func.eval, SSA.Block.letE, SSA.Block.forE, SSA.Block.eval,
    Arith.const, Arith.index, SSA.Op.simple, Pack.select, Pack.get, Pack.append,
    rep.dim, SCF.forOp, bind, Except.bind, zero, one, rep.index xs.length (Nat.le_refl _)]
  rw [SCF.loop_unit _ _ _ _ rep.bound]
  rw [p.body.simulate xs h _ _ xs.length 0 (by omega) p.init y ok]
  · rfl
  · intro i hi a b step
    simp only [Pack.get, Pack.append, rep.load i hi]
    exact Expr.lower_correct _ _ _ _ _ _ step (finish_ok _ _ _)

/-- The ABI representation and the source precondition are the only
requirements on the caller. -/
def inputs (t : Target) (P : Pre) : SSA.Pre t Args := fun ρ h =>
  ∃ xs r b, P xs ∧ VectorRep t h r b xs ∧ ρ = ᵖ[View.vector r xs.length]

structure Compiled (t : Target) (src : Certified P Q) where
  target : SSA.Verified (inputs t P) [word]
  refines : ∀ xs h r b, P xs → VectorRep t h r b xs →
    ∃ y, src.program.eval xs = some y ∧ Q xs y ∧
      target.code.eval ᵖ[View.vector r xs.length] h = .ok (ᵖ[y], h)

def compile (t : Target) (src : Certified P Q) : Compiled t src where
  target := {
    code := src.program.lower t
    safe := by
      rintro _ h ⟨xs, r, b, pre, rep, rfl⟩
      obtain ⟨y, run, _⟩ := src.correct xs pre
      exact ⟨ᵖ[y], h, src.program.lower_correct rep run⟩
  }
  refines := by
    intro xs h r b pre rep
    obtain ⟨y, run, post⟩ := src.correct xs pre
    exact ⟨y, run, post, src.program.lower_correct rep run⟩

end
end MLIR.Source
