module
public import MLIR.Source.Compile
public import MLIR.Source.Mutation
public import MLIR.SSA.Store
public import MLIR.SSA.Syntax

open MetaCompilation.Runtime

namespace MLIR.Source.Mut
open SSA Var
@[expose] public section

def scalar (e : Expr) (t : Target) : Func t [word, word] [word] :=
  .single (e.lower here (there here) finish)

theorem scalar_call {e : Expr} {x y z : U32} (ok : e.eval x y = some z) (t : Target)
    (h : Heap) (run) :
    (scalar e t).call.eval ᵖ[x, y] run h = .ok (ᵖ[z], h) := by
  have body := e.lower_correct here (there here) finish
    (ᵖ[x, y] : Vals t [word, word]) h ok (finish_ok _ _ _)
  simp only [Func.call, scalar, Func.single, Func.eval, body]
  rfl

abbrev Locals := [SSA.Ty.index, SSA.Ty.index, SSA.Ty.index, SSA.Ty.index, SSA.Ty.index, MemRef.vector]

/-- The loop captures the upper bound, divisor, length, step, lower bound
and slice. Load both inputs before either write. -/
def Pair.body (p : Pair) (t : Target) : SSA.Block t (.index :: Locals) [] :=
  ssa% (i : SSA.Ty.index, half : SSA.Ty.index, two : SSA.Ty.index, n : SSA.Ty.index,
        one : SSA.Ty.index, zero : SSA.Ty.index, a : MemRef.vector) {
    let (last) := (Arith.indexBinary .sub) (n, one);
    let (j) := (Arith.indexBinary .sub) (last, i);
    let (x) := (MemRef.load [none]) (a, i);
    let (y) := (MemRef.load [none]) (a, j);
    let (l) := ((scalar p.left t).call) (x, y);
    let (r) := ((scalar p.right t).call) (x, y);
    let () := (MemRef.store [none]) (l, a, i);
    let () := (MemRef.store [none]) (r, a, j);
    return ()
  }

def locals (t : Target) (r : Ref) (n : Nat) : Vals t Locals :=
  ᵖ[BitVec.ofNat t.bits n / 2, 2, BitVec.ofNat t.bits n, 1, 0, View.vector r n]

def Pair.iteration (p : Pair) (t : Target) (r : Ref) (n : Nat) : SCF.Body t [] :=
  fun args => (p.body t).eval (args.append (locals t r n))

variable {t : Target} {h : Heap} {r : Ref} {b : Buffer} {xs : Slice}

/-- The two subtractions implement mathematical subtraction without wraparound. -/
theorem mirror (rep : VectorRep t h r b xs) (i : Nat) (hi : i < xs.length / 2) :
    BitVec.ofNat t.bits xs.length - 1 - BitVec.ofNat t.bits i =
      BitVec.ofNat t.bits (xs.length - 1 - i) := by
  have one : (1 : BitVec t.bits).toNat = 1 := by cases t <;> decide
  have len := rep.index xs.length (Nat.le_refl _)
  have idx := rep.index i (by omega)
  have last : (BitVec.ofNat t.bits xs.length - 1).toNat = xs.length - 1 := by
    rw [BitVec.toNat_sub_of_le, len, one]
    rw [BitVec.le_def, len, one]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le, last, idx, rep.index _ (by omega)]
  rw [BitVec.le_def, last, idx]
  omega

def Effect (t : Target) (r : Ref) (n : Nat) (h : Heap) (b : Buffer) (ys : Slice)
    (out : Except Fault (Vals t [] × Heap)) : Prop :=
  ∃ h' b', out = .ok (.nil, h') ∧ VectorRep t h' r b' ys ∧ PreservesOutside r n h b h' b'

theorem Pair.step (p : Pair) (rep : VectorRep t h r b xs) (i : Nat) (hi : i < xs.length / 2)
    {l v : U32}
    (hl : p.left.eval (xs[i]'(by omega)) (xs[xs.length - 1 - i]'(by omega)) = some l)
    (hv : p.right.eval (xs[i]'(by omega)) (xs[xs.length - 1 - i]'(by omega)) = some v) :
    Effect t r xs.length h b (update xs i l v)
      (p.iteration t r xs.length ᵖ[BitVec.ofNat t.bits i] h) := by
  obtain ⟨distinct, right⟩ := pair_bounds hi
  have left := Nat.lt_trans distinct right
  obtain ⟨h₁, b₁, rep₁, frame₁, write₁⟩ := rep.store i left l
  obtain ⟨h₂, b₂, rep₂, frame₂, write₂⟩ :=
    rep₁.store (xs.length - 1 - i) (by simpa using right) v
  simp only [List.length_set] at frame₂ write₂
  refine ⟨h₂, b₂, ?_, rep₂, frame₁.trans frame₂⟩
  simp only [iteration, locals, body, SSA.Block.namedLet, SSA.Block.letE, SSA.Block.eval,
    Pack.get, Pack.select, Pack.append, Arith.indexBinary, Arith.Binary.apply,
    SSA.Op.simple, bind, Except.bind, pure, Except.pure, mirror rep i hi, rep.load i left,
    rep.load _ right, scalar_call hl, scalar_call hv, write₁, write₂]

theorem Pair.simulate (p : Pair) (n i : Nat) (rep : VectorRep t h r b xs)
    {ys : Slice} (ok : p.run n i xs = some ys) :
    ys.length = xs.length ∧ Effect t r xs.length h b ys
      (SCF.iterate (p.iteration t r xs.length) 1 n i .nil h) := by
  induction n generalizing i xs h b with
  | zero =>
    rw [run] at ok
    cases Option.some.inj ok
    exact ⟨rfl, h, b, rfl, rep, .refl ..⟩
  | succ n ih =>
    rw [run] at ok
    split at ok
    · rename_i hi
      have left : i < xs.length := by omega
      have right : xs.length - 1 - i < xs.length := by omega
      cases hl : p.left.eval xs[i] xs[xs.length - 1 - i] with
      | none => simp [hl] at ok
      | some l =>
        cases hv : p.right.eval xs[i] xs[xs.length - 1 - i] with
        | none => simp [hl, hv] at ok
        | some v =>
          simp only [hl, hv, bind, Option.bind] at ok
          obtain ⟨h₁, b₁, step, rep₁, frame₁⟩ := p.step rep i hi hl hv
          obtain ⟨len, h₂, b₂, rest, rep₂, frame₂⟩ := ih (i+1) rep₁ ok
          simp only [update_length] at len rest frame₂
          refine ⟨len, h₂, b₂, ?_, rep₂, frame₁.trans frame₂⟩
          rw [SCF.iterate, step]
          exact rest
    · contradiction

def Pair.lower (p : Pair) (t : Target) : Func t Args [] := .single <|
  .letE (Arith.index 0) ᵖ[] <|
  .letE (Arith.index 1) ᵖ[] <|
  .letE (MemRef.dim [none]) ᵖ[there (there here), there here] <|
  .letE (Arith.index 2) ᵖ[] <|
  .letE (Arith.indexBinary .divu) ᵖ[there here, here] <|
  .forE (there (there (there (there here)))) here (there (there (there here))) ᵖ[]
    (p.body t) (.ret ᵖ[])

theorem Pair.lower_correct (p : Pair) (rep : VectorRep t h r b xs)
    {ys : Slice} (ok : p.run (xs.length / 2) 0 xs = some ys) :
    ys.length = xs.length ∧ Effect t r xs.length h b ys
      ((p.lower t).eval ᵖ[View.vector r xs.length] h) := by
  obtain ⟨len, h', b', loop, rep', frame⟩ := p.simulate _ _ rep ok
  refine ⟨len, h', b', ?_, rep', frame⟩
  have one : (1 : BitVec t.bits).toNat = 1 := by cases t <;> decide
  have zero : (0 : BitVec t.bits).toNat = 0 := by cases t <;> decide
  have two : (2 : BitVec t.bits) ≠ 0 := by cases t <;> decide
  have half : (BitVec.ofNat t.bits xs.length / 2).toNat = xs.length / 2 := by
    rw [BitVec.toNat_udiv, rep.index _ (Nat.le_refl _)]
    rw [show (2 : BitVec t.bits).toNat = 2 by cases t <;> decide]
  have fits : xs.length / 2 < t.limit := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) rep.bound
  simp only [lower, Func.single, Func.eval, SSA.Block.letE, SSA.Block.forE, SSA.Block.eval,
    Arith.index, Arith.indexBinary, Arith.Binary.apply, two, ↓reduceIte, SSA.Op.simple,
    Pack.select, Pack.get, Pack.append, rep.dim, SCF.forOp, bind, Except.bind, pure, Except.pure,
    zero, one, half, SCF.loop_unit _ _ _ _ fits]
  unfold iteration locals at loop
  rw [loop]
  rfl

end
end MLIR.Source.Mut
