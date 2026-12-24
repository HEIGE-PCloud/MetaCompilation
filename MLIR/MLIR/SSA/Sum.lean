module
public import MLIR.SSA.Func
public import MLIR.SSA.Arith
public import MLIR.SSA.MemRef
public import MLIR.SSA.Syntax

namespace MLIR.SSA.Sum
open Var
@[expose] public section

abbrev Args := [MemRef.vector]

def program : Block t Args [word] :=
  ssa% (a : MemRef.vector) {
    let (lo) := (Arith.index 0) ();
    let (step) := (Arith.index 1) ();
    let (n) := (MemRef.dim [none]) (a, lo);
    let (zero) := (Arith.const 32 0) ();
    let (sum) := for i in lo:n:step with (acc := zero) {
      let (x) := (MemRef.load [none]) (a, i);
      let (next) := (Arith.binary .add 32) (acc, x);
      return (next)
    };
    return (sum)
  }

structure Input (t : Target) (h : Heap) (r : Ref) (b : Buffer) (xs : List Word) : Prop where
  found : h[r.id]?.join = some b
  capacity : xs.length ≤ b.size.toNat
  fits : 4 * b.size.toNat < t.limit
  cells : ∀ i (hi : i < xs.length), b.cell i = some xs[i]

variable {t : Target} {h : Heap} {r : Ref} {b : Buffer} {xs : List Word}

theorem Input.bound (p : Input t h r b xs) : xs.length < t.limit := by
  have := p.capacity
  have := p.fits
  omega

theorem Input.index (p : Input t h r b xs) (i : Nat) (hi : i ≤ xs.length) :
    (BitVec.ofNat t.bits i).toNat = i := by
  have hpow : t.limit ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hi p.bound) hpow)]

theorem Input.resolve (p : Input t h r b xs) :
    MemRef.resolve t [none] .identity (View.vector r xs.length) h = .ok b := by
  simp [MemRef.resolve, View.vector, p.found, MemRef.matchesShape, MemRef.validLayout,
    p.capacity, Nat.not_le.mpr p.bound, Nat.not_le.mpr p.fits]

theorem Input.load (p : Input t h r b xs) (i : Nat) (hi : i < xs.length) (run) :
    (MemRef.load (t := t) [none]).eval ᵖ[View.vector r xs.length, BitVec.ofNat t.bits i] run h =
      .ok (ᵖ[xs[i]], h) := by
  have cap := Nat.lt_of_lt_of_le hi p.capacity
  apply MemRef.load_ok [none] ᵖ[BitVec.ofNat t.bits i] p.resolve _ p.found cap (p.cells i hi)
  simp only [MemRef.subscripts, p.index i (Nat.le_of_lt hi)]
  simp [MemRef.address, View.vector, MemRef.contiguous, hi]

/-- Mathematical prefix sum, reduced once at the result width. -/
def total (xs : List Word) := BitVec.ofNat 32 (xs.map BitVec.toNat).sum

theorem total_next (i : Nat) (hi : i < xs.length) :
    total (xs.take (i + 1)) = total (xs.take i) + xs[i] := by
  unfold total
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, BitVec.ofNat_add]
  simp

theorem invariant (body : SCF.Body t [word])
    (step : ∀ i (hi : i < xs.length) (acc : Word),
      body ᵖ[BitVec.ofNat t.bits i, acc] h = .ok (ᵖ[acc + xs[i]], h))
    (remaining i : Nat)
    (count : i + remaining = xs.length) :
    SCF.iterate body 1 remaining i ᵖ[total (xs.take i)] h =
      .ok (ᵖ[total xs], h) := by
  induction remaining generalizing i with
  | zero => simp [SCF.iterate, show i = xs.length by omega]
  | succ n ih =>
    have hi : i < xs.length := by omega
    rw [SCF.iterate, step i hi]
    exact (total_next i hi) ▸ ih (i+1) (by omega)

theorem loop_sum (xs : List Word) (body : SCF.Body t [word]) (h : Heap)
    (step : ∀ i (hi : i < xs.length) (acc : Word),
      body ᵖ[BitVec.ofNat t.bits i, acc] h = .ok (ᵖ[acc + xs[i]], h)) :
    SCF.iterate body 1 xs.length 0 ᵖ[0] h = .ok (ᵖ[total xs], h) :=
  invariant body step xs.length 0 (by omega)

def function (t : Target) : Func t Args [word] := .single program

theorem correct (p : Input t h r b xs) :
    (function t).eval ᵖ[View.vector r xs.length] h = .ok (ᵖ[total xs], h) := by
  have dim : ∀ run, (MemRef.dim (t := t) [none]).eval ᵖ[View.vector r xs.length, 0] run h =
      .ok (ᵖ[BitVec.ofNat t.bits xs.length], h) := by
    intro run
    simp only [MemRef.dim, Op.simple, p.resolve, bind, Except.bind]
    rfl
  have one : (1 : BitVec t.bits).toNat = 1 := by cases t <;> decide
  have zero : (0 : BitVec t.bits).toNat = 0 := by cases t <;> decide
  simp only [function, Func.single, Func.eval, program, Block.namedLet, Block.letE, Block.forE,
    Block.eval, Arith.const, Arith.index, Op.simple, Pack.select, Pack.get, Pack.append,
    dim, SCF.forOp, bind, Except.bind, zero, one, p.index xs.length (Nat.le_refl _)]
  rw [SCF.loop_unit _ _ _ _ p.bound]
  rw [loop_sum xs]
  · rfl
  · intro i hi acc
    simp only [Pack.get, Pack.append, p.load i hi]
    rfl

def pre (t : Target) : Pre t Args := fun ρ h =>
  ∃ r b xs, ρ = ᵖ[View.vector r xs.length] ∧ Input t h r b xs

def checked (t : Target) : Verified (pre t) [word] where
  code := function t
  safe := by
    rintro _ h ⟨r, b, xs, rfl, p⟩
    exact ⟨_, h, correct p⟩

end
end MLIR.SSA.Sum
