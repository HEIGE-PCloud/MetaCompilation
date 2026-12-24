module
public import MLIR.SSA.Sum
public import MLIR.SSA.Math

open MetaCompilation.Runtime

namespace MLIR.SSA.Examples
open Var
@[expose] public section

def count : Verified (σ := Heap) (t := .p64) (I := [word]) (fun _ _ => True) [word] where
  code := .single (.letE (Math.ctpop 32) ᵖ[here] (.ret ᵖ[here]))
  safe := by
    intro ρ h _
    match ρ with
    | ᵖ[x] => exact ⟨ᵖ[x.cpop], h, rfl⟩

abbrev half := Ty.int 16
abbrev PairArgs := [half, half, flag]
abbrev PairResult := [half, half]

/-- The false path swaps the two values before passing them to the join. -/
def order : Func t PairArgs PairResult where
  entry := .ret (Vars.all PairArgs)
  exit := .cond (there (there here))
    ⟨there here, ᵖ[here, there here]⟩ ⟨here, ᵖ[here, there here]⟩
  blocks := .cons (.ret (Vars.all PairResult))
    (.br ⟨here, ᵖ[there here, here]⟩)
    (.cons (.ret (Vars.all PairResult)) (.ret (Vars.all PairResult)) .nil)

def weighted : Func t PairArgs [half] := .single <|
  ssa% (x : half, y : half, c : flag) {
    let (a, b) := (order.call) (x, y, c);
    let (factor) := if c then {
      let (two) := (Arith.const 16 2) ();
      return (two)
    } else {
      let (three) := (Arith.const 16 3) ();
      return (three)
    };
    let (scaled) := (Arith.binary .mul 16) (factor, b);
    let (result) := (Arith.binary .add 16) (a, scaled);
    return (result)
  }

theorem weighted_correct (t : Target) (x y : BitVec 16) (c : BitVec 1) (h : Heap) :
    (weighted (t := t)).eval ᵖ[x, y, c] h =
      .ok (ᵖ[if c = 1 then x + 2 * y else y + 3 * x], h) := by
  have hc : c = 0 ∨ c = 1 := by
    have := c.isLt
    by_cases h0 : c.toNat = 0
    · exact .inl (BitVec.eq_of_toNat_eq h0)
    · right; apply BitVec.eq_of_toNat_eq; change c.toNat = 1; omega
  rcases hc with rfl | rfl <;> rfl

def checkedWeighted : Verified (σ := Heap) (t := .p64) (I := PairArgs) (fun _ _ => True) [half] where
  code := weighted
  safe := by
    intro ρ h _
    match ρ with
    | ᵖ[x, y, c] => exact ⟨_, h, weighted_correct _ x y c h⟩

abbrev matrix := Ty.memref [none, none] .strided
abbrev Access := [matrix, Ty.index, Ty.index]

def read2D : Func t Access [word] := .single <|
  .letE (MemRef.load [none, none] .strided) (Vars.all Access) <|
  .ret ᵖ[here]

/-- The caller supplies a live descriptor and an initialized physical slot. -/
def readable (t : Target) : Pre t Access := fun ᵖ[v, i, j] h =>
  ∃ b k x, MemRef.resolve t [none, none] .strided v h = .ok b ∧
    MemRef.address v .strided [i.toNat, j.toNat] = .ok k ∧
    h[v.base.id]?.join = some b ∧ k < b.size.toNat ∧ b.cell k = some x

def checkedRead2D : Verified (readable .p64) [word] where
  code := read2D
  safe := by
    intro ρ h
    match ρ with
    | ᵖ[v, i, j] =>
    intro pre
    simp only [readable] at pre
    obtain ⟨b, k, x, valid, addr, live, bound, cell⟩ := pre
    have read := MemRef.load_ok [none, none] ᵖ[i, j] valid addr live bound cell
    refine ⟨ᵖ[x], h, ?_⟩
    simp only [read2D, Func.single, Func.eval, Block.letE, Block.eval, Vars.all, Vars.all.weaken,
      Pack.select, Pack.get]
    erw [read]
    rfl

end
end MLIR.SSA.Examples
