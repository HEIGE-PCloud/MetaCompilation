module
public import MLIR.SSA.Arith

/-! An unsigned word count is widened before the signed scf.for comparison.
The induction variable always fits back into i32 in the loop body. -/
namespace MLIR.SSA.Range
open Var
@[expose] public section

abbrev wide := Ty.int 64

def widen : Op t [word] [wide] :=
  .simple (fun ᵖ[x] h => .ok (ᵖ[BitVec.ofNat 64 x.toNat], h))
    fun xs => "arith.extui " ++ operands xs ++ " : i32 to i64"

def narrow : Op t [wide] [word] :=
  .simple (fun ᵖ[x] h => .ok (ᵖ[BitVec.ofNat 32 x.toNat], h))
    fun xs => "arith.trunci " ++ operands xs ++ " : i64 to i32"

abbrev Body (t : Target) (a : Ty) := Vals t [wide, a] → Exec (Vals t [a])

def iterate (body : Body t a) : Nat → Nat → Vals t [a] → Exec (Vals t [a])
  | 0, _, xs, h => .ok (xs, h)
  | n + 1, i, xs, h => do
    let (ys, h') ← body (.cons (BitVec.ofNat 64 i) xs) h
    iterate body n (i + 1) ys h'

/-- Specialization to the half-open range [0, hi) with unit stride.
The initial value, bound and final increment must fit in signed i64. -/
def forOp (a : Ty) : Op t [wide, wide, wide, a] [a] 1 where
  region _ := ⟨[wide, a], [a]⟩
  eval := fun ᵖ[lo, hi, step, init] run h =>
    if lo = 0 ∧ step = 1 ∧ hi.toNat < 2^63 then
      iterate (run 0) hi.toNat 0 ᵖ[init] h
    else .error .invalidLoop
  render := fun ᵖ[lo, hi, step, init] render pad => do
    let iv ← fresh
    let acc ← freshRegs a
    let args := csv ((regList a acc).zipWith (fun name value => name ++ " = " ++ value) (regList a init))
    let body ← render 0 ᵖ[iv, acc] (pad ++ "  ") "scf.yield"
    return s!"scf.for {iv} = {lo} to {hi} step {step} iter_args({args}) -> ({a.text}) : i64" ++
      " {\n" ++ body ++ pad ++ "}"

abbrev Bounds (Γ : Ctx) := wide :: wide :: wide :: Γ
abbrev Scope (Γ : Ctx) (a : Ty) := word :: wide :: a :: Bounds Γ

def loop (count : Var Γ word) (init : Var Γ a) (body : Block t (Scope Γ a) [a])
    (rest : Block t (a :: Bounds Γ) O) : Block t Γ O :=
  .letE (Arith.const 64 0) ᵖ[] <|
  .letE (Arith.const 64 1) ᵖ[] <|
  .letE widen ᵖ[there (there count)] <|
  .bind (forOp a) ᵖ[there (there here), here, there here, there (there (there init))]
    (fun _ => .letE narrow ᵖ[here] body) rest

def bounds (n : Word) (vs : Vals t Γ) : Vals t (Bounds Γ) :=
  .cons (BitVec.ofNat 64 n.toNat) (.cons 1 (.cons 0 vs))

def region (body : Block t (Scope Γ a) [a]) (vs : Vals t (Bounds Γ)) : Body t a :=
  fun xs => (Block.letE narrow ᵖ[here] body).eval (xs.append vs)

theorem eval_loop (count : Var Γ word) (init : Var Γ a) (body : Block t (Scope Γ a) [a])
    (rest : Block t (a :: Bounds Γ) O) (vs : Vals t Γ) (h : Heap)
    (ok : iterate (region body (bounds (vs.get count) vs)) (vs.get count).toNat 0
      ᵖ[vs.get init] h = .ok (ᵖ[x], h')) :
    (loop count init body rest).eval vs h =
      rest.eval (.cons x (bounds (vs.get count) vs)) h' := by
  have fit := (vs.get count : Word).isLt
  have exact64 : (BitVec.ofNat 64 (vs.get count).toNat).toNat = (vs.get count).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have signed : (vs.get count).toNat < 2^63 := by omega
  simp only [loop, Block.letE, Block.eval, Pack.select, Pack.get, Pack.append, Arith.const,
    widen, Op.simple, Bind.bind, Except.bind, forOp, exact64, signed, and_self, ite_true]
  unfold region bounds at ok
  erw [ok]
  rfl

end
end MLIR.SSA.Range
