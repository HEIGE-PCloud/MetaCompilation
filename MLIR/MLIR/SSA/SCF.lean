module
public import MLIR.SSA.Core

open MetaCompilation.Runtime

namespace MLIR.SSA
@[expose] public section

namespace SCF

def choose (R : Ctx) : Op t [flag] R 2 σ where
  region _ := ⟨[], R⟩
  eval := fun ᵖ[c] run => if c = 1 then run 0 .nil else run 1 .nil
  render := fun ᵖ[c] render pad => do
    let yes ← render 0 .nil (pad ++ "  ") "scf.yield"
    let no ← render 1 .nil (pad ++ "  ") "scf.yield"
    let out := if R.isEmpty then "" else " -> " ++ tuple R
    return "scf.if " ++ c ++ out ++ " {\n" ++ yes ++ pad ++ "} else {\n" ++ no ++ pad ++ "}"

abbrev Body (t : Target) (R : Ctx) := Vals t (.index :: R) → Exec (Vals t R)

/-- The body receives the induction variable and the previous iteration's results. -/
def iterate (body : Body t R) (step : Nat) : Nat → Nat → Vals t R → Exec (Vals t R)
  | 0, _, xs, h => .ok (xs, h)
  | n+1, i, xs, h => do
    let (ys, h') ← body (.cons (BitVec.ofNat t.bits i) xs) h
    iterate body step n (i + step) ys h'

/-- Restrict signed scf.for to nonnegative bounds and positive steps. Check the
first induction value past the last iteration, even though the body never sees it. -/
def loop (body : Body t R) (lo hi step : Nat) (xs : Vals t R) : Exec (Vals t R) := fun h =>
  let n := (hi - lo + step - 1) / step
  if step = 0 ∨ step ≥ t.limit ∨ hi ≥ t.limit then .error .invalidLoop
  else if lo + n * step ≥ t.limit then .error .indexOverflow
  else iterate body step n lo xs h

def forOp (R : Ctx) : Op t (.index :: .index :: .index :: R) R 1 where
  region _ := ⟨.index :: R, R⟩
  eval := fun (.cons lo (.cons hi (.cons step xs))) run =>
    loop (run 0) lo.toNat hi.toNat step.toNat xs
  render := fun (.cons lo (.cons hi (.cons step xs))) render pad => do
    let iv ← fresh
    let ys ← freshNames R
    let args := csv ((names ys).zipWith (fun y x => y ++ " = " ++ x) (names xs))
    let carry := if R.isEmpty then "" else " iter_args(" ++ args ++ ") -> " ++ tuple R
    let body ← render 0 (.cons iv ys) (pad ++ "  ") "scf.yield"
    return s!"scf.for {iv} = {lo} to {hi} step {step}" ++ carry ++ " {\n" ++ body ++ pad ++ "}"

theorem loop_unit (body : Body t R) (n : Nat) (xs : Vals t R) (h : Heap)
    (fits : n < t.limit) : loop body 0 n 1 xs h = iterate body 1 n 0 xs h := by
  have one : 1 < t.limit := by cases t <;> decide
  simp [loop, Nat.not_le.mpr one, Nat.not_le.mpr fits]

end SCF

def Block.ifE (c : Var Γ flag) (yes no : Block t Γ R σ) (rest : Block t (R ++ Γ) O σ) :
    Block t Γ O σ :=
  .bind (SCF.choose R) ᵖ[c] (fun i => if i = 0 then yes else no) rest

theorem Block.eval_ifE {c : Var Γ flag} {yes no : Block t Γ R σ}
    {rest : Block t (R ++ Γ) O σ} {vs : Vals t Γ} {h : σ}
    (selected : (if vs.get c = 1 then yes else no).eval vs h = .ok (ys, h')) :
    (Block.ifE c yes no rest).eval vs h = rest.eval (ys.append vs) h' := by
  by_cases test : vs.get c = 1#1 <;>
    simp [ifE, eval, Pack.select, SCF.choose, test, Pack.append, Bind.bind, Except.bind] at selected ⊢ <;>
    rw [selected] <;> rfl

def Block.forE (lo hi step : Var Γ .index) (init : Vars Γ R)
    (body : Block t (.index :: R ++ Γ) R) (rest : Block t (R ++ Γ) O) : Block t Γ O :=
  .bind (SCF.forOp R) (.cons lo (.cons hi (.cons step init))) (fun _ => body) rest

end
end MLIR.SSA
