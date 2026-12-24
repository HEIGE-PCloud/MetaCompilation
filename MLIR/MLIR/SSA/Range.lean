module
public import MLIR.SSA.Arith

/-! An unsigned word count is widened before the signed scf.for comparison.
The induction variable always fits back into i32 in the loop body. -/
open MetaCompilation.Runtime

namespace MLIR.SSA.Range
open Var
@[expose] public section

abbrev wide := Ty.int 64

def widen : Op t [word] [wide] 0 σ :=
  .simple (fun ᵖ[x] h => .ok (ᵖ[BitVec.ofNat 64 x.toNat], h))
    fun xs => "arith.extui " ++ operands xs ++ " : i32 to i64"

def narrow : Op t [wide] [word] 0 σ :=
  .simple (fun ᵖ[x] h => .ok (ᵖ[BitVec.ofNat 32 x.toNat], h))
    fun xs => "arith.trunci " ++ operands xs ++ " : i64 to i32"

abbrev Body (t : Target) (a : Ty) (σ : Type) := Vals t [wide, a] → ActionOn σ (Vals t [a])

/-- A loop can end early only when the compiler supplies a proof that
the source body is inert on the flagged states. -/
inductive Stop : Ty → Type where
  | never : Stop a
  | first : Stop (.prod flag b)

def Stop.test : {a : Ty} → Stop a → Value t a → Bool
  | _, .never, _ => false
  | _, .first, x => x.1 == 1

def iterate (stop : Stop a) (body : Body t a σ) : Nat → Nat → Vals t [a] → ActionOn σ (Vals t [a])
  | 0, _, xs, h => .ok (xs, h)
  | n + 1, i, xs, h => do
    if stop.test (t := t) (xs.get .here) then return (xs, h)
    let (ys, h') ← body (.cons (BitVec.ofNat 64 i) xs) h
    iterate stop body n (i + 1) ys h'

/-- The while state includes the wide counter. The outer execute_region
projects it away, and the inner one runs the original typed body unchanged. -/
def renderWhile {b : Ty} (lo hi step : String) (init : RegNames (.prod flag b))
    (render : Render ⟨[wide, .prod flag b], [.prod flag b]⟩) (pad : String) : Print String := do
  let a := Ty.prod flag b
  let args ← freshNames [wide, a]
  let before ← freshNames [wide, a]
  let final ← freshNames [wide, a]
  let next ← freshNames [a]
  let iv := before.get .here
  let stop := (before.get (.there .here)).1
  let binders := csv ((names before).zipWith (fun x v => x ++ " = " ++ v)
    (names (Γ := [wide, a]) ᵖ[lo, init]))
  let inRange ← fresh
  let zero ← fresh
  let active ← fresh
  let more ← fresh
  let inc ← fresh
  let inner ← render args (pad ++ "      ") "scf.yield"
  let hdr := tuple [wide, a]
  let acc := final.get (.there .here)
  return "scf.execute_region -> " ++ tuple [a] ++ " {\n" ++
    pad ++ "  " ++ operands final ++ " = scf.while (" ++ binders ++ ") : " ++ hdr ++ " -> " ++ hdr ++ " {\n" ++
    pad ++ s!"    {inRange} = arith.cmpi ult, {iv}, {hi} : i64\n" ++
    pad ++ s!"    {zero} = arith.constant false\n" ++
    pad ++ s!"    {active} = arith.cmpi eq, {stop}, {zero} : i1\n" ++
    pad ++ s!"    {more} = arith.andi {inRange}, {active} : i1\n" ++
    pad ++ "    " ++ terminator ("scf.condition(" ++ more ++ ")") before ++ "\n" ++
    pad ++ "  } do {\n" ++ pad ++ "  ^bb0(" ++ typed args ++ "):\n" ++
    pad ++ "    " ++ operands next ++ " = scf.execute_region -> " ++ tuple [a] ++ " {\n" ++
    inner ++ pad ++ "    }\n" ++
    pad ++ s!"    {inc} = arith.addi {args.get .here}, {step} : i64\n" ++
    pad ++ "    " ++ terminator "scf.yield" (.cons (a := wide) inc next) ++ "\n" ++
    pad ++ "  }\n" ++ pad ++ "  " ++ terminator "scf.yield" (Γ := [a]) ᵖ[acc] ++ "\n" ++ pad ++ "}"

def renderLoop (lo hi step : String) (pad : String) :
    {a : Ty} → Stop a → RegNames a → Render ⟨[wide, a], [a]⟩ → Print String
  | _, .first, init, render => renderWhile lo hi step init render pad
  | a, .never, init, render => do
    let iv ← fresh
    let acc ← freshRegs a
    let args := csv ((regList a acc).zipWith (fun name value => name ++ " = " ++ value) (regList a init))
    let body ← render ᵖ[iv, acc] (pad ++ "  ") "scf.yield"
    return s!"scf.for {iv} = {lo} to {hi} step {step} iter_args({args}) -> ({a.text}) : i64" ++
      " {\n" ++ body ++ pad ++ "}"

/-- Specialization to the half-open range [0, hi) with unit stride.
The initial value, bound and final increment must fit in signed i64. -/
def forOp (a : Ty) (stop : Stop a) : Op t [wide, wide, wide, a] [a] 1 σ where
  region _ := ⟨[wide, a], [a]⟩
  eval := fun ᵖ[lo, hi, step, init] run h =>
    if lo = 0 ∧ step = 1 ∧ hi.toNat < 2^63 then
      iterate stop (run 0) hi.toNat 0 ᵖ[init] h
    else .error .invalidLoop
  render := fun ᵖ[lo, hi, step, init] render pad => renderLoop lo hi step pad stop init (render 0)

abbrev Bounds (Γ : Ctx) := wide :: wide :: wide :: Γ
abbrev Scope (Γ : Ctx) (a : Ty) := word :: wide :: a :: Bounds Γ

def loop (stop : Stop a) (count : Var Γ word) (init : Var Γ a) (body : Block t (Scope Γ a) [a] σ)
    (rest : Block t (a :: Bounds Γ) O σ) : Block t Γ O σ :=
  .letE (Arith.const 64 0) ᵖ[] <|
  .letE (Arith.const 64 1) ᵖ[] <|
  .letE widen ᵖ[there (there count)] <|
  .bind (forOp a stop) ᵖ[there (there here), here, there here, there (there (there init))]
    (fun _ => .letE narrow ᵖ[here] body) rest

def bounds (n : Word) (vs : Vals t Γ) : Vals t (Bounds Γ) :=
  .cons (BitVec.ofNat 64 n.toNat) (.cons 1 (.cons 0 vs))

def region (body : Block t (Scope Γ a) [a] σ) (vs : Vals t (Bounds Γ)) : Body t a σ :=
  fun xs => (Block.letE narrow ᵖ[here] body).eval (xs.append vs)

theorem eval_loop (stop : Stop a) (count : Var Γ word) (init : Var Γ a) (body : Block t (Scope Γ a) [a] σ)
    (rest : Block t (a :: Bounds Γ) O σ) (vs : Vals t Γ) (h : σ)
    (ok : iterate stop (region body (bounds (vs.get count) vs)) (vs.get count).toNat 0
      ᵖ[vs.get init] h = .ok (ᵖ[x], h')) :
    (loop stop count init body rest).eval vs h =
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
