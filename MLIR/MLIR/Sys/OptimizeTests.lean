module
import MLIR.Sys.OptimizeExample
import MLIR.Sys.LinkExample
import MLIR.Sys.Validate
import MLIR.Sys.SpecializeExample
import MLIR.Sys.FusionExample
meta import MLIR.Sys.OptimizeExample

namespace MLIR.Sys.OptimizeTests

def reduced := sys% (x : UInt32, y : UInt32) do
  let p := x * y
  return p + p + 33

example : OptimizeExample.run.optimize .empty = reduced := rfl

def nested := sys% (x : UInt32, y : UInt32) do
  let unused := y * 3
  let p := x * y
  fold y p fun i acc => do
    return acc + (x * y) + i

def loop := sys% (x : UInt32, y : UInt32) do
  let p := x * y
  fold y p fun i acc => do
    return acc + p + i

example : nested.optimize .empty = loop := rfl

def square := sys% (x : UInt32) do return x * x
def caller := sys% (x : UInt32) do
  let y := x + 1
  let z := y
  call square z

example : caller.optimize .empty = (sys% (x : UInt32) do
    let y := x + 1
    call square y) := rfl

def effects := sys% (s : Slice, x : UInt32) do
  let a ← get s 0
  set s 0 x
  let b ← get s 0
  let c ← checkedDiv x 0
  let d ← alloc
  let e ← foreign LinkExample.remainder x x
  return b

example : effects.optimize .empty = effects := rfl

def badTag : Program [] .unit := .switch (.const 2) (.ret .unit) (.ret .unit)
example : badTag.optimize .empty = badTag := rfl
example : ((badTag.optimize .empty).denote Env.empty).run Policy.unrestricted.fallback 1 #[] =
    ([], some (.error .invalidTag)) := rfl

example : (Expr.simplify (.add (.const 4294967295) (.const 1) : Expr [] .u32)) = .const 0 := rfl

example : Compiled .p32 LinkExample.spec.certify :=
  compileOptimized .p32 LinkExample.spec.certify (optimize.thenP optimize)

def original := sys% (x : UInt32) do return x * 3 + (x + 1) * 4

def originalSpec : Contract original Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist r h' events =>
    r = ρ .here * 3 + (ρ .here + 1) * 4 ∧ h' = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold original
    sys_wp

def x : Expr [.u32] .u32 := .var .here
def candidate := Expr.add (.mul x (.const 7)) (.const 4)

example : Compiled .p32 originalSpec.certify :=
  compileReplacement .p32 originalSpec.certify (Validate.accept _ candidate)

example : Validate.check (.add x x) (.mul x (.const 2)) = true := by decide
example : Validate.check (.add x x) (.mul x (.const 3)) = false := by decide
example : Validate.check (.add x (.const 4294967295)) (.add x (.const 0)) = false := by decide
example : True := by
  fail_if_success
    have _ := compileReplacement .p64 originalSpec.certify (Validate.accept _ x)
  trivial

private def refuse : Policy.unrestricted.Handler
  | _, .allocate _ => ⟨false, trivial⟩
  | hist, q => Policy.unrestricted.fallback hist q

-- The precondition excludes the fallback. Without it, refusal is observable.
example : (Scratch.run.denote (Env.push (t := .slice) (Env.push (Env.push Env.empty 42) 0) ⟨⟨0⟩, 0⟩)).run
    refuse 2 #[some ⟨0, false, fun _ => none⟩] =
    ([⟨.allocate 1, false⟩], some (.error .allocationFailed)) := rfl

end MLIR.Sys.OptimizeTests
