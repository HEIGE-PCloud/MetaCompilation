module
public import MLIR.Sys.Optimize
public import MLIR.Sys.Syntax

namespace MLIR.Sys.OptimizeExample
@[expose] public section

def run := sys% (x : UInt32, y : UInt32) do
  let unused := x * x
  let product := x * y
  let duplicate := x * y
  if (1 <<< 33) == 2 then
    return product + duplicate + (11 * 3)
  else
    checkedDiv x 0

def spec : Contract run Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist r h' events =>
    let p := ρ .here * ρ (.there .here)
    r = p + p + 33 ∧ h' = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold run
    sys_wp

def baseline (t : SSA.Target) := compile t spec.certify
def optimized (t : SSA.Target) := compileOptimized t spec.certify optimize

end
end MLIR.Sys.OptimizeExample
