module
public import MLIR.SSA.Core

/-! A dialect extension using only the public SSA interface. -/
open MetaCompilation.Runtime

namespace MLIR.SSA.Math
@[expose] public section

def ctpop (w : Nat) (ok : 0 < w ∧ w < 2^24 := by decide) : Op t [.int w ok] [.int w ok] :=
  .simple (fun ᵖ[x] h => .ok (ᵖ[BitVec.cpop x], h)) fun ᵖ[x] => s!"math.ctpop {x} : i{w}"

theorem ctpop_correct (t : Target) {w : Nat} (ok : 0 < w ∧ w < 2^24)
    (x : BitVec w) (h : Heap) (run) :
    (ctpop (t := t) w ok).eval ᵖ[x] run h = .ok (ᵖ[x.cpop], h) := rfl

end
end MLIR.SSA.Math
