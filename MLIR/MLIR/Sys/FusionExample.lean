module
public import MLIR.Sys.Fusion
public import MLIR.Sys.Syntax

namespace MLIR.Sys.Moments
open Reduction
@[expose] public section

def run := sys% (n : UInt32) do
  let moments ← do
    let a ← fold n 0 fun i acc => do return acc + i
    let b ← fold n 0 fun i acc => do return acc + i * i
    return (a, b)
  return fst moments * 31 + snd moments

def first : Reduction [.u32] .u32 :=
  ⟨.const 0, .add (.var (.there .here)) (.var .here)⟩

def second : Reduction [.u32] .u32 :=
  ⟨.const 0, .add (.var (.there .here)) (.mul (.var .here) (.var .here))⟩

def model (n : UInt32) : UInt32 :=
  let a := iterate (fun i x => x + UInt32.ofNat i) n.toNat 0 0
  let b := iterate (fun i x => x + UInt32.ofNat i * UInt32.ofNat i) n.toNat 0 0
  a * 31 + b

def spec : Contract run Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    result = model (ρ .here) ∧ after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    simp only [run, Program.denote, Expr.eval, pure_fold, pure_bind]
    exact triple_pure ⟨rfl, rfl, rfl⟩

def compiled (t : SSA.Target) :=
  compileReplacement t spec.certify ((fuse (.var .here) first second).bind _)

end
end MLIR.Sys.Moments
