import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Multiply two signed Q15 samples. Return the scaled product as a 32-bit bit pattern. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def q15 := sys% (x : UInt32, y : UInt32) do
  let a := intCast Int32 (intCast Int16 x)
  let b := intCast Int32 (intCast Int16 y)
  return intCast UInt32 ((a * b) >>> (15 : Int32))

def spec : Contract q15 Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    let x : UInt32 := ρ .here
    let y : UInt32 := ρ (.there .here)
    result = ((x.toUInt16.toInt16.toInt32 * y.toUInt16.toInt16.toInt32) >>> 15).toUInt32 ∧
      after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold q15
    sys_wp
    apply UInt32.toBitVec_inj.mp
    simp [IntKind.resize, IntKind.shift, IntOp.eval, IntKind.signed, IntKind.bits]
    rfl

def main : IO Unit :=
  IO.println (CLI.pair (compile .p64 spec.certify))
