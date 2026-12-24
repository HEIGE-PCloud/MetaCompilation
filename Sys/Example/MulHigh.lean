import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Return the upper half of an unsigned 32 × 32 bit product. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def mulHigh := sys% (x : UInt32, y : UInt32) do
  let a := intCast UInt64 x
  let b := intCast UInt64 y
  return intCast UInt32 ((a * b) >>> (32 : UInt64))

def spec : Contract mulHigh Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    let x : UInt32 := ρ .here
    let y : UInt32 := ρ (.there .here)
    result.toNat = (x.toNat * y.toNat) / 2^32 ∧
      after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold mulHigh
    sys_wp
    simp [IntKind.resize, IntKind.shift, IntOp.eval, IntKind.signed, IntKind.bits,
      Nat.shiftRight_eq_div_pow]
    erw [BitVec.toNat_mul]
    simp
    have fits := Nat.mul_lt_mul_of_lt_of_lt (UInt32.toNat_lt (ρ .here))
      (UInt32.toNat_lt (ρ (.there .here)))
    omega

def main : IO Unit :=
  IO.println (CLI.pair (compile .p64 spec.certify))
