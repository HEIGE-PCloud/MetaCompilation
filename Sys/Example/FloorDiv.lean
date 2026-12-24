import Sys.Syntax
import Sys.Target.MLIR.CLI
import Sys.VCGen

/-! Floor division of two signed 32-bit inputs passed as unsigned bit patterns.
Zero divisors yield zero. The unrepresentable quotient wraps to INT_MIN. -/
open MetaCompilation.Runtime Sys Sys.Target.MLIR

def floorDiv := sys% (x : UInt32, y : UInt32) do
  let a := intCast Int32 x
  let b := intCast Int32 y
  if b == (0 : Int32) then return 0
  if b == (-1 : Int32) then return 0 - x
  let q ← checkedDiv a b
  let r ← checkedRem a b
  if r == (0 : Int32) then return intCast UInt32 q
  if (a ^^^ b) < (0 : Int32) then return intCast UInt32 (q - (1 : Int32))
  return intCast UInt32 q

private theorem correction (a b : BitVec 32) (nz : b ≠ 0#32) :
    BitVec.ofInt 32 (a.toInt.fdiv b.toInt) =
      if a.srem b = 0#32 then a.sdiv b
      else if (a ^^^ b).slt 0#32 then a.sdiv b - 1 else a.sdiv b := by
  have nonzero : b.toInt ≠ 0 := by simpa [← BitVec.toInt_inj] using nz
  have eq : a.srem b = 0#32 ↔ b.toInt ∣ a.toInt := by
    rw [← BitVec.toInt_inj, BitVec.toInt_srem, Int.dvd_iff_tmod_eq_zero, BitVec.toInt_zero]
  simp only [Int.fdiv_eq_tdiv, eq, BitVec.slt_zero_eq_msb, BitVec.msb_xor]
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_ofInt]
  split
  · simp [BitVec.toInt_sdiv]
  cases ha : a.msb <;> cases hb : b.msb
  · simp [BitVec.toInt_nonneg_of_msb_false ha, BitVec.toInt_nonneg_of_msb_false hb, BitVec.toInt_sdiv]
  · have neg := BitVec.toInt_neg_of_msb_true hb
    simp [BitVec.toInt_nonneg_of_msb_false ha, Int.not_le.mpr neg, BitVec.toInt_sub,
      BitVec.toInt_sdiv, Int.bmod_sub_bmod]
  · have neg := BitVec.toInt_neg_of_msb_true ha
    have pos := BitVec.toInt_nonneg_of_msb_false hb
    simp [Int.not_le.mpr neg, pos, Int.sign_eq_one_of_pos (show 0 < b.toInt by omega),
      BitVec.toInt_sub, BitVec.toInt_sdiv, Int.bmod_sub_bmod]
  · have neg := BitVec.toInt_neg_of_msb_true ha
    have neg' := BitVec.toInt_neg_of_msb_true hb
    simp [Int.not_le.mpr neg, Int.not_le.mpr neg', Int.sign_eq_neg_one_of_neg neg', BitVec.toInt_sdiv]

def spec : Contract floorDiv Policy.unrestricted where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    result.toBitVec = BitVec.ofInt 32 ((ρ .here).toBitVec.toInt.fdiv (ρ (.there .here)).toBitVec.toInt) ∧
    after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    unfold floorDiv
    sys_wp
    simp [IntKind.compare, IntKind.signed, IntKind.bits, IntKind.resize, IntOp.eval, IntKind.divResult]
    refine ⟨fun zero => ?_, fun nz => ⟨fun neg => ?_, fun safe => ?_⟩⟩
    · simp [zero]
    · rw [neg, show (4294967295#32).toInt = -1 by decide]
      simp [Int.fdiv_eq_tdiv, Int.tdiv_neg, BitVec.ofInt_neg]
    · rw [correction _ _ nz]
      refine ⟨nz, fun _ => safe, nz, fun _ => safe, ?_⟩
      refine ⟨fun exactDiv => ?_, fun inexact => ⟨fun neg => ?_, fun pos => ?_⟩⟩
      · erw [ite_eq_left exactDiv]
      · erw [ite_eq_right inexact, ite_eq_left neg]
        rfl
      · erw [ite_eq_right inexact, ite_eq_right (Bool.not_eq_true _ |>.mpr pos)]

def main : IO Unit := IO.println (CLI.pair (compile .p64 spec.certify))
