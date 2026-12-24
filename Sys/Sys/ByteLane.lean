module
public import MetaCompilation.Runtime.ByteMemory

open MetaCompilation.Runtime

namespace Sys.ByteLane
@[expose] public section

def position (order : Endian) (i : Nat) :=
  match order with
  | .little => i
  | .big => 3 - i

def shift (order : Endian) (i : UInt32) : UInt32 :=
  match order with
  | .little => (i &&& 3) * 8
  | .big => 24 - (i &&& 3) * 8

def read (word count : UInt32) := (word >>> count) &&& 255

def patch (word count value : UInt32) :=
  (word &&& ((255 <<< count) ^^^ 4294967295)) ||| ((value &&& 255) <<< count)

theorem index (i : UInt32) : (i >>> 2).toNat = i.toNat / 4 := by
  rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem shift_exact (order : Endian) (i : UInt32) :
    ((shift order i).toBitVec % 32).toNat = 8 * position order (i.toNat % 4) := by
  have lo : (i &&& 3).toNat = i.toNat % 4 := by
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have count : ((i &&& 3) * 8).toNat = i.toNat % 4 * 8 := by
    rw [UInt32.toNat_mul, lo]
    change i.toNat % 4 * 8 % 2^32 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_umod, UInt32.toNat_toBitVec]
  change _ % 32 = _
  cases order <;> simp only [shift, position]
  · rw [count]; omega
  · have le : (i &&& 3) * 8 ≤ 24 :=
      UInt32.le_iff_toNat_le.mpr (show _ ≤ 24 by omega)
    rw [UInt32.toNat_sub_of_le _ _ le, count]
    change (24 - _) % 32 = _
    omega

theorem mask (i : Nat) : (255 : UInt32).toBitVec.getLsbD i = decide (i < 8) := by
  change ((BitVec.allOnes 8).setWidth 32).getLsbD i = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < 8
  · simp [h, show i < 32 by omega]
  · simp [h]

theorem read_eq (order : Endian) (word i : UInt32) :
    (read word (shift order i)).toBitVec =
      (word.toBitVec.extractLsb' (8 * position order (i.toNat % 4)) 8).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [read, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.getLsbD_and, mask, BitVec.getLsbD_ushiftRight, shift_exact,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Bool.and_comm]

theorem patch_eq (order : Endian) (word i value : UInt32) (j : Nat) (hj : j < 4) :
    order.byte (patch word (shift order i) value).toBitVec j =
      if j = i.toNat % 4 then .value (value.toBitVec.extractLsb' 0 8)
      else order.byte word.toBitVec j := by
  have full : (4294967295 : UInt32).toBitVec = BitVec.allOnes 32 := rfl
  have small : position order j < 4 := by cases order <;> simp [position] <;> omega
  change ByteVal.value (BitVec.extractLsb' (8 * position order j) 8 _) =
    if _ then _ else ByteVal.value (word.toBitVec.extractLsb' (8 * position order j) 8)
  split <;> apply congrArg ByteVal.value <;> apply BitVec.eq_of_getLsbD_eq <;> intro b hb
  all_goals
    have lt : 8 * position order j + b < 32 := by omega
    simp only [patch, BitVec.getLsbD_extractLsb', UInt32.toBitVec_and, UInt32.toBitVec_or,
      UInt32.toBitVec_xor, UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', shift_exact,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      mask, full, BitVec.getLsbD_allOnes, hb, lt, decide_true, Bool.true_and]
  · subst j
    simp [hb, Nat.not_lt.mpr (Nat.le_add_right _ b)]
  · rename_i ne
    have diff : position order j ≠ position order (i.toNat % 4) := by
      cases order <;> simp [position] <;> omega
    by_cases before : 8 * position order j + b < 8 * position order (i.toNat % 4)
    · simp [before]
    · have after : ¬8 * position order j + b - 8 * position order (i.toNat % 4) < 8 := by omega
      simp [after]

end
end Sys.ByteLane
