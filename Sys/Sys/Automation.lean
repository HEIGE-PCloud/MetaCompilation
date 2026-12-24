module
public import Sys.Safety
public import Sys.Slice

/-! Proof-producing source tactics. Unsolved bounds and postconditions
stay visible as Lean goals. None of these rules inspects SSA code. -/
open MetaCompilation.Runtime

namespace Sys

@[expose] public section

/-- Advance a prefix scan only when the next prefix occurs in the goal. -/
theorem fold_take_succ {xs : List UInt32} {i : Nat} (f : α → UInt32 → α) (z : α)
    (hi : i < xs.length) :
    (xs.take (i + 1)).foldl f z = f ((xs.take i).foldl f z) xs[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl
scoped grind_pattern fold_take_succ => (xs.take (i + 1)).foldl f z

/- Open this scope to reason about unsigned arithmetic in natural-number specs. -/
namespace WordBounds

theorem word_zero (x : UInt32) : x.toNat = 0 ↔ x = 0 := UInt32.toNat_inj (b := 0)
theorem pred_nat (x : UInt32) (hne : x ≠ 0) : (x - 1).toNat = x.toNat - 1 := by
  have : x.toNat ≠ 0 := mt (word_zero x).mp hne
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega)), UInt32.toNat_one]
scoped grind_pattern word_zero => x.toNat
scoped grind_pattern pred_nat => (x - 1).toNat
theorem pred_lt (n : UInt32) (h : n ≠ 0) : n - 1 < n := by
  rw [UInt32.lt_iff_toNat_lt, pred_nat n h]
  have hn := mt (word_zero n).mp h
  omega

scoped grind_pattern pred_lt => n - 1

theorem half_lt (n : UInt32) (h : n ≠ 0) : n >>> 1 < n ∧ n.toNat >>> 1 < n.toNat := by
  have hn := mt (word_zero n).mp h
  simp [UInt32.lt_iff_toNat_lt, Nat.shiftRight_eq_div_pow]
  omega

scoped grind_pattern half_lt => n >>> 1
scoped grind_pattern half_lt => n.toNat >>> 1
scoped grind_pattern Nat.div_le_self => n / k

theorem mod_word {a : Nat} (h : a < 4294967296) : a % 4294967296 = a :=
  Nat.mod_eq_of_lt h

scoped grind_pattern mod_word => a % 4294967296

theorem checkedRem_lt (a b : UInt32) (pos : 0 < b) :
    a % b < b ∧ (a % b).toNat < b.toNat := by
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_mod]
  exact ⟨Nat.mod_lt _ (UInt32.lt_iff_toNat_lt.mp pos), Nat.mod_lt _ (UInt32.lt_iff_toNat_lt.mp pos)⟩

scoped grind_pattern Nat.mod_lt => x % y
scoped grind_pattern checkedRem_lt => a % b
scoped grind_pattern UInt32.toNat_mod => (a % b).toNat

/-- Division followed by multiplication cannot overflow. -/
theorem remainder_nat (a b : UInt32) :
    (a - a / b * b).toNat = a.toNat % b.toNat := by
  have le := Nat.div_mul_le_self a.toNat b.toNat
  have prod : (a / b * b).toNat = a.toNat / b.toNat * b.toNat := by
    rw [UInt32.toNat_mul, UInt32.toNat_div, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le a.toNat_lt)]
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (prod ▸ le)),
    prod, Nat.mod_eq_sub_div_mul]

theorem remainder_lt (a b : UInt32) (pos : 0 < b) :
    a - a / b * b < b ∧ (a - a / b * b).toNat < b.toNat := by
  rw [UInt32.lt_iff_toNat_lt, remainder_nat]
  exact ⟨Nat.mod_lt _ (UInt32.lt_iff_toNat_lt.mp pos), Nat.mod_lt _ (UInt32.lt_iff_toNat_lt.mp pos)⟩

scoped grind_pattern remainder_nat => (a - a / b * b).toNat
scoped grind_pattern remainder_lt => a - a / b * b
end WordBounds
end

/-- Normalize machine integer guards before asking grind to prove the
side conditions for division, remainder and branches. -/
macro "sys_int" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false})
     [IntKind.compare, IntKind.signed, IntKind.bits, IntKind.divOverflow,
      IntKind.divResult, IntKind.resize, IntOp.eval] at *
   all_goals grind))

/-- Normalize unsigned comparisons, conversions and wrapping arithmetic.
The goal is solved only if the resulting arithmetic follows from the context. -/
macro "sys_bounds" : tactic => `(tactic|
  (first
   | assumption
   | decide
   | (simp (config := {failIfUnchanged := false}) only [UInt32.lt_iff_toNat_lt,
        UInt32.le_iff_toNat_le, UInt32.toNat_ofNat', UInt32.toNat_ofNat,
        UInt32.toNat_add, UInt32.toNat_sub] at *
      omega)))

/-- Consume one initialized slice operation using a list representation.
For loads, expose the index bound if arithmetic cannot discharge it. -/
macro "sys_slice " rep:term : tactic => `(tactic|
  (first
   | refine ⟨_, _, ($rep).length, ?_⟩
   | refine ⟨_, _, ($rep).loadAt _ (by grind), ?_⟩
   | refine ($rep).storeAt_wp _ _ (by grind) ?_
   | (refine ⟨(), ?_⟩; refine ($rep).storeAt_wp _ _ (by grind) ?_)
   | refine ⟨_, _, ($rep).load _ ?_, ?_⟩
   | refine ⟨_, ($rep).load _ ?_⟩
   | refine ⟨_, _, ($rep).load _ ?_⟩
   | refine ⟨_, _, ($rep).length⟩
   | refine ⟨_, ($rep).length⟩
   all_goals try (have len := ($rep).1; sys_bounds)))

/-- After symbolic execution, supply an invariant and split initialization,
preservation and exit. -/
macro "sys_loop " inv:term : tactic => `(tactic|
  (refine ⟨$inv, ?_⟩
   constructor))

/-- Introduce path conditions and solve isolated arithmetic and equality
goals. Calls, invariants and unknown heap contents are left to the caller. -/
macro "sys_auto" : tactic => `(tactic|
  (sys_wp
   repeat' first
     | assumption
     | rfl
     | apply And.intro
     | (intro)
     | sys_bounds
     | (solve | simp_all)))

end Sys
