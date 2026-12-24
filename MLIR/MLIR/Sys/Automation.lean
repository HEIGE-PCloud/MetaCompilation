module
public import MLIR.Sys.Safety
public import MLIR.Sys.Slice

/-! Proof-producing source tactics. Unsolved bounds and postconditions
stay visible as Lean goals. None of these rules inspects SSA code. -/
namespace MLIR.Sys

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
scoped grind_pattern Nat.div_le_self => n / k

theorem mod_word {a : Nat} (h : a < 4294967296) : a % 4294967296 = a :=
  Nat.mod_eq_of_lt h

scoped grind_pattern mod_word => a % 4294967296
end WordBounds
end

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

end MLIR.Sys
