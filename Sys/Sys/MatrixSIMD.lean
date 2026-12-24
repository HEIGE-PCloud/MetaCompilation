module
public import Sys.Matrix

open MetaCompilation.Runtime

namespace Sys.Matrix
open Storage
@[expose] public section

def chunk (f : Nat → UInt32) (t : Nat) : Quad :=
  ⟨f t, f (t+1), f (t+2), f (t+3)⟩

theorem chunk_load {s : Slice} (raw : Raw s h own cells) (f : Nat → UInt32)
    (bound : start + 4 ≤ s.size.toNat)
    (values : ∀ d, d < 4 → cells (start + d) = some (f (t+d)).toBitVec) :
    Quad.load s.size s.base start h = .ok (chunk f t) := by
  unfold Raw at raw
  have zero : cells start = some (f t).toBitVec := values 0 (by decide)
  simp [Quad.load, Heap.lookup, raw, bound, zero, values 1 (by decide),
    values 2 (by decide), values 3 (by decide), chunk, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem Input.row4 {s : Slice} {i k t : UInt32} (rep : Input s h .rows m k.toNat A)
    (hi : i.toNat < m) (endAt : t.toNat + 4 ≤ k.toNat) :
    Quad.load s.size s.base (i * k + t).toNat h = .ok (chunk (A i.toNat) t.toNat) := by
  obtain ⟨extent, _, _, raw, words⟩ := rep
  have last := row_bound hi (show t.toNat + 3 < k.toNat by omega)
  rw [← extent] at last
  have small := s.size.toNat_lt
  rw [row_exact (by simp only [UInt32.size]; omega)]
  apply chunk_load raw _ (by omega)
  intro d hd
  rw [Nat.add_assoc]
  exact words _ _ hi (by omega)

theorem Input.column4 {s : Slice} {j k t : UInt32} (rep : Input s h .columns k.toNat n B)
    (hj : j.toNat < n) (endAt : t.toNat + 4 ≤ k.toNat) :
    Quad.load s.size s.base (j * k + t).toNat h =
      .ok (chunk (fun u => B u j.toNat) t.toNat) := by
  obtain ⟨extent, _, _, raw, words⟩ := rep
  have last := row_bound hj (show t.toNat + 3 < k.toNat by omega)
  rw [Nat.mul_comm k.toNat] at extent
  rw [← extent] at last
  have small := s.size.toNat_lt
  rw [row_exact (by simp only [UInt32.size]; omega)]
  apply chunk_load raw _ (by omega)
  intro d hd
  rw [Nat.add_assoc]
  exact words _ _ (by omega) hj

theorem add_chunk (A B : Data) (i j t : Nat) :
    dot A B i j t +
      ((chunk (A i) t).mul (chunk (fun u => B u j) t)).sum = dot A B i j (t + 4) := by
  simp [dot, Quad.mul, Quad.sum, chunk, UInt32.add_assoc]

def grouped := sys% (a : Slice, b : Slice, k : UInt32, n : UInt32, i : UInt32, j : UInt32) do
  let groups ← checkedDiv k 4
  let partialSum ← fold groups 0 fun g acc => do
    let t := g * 4
    let u := i * k + t
    let v := j * k + t
    let block ← dot4 a u b v
    return acc + block
  let start := groups * 4
  fold (k - start) partialSum fun d acc => do
    let t := start + d
    let x ← get a (i * k + t)
    let y ← get b (j * k + t)
    return acc + x * y

theorem group_index {k : UInt32} (lt : g < k.toNat / 4) :
    (UInt32.ofNat g * 4).toNat = g * 4 ∧ (UInt32.ofNat g * 4).toNat + 4 ≤ k.toNat := by
  have := k.toNat_lt
  rw [UInt32.toNat_mul, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show g < 2^32 by omega)]
  change g * 4 % 2^32 = _ ∧ g * 4 % 2^32 + 4 ≤ _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem tail_range (k : UInt32) :
    (k / 4 * 4).toNat = k.toNat / 4 * 4 ∧ (k - k / 4 * 4).toNat = k.toNat % 4 := by
  have exactStart : (k / 4 * 4).toNat = k.toNat / 4 * 4 := by
    have := k.toNat_lt
    rw [UInt32.toNat_mul, UInt32.toNat_div]
    change k.toNat / 4 * 4 % 2^32 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨exactStart, ?_⟩
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
  omega

theorem tail_index {k : UInt32} (lt : d < k.toNat % 4) :
    (k / 4 * 4 + UInt32.ofNat d).toNat = k.toNat / 4 * 4 + d ∧
    (k / 4 * 4 + UInt32.ofNat d).toNat < k.toNat := by
  have := k.toNat_lt
  rw [UInt32.toNat_add, (tail_range k).1, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (show d < 2^32 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def vectorized : Kernel .columns where
  program := grouped
  correct := by
    rintro A B m p ρ h hist ⟨left, right, hi, hj⟩
    let i := ρ (.there (.there (.there (.there .here))))
    let j := ρ (.there (.there (.there (.there (.there .here)))))
    let k := ρ (.there (.there .here))
    let inv := fun t (x : UInt32) heap events =>
      x = dot A B i.toNat j.toNat t ∧ heap = h ∧ events = hist
    unfold grouped
    sys_wp
    sys_loop (fun g => inv (g * 4))
    · exact ⟨rfl, rfl, rfl⟩
    · rintro g hg _ heap trace ⟨rfl, rfl, rfl⟩
      have lt : g < k.toNat / 4 := by simpa [k, UInt32.toNat_div] using hg
      obtain ⟨eg, endAt⟩ := group_index lt
      have l := left.row4 (i := i) hi endAt
      have r := right.column4 (j := j) hj endAt
      sys_wp
      let t := (UInt32.ofNat g * 4).toNat
      refine ⟨((chunk (A i.toNat) t).mul (chunk (fun u => B u j.toNat) t)).sum, heap, ?_, ?_⟩
      · unfold i at l
        unfold j at r
        simp only [dot4, Args.eval, Env.push, l, r, Bind.bind, Except.bind, Pure.pure, Except.pure]
        rfl
      · unfold t inv
        rw [eg, Nat.succ_mul]
        exact ⟨add_chunk _ _ _ _ _, rfl, rfl⟩
    · rintro _ _ _ ⟨rfl, rfl, rfl⟩
      sys_loop (fun d => inv (k.toNat / 4 * 4 + d))
      · simp [inv, k]
      · rintro d hd _ _ _ ⟨rfl, rfl, rfl⟩
        have lt : d < k.toNat % 4 := by rw [← (tail_range k).2]; exact hd
        obtain ⟨ed, td⟩ := tail_index lt
        sys_wp
        refine ⟨_, _, left.row (i := i) hi td, _, _, right.column (j := j) td hj, ?_⟩
        unfold inv
        rw [ed]
        exact ⟨rfl, rfl, rfl⟩
      · rintro _ _ _ ⟨rfl, rfl, rfl⟩
        have count : k.toNat / 4 * 4 + (k - k / 4 * 4).toNat = k.toNat := by
          rw [(tail_range k).2]; omega
        exact ⟨congrArg (dot A B i.toNat j.toNat) count, rfl, rfl⟩

end
end Sys.Matrix
