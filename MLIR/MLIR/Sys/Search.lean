module
public import MLIR.Sys.Syntax
public import MLIR.Sys.Compile
public import MLIR.Sys.Automation

/-! Binary search over a sorted slice. Each iteration determines one bit
of the lower bound, starting with the highest bit of a UInt32. -/
namespace MLIR.Sys.Search
@[expose] public section

def lowerBound := sys% (s : Slice, key : UInt32) do
  let n ← length s
  fold 32 0 fun i lo => do
    let stride := 1 <<< (31 - i)
    if n - lo < stride then
      return lo
    else
      let candidate := lo + stride
      let x ← get s (candidate - 1)
      if x < key then return candidate else return lo

/-- Return the first matching index, or the length if the key is absent. -/
def search := sys% (s : Slice, key : UInt32) do
  let i ← call lowerBound s key
  let n ← length s
  if i < n then
    let x ← get s i
    if x == key then return i else return n
  else return n

abbrev Sorted (xs : List UInt32) := xs.Pairwise (· ≤ ·)

/-- Index of the first word greater than or equal to the key. -/
def rank (key : UInt32) : List UInt32 → Nat
  | [] => 0
  | x :: xs => if x < key then rank key xs + 1 else 0

theorem rank_le (key : UInt32) (xs : List UInt32) : rank key xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [rank, List.length_cons]; split <;> omega

theorem below {xs : List UInt32} (sorted : Sorted xs) (key : UInt32)
    (j : Nat) (hj : j < xs.length) : xs[j] < key ↔ j < rank key xs := by
  induction xs generalizing j with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp sorted
    rw [rank]
    cases j with
    | zero => split <;> simp_all
    | succ j =>
      rw [List.getElem_cons_succ]
      split
      · exact (ih tail j (by simpa using hj)).trans (Nat.succ_lt_succ_iff.symm)
      · rename_i ge
        have jlt : j < xs.length := by simpa using hj
        have notLess : ¬ xs[j] < key :=
          fun h => ge (UInt32.lt_of_le_of_lt (le _ (List.getElem_mem jlt)) h)
        simp [notLess]

def Window (k i : Nat) (lo : UInt32) : Prop :=
  lo.toNat ≤ k ∧ k < lo.toNat + 2^(32-i)

def stride (i : Nat) : UInt32 := 1 <<< (31 - UInt32.ofNat i)

theorem stride_value {i : Nat} (hi : i < 32) : (stride i).toNat = 2^(31-i) := by
  have exactI : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt (by unfold UInt32.size; omega)
  have le : UInt32.ofNat i ≤ 31 := UInt32.le_iff_toNat_le.mpr (by rw [exactI]; change i ≤ 31; omega)
  rw [stride, UInt32.toNat_shiftLeft, UInt32.toNat_sub_of_le _ _ le, exactI]
  change (1 <<< ((31 - i) % 32)) % 2^32 = _
  rw [Nat.mod_eq_of_lt (show 31 - i < 32 by omega), Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem window_step {i k : Nat} {lo : UInt32} (hi : i < 32) (win : Window k i lo) :
    k < lo.toNat + 2 * (stride i).toNat ∧
    (stride i).toNat = 2^(32 - (i + 1)) := by
  rw [stride_value hi, show 32 - (i+1) = 31 - i by omega]
  have bound := win.2
  rw [show 32 - i = (31 - i) + 1 by omega, Nat.pow_succ] at bound
  omega

def valid (ρ : Env [.slice, .u32]) (h : Heap) (_ : History) :=
  ∃ xs, (ρ .here).Models h xs ∧ Sorted xs

def lowerSpec : Contract lowerBound Policy.unrestricted where
  pre := valid
  post := fun ρ h hist result h' hist' =>
    h' = h ∧ hist' = hist ∧ ∀ xs, (ρ .here).Models h xs →
      result.toNat = rank (ρ (.there .here)) xs
  correct := by
    rintro ρ h hist ⟨xs, rep, sorted⟩
    let key := ρ (.there .here)
    have bound := rank_le key xs
    have len := rep.1
    have small := (ρ .here).size.toNat_lt
    unfold lowerBound
    sys_wp
    sys_slice rep
    sys_loop (fun i lo heap events =>
      heap = h ∧ events = hist ∧ Window (rank key xs) i lo)
    · refine ⟨rfl, rfl, ?_⟩
      change 0 ≤ rank key xs ∧ rank key xs < 0 + 2^32
      omega
    · rintro i hi lo _ _ ⟨rfl, rfl, win⟩
      change i < 32 at hi
      obtain ⟨twice, half⟩ := window_step hi win
      have low := win.1
      sys_wp
      have le : lo ≤ (ρ .here).size := UInt32.le_iff_toNat_le.mpr (by omega)
      have diff := UInt32.toNat_sub_of_le _ _ le
      constructor
      · intro skip
        have past := UInt32.lt_iff_toNat_lt.mp skip
        change ((ρ .here).size - lo).toNat < (stride i).toNat at past
        exact ⟨low, by omega⟩
      · intro probe
        have fits := UInt32.le_iff_toNat_le.mp probe
        change (stride i).toNat ≤ ((ρ .here).size - lo).toNat at fits
        have pos : 0 < (stride i).toNat := half.symm ▸ Nat.two_pow_pos _
        have add : (lo + stride i).toNat = lo.toNat + (stride i).toNat := by
          rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have one : (1 : UInt32).toNat = 1 := rfl
        have sub := UInt32.toNat_sub_of_le (lo + stride i) 1
          (UInt32.le_iff_toNat_le.mpr (by omega))
        have idx : (lo + stride i - 1).toNat < xs.length := by omega
        have test := below sorted key _ idx
        refine ⟨_, _, rep.load _ idx, ?_, ?_⟩
        · intro less
          have := test.mp less
          exact ⟨rfl, show Window (rank key xs) (i+1) (lo + stride i) from
            ⟨by omega, by omega⟩⟩
        · intro ge
          have := mt test.mpr (UInt32.not_lt.mpr ge)
          exact ⟨rfl, low, by omega⟩
    · rintro lo _ _ ⟨rfl, rfl, win⟩
      refine ⟨rfl, rfl, ?_⟩
      intro ys rep'
      rw [← rep.unique rep']
      change lo.toNat ≤ rank key xs ∧ rank key xs < lo.toNat + 1 at win
      change lo.toNat = rank key xs
      omega

theorem rank_hit {xs : List UInt32} (sorted : Sorted xs) (key : UInt32) (mem : key ∈ xs) :
    ∃ hi : rank key xs < xs.length, xs[rank key xs] = key := by
  obtain ⟨j, hj, value⟩ := List.mem_iff_getElem.mp mem
  have le : rank key xs ≤ j := by
    apply Nat.le_of_not_lt
    intro lt
    have less := (below sorted key j hj).mpr lt
    rw [value] at less
    exact UInt32.lt_irrefl _ less
  have hr := Nat.lt_of_le_of_lt le hj
  refine ⟨hr, UInt32.le_antisymm ?_ ?_⟩
  · cases Nat.eq_or_lt_of_le le with
    | inl eq => subst j; exact UInt32.le_of_eq value
    | inr lt =>
      have rel := (List.pairwise_iff_getElem.mp sorted) _ _ hr hj lt
      rwa [value] at rel
  · exact UInt32.not_lt.mp (mt (below sorted key _ hr).mp (Nat.lt_irrefl _))

/-- A hit is the first occurrence. The length sentinel certifies absence. -/
def Answer (xs : List UInt32) (key : UInt32) (i : Nat) : Prop :=
  (∃ hi : i < xs.length, xs[i] = key ∧ ∀ j, (hj : j < i) → xs[j]'(Nat.lt_trans hj hi) < key) ∨
  (i = xs.length ∧ key ∉ xs)

def spec : Contract search Policy.unrestricted where
  pre := valid
  post := fun ρ h hist result h' hist' =>
    h' = h ∧ hist' = hist ∧ ∀ xs, (ρ .here).Models h xs →
      Answer xs (ρ (.there .here)) result.toNat
  correct := by
    intro ρ h hist pre
    unfold search
    sys_wp
    apply lowerSpec.use
    · exact pre
    rintro i _ _ ⟨rfl, rfl, result⟩
    obtain ⟨xs, rep, sorted⟩ := pre
    have rankEq : i.toNat = rank (ρ (.there .here)) xs := result xs rep
    refine ⟨_, _, rep.length, ?_, ?_⟩
    · intro inside
      have hi : i.toNat < xs.length := by rw [← rep.1]; exact inside
      refine ⟨_, _, rep.load _ hi, ?_, ?_⟩
      · intro hit
        refine ⟨rfl, rfl, ?_⟩
        intro ys rep'
        rw [← rep.unique rep']
        left
        refine ⟨hi, hit, ?_⟩
        intro j hj
        exact (below sorted _ j _).mpr (rankEq ▸ hj)
      · intro miss
        refine ⟨rfl, rfl, ?_⟩
        intro ys rep'
        rw [← rep.unique rep']
        right
        refine ⟨rep.1, ?_⟩
        intro mem
        obtain ⟨hr, hit⟩ := rank_hit sorted _ mem
        simp only [← rankEq] at hit
        exact miss hit
    · intro outside
      refine ⟨rfl, rfl, ?_⟩
      intro ys rep'
      rw [← rep.unique rep']
      right
      refine ⟨rep.1, ?_⟩
      intro mem
      obtain ⟨hr, _⟩ := rank_hit sorted _ mem
      rw [← rankEq, ← rep.1] at hr
      exact Nat.not_lt.mpr (UInt32.le_iff_toNat_le.mp outside) hr

end
end MLIR.Sys.Search
