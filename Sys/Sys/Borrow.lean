module

public import Sys.PointsTo

/-! Noncontiguous views of a word slice. A view names positions with
unbounded arithmetic. The access proof justifies the word computation. -/
open MetaCompilation.Runtime

namespace Sys.Sep
@[expose] public section

structure View where
  slice : Slice
  start : UInt32
  stride : UInt32
  count : UInt32

namespace View

def pos (v : View) (i : Nat) := v.start.toNat + i * v.stride.toNat
def loc (v : View) (i : Nat) : Location := ⟨v.slice.base, v.pos i⟩
def contains (v : View) (l : Location) := ∃ i, i < v.count.toNat ∧ v.loc i = l

def Disjoint (v w : View) : Prop :=
  ∀ i, i < v.count.toNat → ∀ j, j < w.count.toNat → v.loc i ≠ w.loc j

theorem disjoint_iff : Disjoint v w ↔
    (Permission.exclusive v.contains).Compatible (.exclusive w.contains) := by
  rw [Permission.exclusive_iff]
  constructor
  · rintro d _ ⟨i, hi, rfl⟩ ⟨j, hj, eq⟩
    exact d i hi j hj eq.symm
  · intro sep i hi j hj eq
    exact sep _ ⟨i, hi, eq⟩ ⟨j, hj, rfl⟩

theorem Disjoint.symm (ok : Disjoint v w) : Disjoint w v :=
  disjoint_iff.mpr (disjoint_iff.mp ok).symm

theorem pos_lt {v : View} (positive : 0 < v.stride.toNat) (lt : i < j) :
    v.pos i < v.pos j := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt positive) _

theorem loc_inj {v : View} (positive : 0 < v.stride.toNat) (eq : v.loc i = v.loc j) : i = j := by
  have same : v.pos i = v.pos j := congrArg Location.index eq
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (Nat.ne_of_lt (pos_lt positive lt) same)
  · exact eq
  · exact False.elim (Nat.ne_of_lt (pos_lt positive gt) same.symm)

/-- A fast sufficient condition for disjointness. The interval includes
holes, so a proof about the actual positions can accept more cases. -/
def limit (v : View) : Nat := v.pos (v.count.toNat - 1) + 1

theorem interval (v w : View)
    (apart : v.slice.base ≠ w.slice.base ∨ v.count = 0 ∨ w.count = 0 ∨
      v.limit ≤ w.start.toNat ∨ w.limit ≤ v.start.toNat) : v.Disjoint w := by
  intro i hi j hj eq
  have same : v.slice.base = w.slice.base := congrArg Location.base eq
  have samePos : v.pos i = w.pos j := congrArg Location.index eq
  have right (a : View) (k : Nat) (hk : k < a.count.toNat) : a.pos k < a.limit :=
    Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have left (a : View) (k : Nat) : a.start.toNat ≤ a.pos k := Nat.le_add_right _ _
  have := right v i hi
  have := right w j hj
  have := left v i
  have := left w j
  rcases apart with ne | e | e | lt | gt
  · contradiction
  · simp [e] at hi
  · simp [e] at hj
  · omega
  · omega

/-- Exclusive view of the logical words. The ownership bit is the
allocation's deallocation status, independent of the view's access mode. -/
def cells (v : View) (owned : Bool) (values : Nat → UInt32) : Assertion where
  perm := .exclusive v.contains
  holds h := 0 < v.stride.toNat ∧ ∀ i, i < v.count.toNat →
    observe h (v.loc i) = some ⟨v.slice.size, owned, some (values i).toBitVec⟩
  live ok _ read := by
    obtain ⟨i, hi, rfl⟩ := read
    rw [ok.2 i hi]
    rfl
  stable ok same := ⟨ok.1, fun i hi => (same _ ⟨i, hi, rfl⟩).symm.trans (ok.2 i hi)⟩

theorem borrow (apart : Disjoint v w) (left : (v.cells a xs).holds h)
    (right : (w.cells b ys).holds h) :
    ((v.cells a xs).sep (w.cells b ys)).holds h :=
  ⟨disjoint_iff.mp apart, left, right⟩

def evens (s : Slice) : View := ⟨s, 0, 2, s.size - s.size / 2⟩
def odds (s : Slice) : View := ⟨s, 1, 2, s.size / 2⟩

/-- No interval approximation is needed for this manually supplied proof. -/
theorem parity (s : Slice) : (evens s).Disjoint (odds s) := by
  intro i _ j _ same
  have eq := congrArg Location.index same
  change 0 + i * 2 = 1 + j * 2 at eq
  omega

theorem even_count (s : Slice) : (evens s).count.toNat = s.size.toNat - s.size.toNat / 2 := by
  have div : (s.size / 2).toNat = s.size.toNat / 2 := by rw [UInt32.toNat_div]; rfl
  have le : s.size / 2 ≤ s.size := UInt32.le_iff_toNat_le.mpr (by omega)
  exact (UInt32.toNat_sub_of_le _ _ le).trans (by rw [div])

theorem odd_count (s : Slice) : (odds s).count.toNat = s.size.toNat / 2 := by
  change (s.size / 2).toNat = _
  rw [UInt32.toNat_div]; rfl

theorem cover (s : Slice) (l : Location) :
    (evens s).contains l ∨ (odds s).contains l ↔
      l.base = s.base ∧ l.index < s.size.toNat := by
  rcases l with ⟨r, j⟩
  simp only [contains, even_count, odd_count, loc, Location.mk.injEq]
  change (∃ i, i < s.size.toNat - s.size.toNat / 2 ∧ s.base = r ∧ 0 + i * 2 = j) ∨
    (∃ i, i < s.size.toNat / 2 ∧ s.base = r ∧ 1 + i * 2 = j) ↔ r = s.base ∧ j < s.size.toNat
  constructor
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) <;> exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, hj⟩
    by_cases even : j % 2 = 0
    · exact .inl ⟨j / 2, by omega, rfl, by omega⟩
    · exact .inr ⟨j / 2, by omega, rfl, by omega⟩

end View

/-- Borrow checking produces an ordinary disjointness proof. A caller may
supply any other proof of the same proposition. -/
macro "sys_borrow" : tactic => `(tactic|
  (apply View.interval
   first | decide | simp [View.limit, View.pos] <;> omega))

end
end Sys.Sep
