module

public import Sys.Separation

/-! Points-to rules over the same atomic operations used in Sys programs.
A shared read requires initialization. An exclusive write can initialize
a previously unwritten location. -/
open MetaCompilation.Runtime

namespace Sys.Sep
@[expose] public section

inductive Access where
  | shared | exclusive

def Access.permission (mode : Access) (r : Location → Prop) : Permission :=
  match mode with
  | .shared => .shared r
  | .exclusive => .exclusive r

theorem Access.read (mode : Access) (r : Location → Prop) :
    (mode.permission r).read = r := by cases mode <;> rfl

def point (mode : Access) (s : Slice) (i : UInt32) (owned : Bool) (value : Option Word) : Assertion :=
  Assertion.slots (mode.permission (· = ⟨s.base, i.toNat⟩)) (fun _ => ⟨s.size, owned, value⟩)

variable {s : Slice} {i : UInt32} {h : Heap} {owned : Bool} {old : Option Word}

theorem point_iff : (point mode s i owned old).holds h ↔
    observe h ⟨s.base, i.toNat⟩ = some ⟨s.size, owned, old⟩ := by
  simp [point, Assertion.slots, Access.read]

theorem point_live (ok : (point mode s i owned old).holds h) :
    ∃ b, h[s.base.id]?.join = some b ∧ b.size = s.size ∧ b.owned = owned ∧
      i.toNat < s.size.toNat ∧ b.cell i.toNat = old := by
  rw [point_iff] at ok
  cases found : h[s.base.id]?.join with
  | none => simp [observe, found] at ok
  | some b =>
    simp only [observe, found, Bind.bind, Option.bind] at ok
    split at ok
    · rename_i bound
      simp only [Option.some.injEq, Slot.mk.injEq] at ok
      exact ⟨b, rfl, ok.1, ok.2.1, ok.1 ▸ bound, ok.2.2⟩
    · contradiction

theorem load_point (pre : (point mode s i owned (some x)).holds h) :
    s.load i h = .ok (x, h) := by
  obtain ⟨b, found, size, _, bound, value⟩ := point_live pre
  simp [Slice.load, Heap.load, Heap.lookup, found, size, Bind.bind, Except.bind,
    Slice.index_exact, bound, value]

theorem read_rule (mode : Access) (s : Slice) (i : UInt32) (owned : Bool)
    (x : Word) (p : Policy) (hist : History) :
    Rule (atomic (s.load i)) p (point mode s i owned (some x))
      (fun y events => (point mode s i owned (some x)).sep
        (.pure (y = x ∧ events = hist))) hist := by
  intro h pre
  have e := load_point pre
  apply triple_atomic e
  refine ⟨⟨?_, pre, rfl, rfl⟩, Preserves.refl _ _⟩
  simp [Assertion.pure, Permission.Compatible, Permission.empty, Permission.shared]

/-- Replacing a slot leaves every other word alone, including those in
the same allocation. The allocation's ownership bit stays unchanged. -/
theorem store_preserves (step : s.store i x h = .ok ((), h')) :
    Preserves (.exclusive (· = ⟨s.base, i.toNat⟩)) h h' := by
  cases found : h[s.base.id]?.join with
  | none => simp [Slice.store, Heap.store, Heap.lookup, found, Bind.bind, Except.bind] at step
  | some b =>
    have live : s.base.id < h.size := by
      apply Decidable.byContradiction
      intro dead
      simp [Array.getElem?_eq_none (Nat.le_of_not_lt dead)] at found
    simp only [Slice.store, Heap.store, Heap.lookup, found, Bind.bind, Except.bind,
      Slice.index_exact] at step
    by_cases size : b.size = s.size
    · rw [ite_eq_left size] at step
      simp only at step
      split at step
      · cases step
        rintro ⟨⟨id⟩, j⟩ off _
        by_cases same : s.base.id = id
        · subst id
          have ne : j ≠ i.toNat := by
            intro eq
            subst j
            exact off rfl
          simp only [observe, Array.getElem?_setIfInBounds_self, ite_eq_left live, found]
          simp [ne]
        · simp only [observe, Array.getElem?_setIfInBounds_ne same]
      · contradiction
    · simp [size] at step

theorem store_point (pre : (point .exclusive s i owned old).holds h) (x : UInt32) :
    ∃ h', s.store i x h = .ok ((), h') ∧
      (point .exclusive s i owned (some x.toBitVec)).holds h' := by
  obtain ⟨b, found, size, ownership, bound, _⟩ := point_live pre
  have live : s.base.id < h.size := by
    apply Decidable.byContradiction
    intro dead
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt dead)] at found
  let updated := {b with cell := fun j => if j = i.toNat then some x.toBitVec else b.cell j}
  have e : s.store i x h = .ok ((), h.setIfInBounds s.base.id (some updated)) := by
    simp [Slice.store, Heap.store, Heap.lookup, found, size, Bind.bind, Except.bind,
      Slice.index_exact, bound, updated]
  refine ⟨_, e, point_iff.mpr ?_⟩
  simp [observe, live, updated, size, ownership, bound]

theorem write_rule (s : Slice) (i x : UInt32) (owned : Bool) (old : Option Word)
    (p : Policy) (hist : History) :
    Rule (atomic (s.store i x)) p (point .exclusive s i owned old)
      (fun _ _ => point .exclusive s i owned (some x.toBitVec)) hist := by
  intro h pre
  obtain ⟨h', e, post⟩ := store_point pre x
  exact triple_atomic e ⟨post, store_preserves e⟩

end
end Sys.Sep
