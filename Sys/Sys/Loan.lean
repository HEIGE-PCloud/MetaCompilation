module
public import Sys.Ownership

/-! Non-lexical loans over word ranges. A shared loan freezes writes in
the borrowed range. An exclusive loan temporarily removes reads as well.
The lender retains access outside the range. -/
open MetaCompilation.Runtime

namespace Sys.Loan
open Sys.Sep
@[expose] public section

structure Claim where
  base : Ref
  start : Nat
  count : Nat
  writable : Bool
  deriving Repr, DecidableEq

namespace Claim

def ofWindow (w : Window) (writable : Bool) : Claim :=
  ⟨w.source.base, w.start, w.count.toNat, writable⟩

def contains (c : Claim) (l : Location) : Prop :=
  l.base = c.base ∧ c.start ≤ l.index ∧ l.index < c.start + c.count

def perm (c : Claim) : Permission where
  read := c.contains
  write l := c.writable = true ∧ c.contains l
  readable _ w := w.2

def Apart (a b : Claim) : Prop :=
  a.base ≠ b.base ∨ a.count = 0 ∨ b.count = 0 ∨
  a.start + a.count ≤ b.start ∨ b.start + b.count ≤ a.start

def Compatible (a b : Claim) : Prop :=
  (a.writable = false ∧ b.writable = false) ∨ a.Apart b

instance (a b : Claim) : Decidable (a.Compatible b) := by
  unfold Compatible Apart
  infer_instance

variable {a b c : Claim}

theorem apart_iff : a.Apart b ↔ ∀ l, a.contains l → ¬ b.contains l := by
  constructor
  · rintro apart l ⟨ha, alo, ahi⟩ ⟨hb, blo, bhi⟩
    rcases apart with ne | z | z | lt | lt
    · exact ne (ha.symm.trans hb)
    all_goals omega
  · intro sep
    by_cases same : a.base = b.base
    · by_cases disjoint : a.Apart b
      · exact disjoint
      exfalso
      unfold Apart at disjoint
      apply sep ⟨a.base, max a.start b.start⟩
      · exact ⟨rfl, Nat.le_max_left .., by simp; omega⟩
      · exact ⟨same, Nat.le_max_right .., by simp; omega⟩
    · exact Or.inl same

theorem compatible_iff : a.Compatible b ↔ a.perm.Compatible b.perm := by
  rw [Compatible, apart_iff]
  simp only [Permission.Compatible, perm]
  cases ha : a.writable <;> cases hb : b.writable <;> simp <;> grind

/-- A child cannot extend its parent or upgrade shared access. -/
def Within (child parent : Claim) : Prop :=
  child.base = parent.base ∧ parent.start ≤ child.start ∧
  child.start + child.count ≤ parent.start + parent.count ∧
  (child.writable = true → parent.writable = true)

theorem cut_within (w : Window) (i n : UInt32) (bound : i.toNat + n.toNat ≤ w.count.toNat)
    (shared m : Bool) :
    (ofWindow (w.cut i n bound) (if shared then false else m)).Within (ofWindow w m) := by
  simp only [Within, ofWindow, Window.cut]
  exact ⟨trivial, by omega, by omega, by cases shared <;> simp⟩

theorem Within.trans (ab : a.Within b) (bc : b.Within c) : a.Within c :=
  ⟨ab.1.trans bc.1, Nat.le_trans bc.2.1 ab.2.1,
    Nat.le_trans ab.2.2.1 bc.2.2.1, fun w => bc.2.2.2 (ab.2.2.2 w)⟩

theorem Within.subset (ok : a.Within b) (mem : a.contains l) : b.contains l :=
  ⟨mem.1.trans ok.1, Nat.le_trans ok.2.1 mem.2.1, Nat.lt_of_lt_of_le mem.2.2 ok.2.2.1⟩

def retained (parent child : Claim) : Permission where
  read l := parent.contains l ∧ ¬ child.perm.write l
  write l := parent.perm.write l ∧ ¬ child.contains l
  readable _ w := ⟨w.1.2, fun loan => w.2 loan.2⟩

theorem suspend (parent child : Claim) : (parent.retained child).Compatible child.perm :=
  ⟨fun _ w => w.2, fun _ w r => r.2 w⟩

/-- Reassemble the current slot values after the borrower finishes.
Exclusive writes may have changed the values. A shared borrower must
return its permission before the original write permission is restored. -/
theorem restore (ok : a.Within b) (values : Location → Slot) (h : Heap) :
    ((Assertion.slots (b.retained a) values).sep (Assertion.slots a.perm values)).holds h ↔
      (Assertion.slots b.perm values).holds h := by
  rw [← Assertion.split _ _ (suspend b a)]
  constructor
  · intro all l read
    by_cases mem : a.contains l
    · exact all l (.inr mem)
    · exact all l (.inl ⟨read, fun w => mem w.2⟩)
  · intro all l read
    exact all l (read.elim (fun kept => kept.1) ok.subset)

theorem no_release (w : Window) (m : Bool) (nonempty : 0 < w.count.toNat)
    (values : Location → Slot) :
    ¬ (Resource.whole w.source).Compatible
      (Resource.borrow (Assertion.slots (ofWindow w m).perm values)) := by
  intro ok
  have := w.within
  exact (Resource.compatible_whole.mp ok).1 ⟨w.source.base, w.start⟩
    ⟨rfl, Nat.le_refl _, by change w.start < w.start + w.count.toNat; omega⟩
    ⟨rfl, by change w.start < w.source.size.toNat; omega⟩

end Claim
end
end Sys.Loan
