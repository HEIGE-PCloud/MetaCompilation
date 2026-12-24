module
public import Sys.Storage

open MetaCompilation.Runtime

namespace Sys.Matrix
open Storage
@[expose] public section

abbrev Data := Nat → Nat → UInt32

def dot (A B : Data) (i j : Nat) : Nat → UInt32
  | 0 => 0
  | t + 1 => dot A B i j t + A i t * B t j

def product (A B : Data) (k : Nat) : Data := fun i j => dot A B i j k

inductive Layout where
  | rows
  | columns

def Layout.offset (layout : Layout) (m n i j : Nat) :=
  match layout with
  | .rows => i * n + j
  | .columns => j * m + i

theorem row_bound {i j m n : Nat} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have step := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at step
  omega

theorem Layout.bound (layout : Layout) (hi : i < m) (hj : j < n) :
    layout.offset m n i j < m * n := by
  cases layout with
  | rows => exact row_bound hi hj
  | columns => rw [Nat.mul_comm m n]; exact row_bound hj hi

theorem row_exact {i j n : UInt32} (small : i.toNat * n.toNat + j.toNat < UInt32.size) :
    (i * n + j).toNat = i.toNat * n.toNat + j.toNat := by
  rw [UInt32.toNat_add, UInt32.toNat_mul, Nat.mod_eq_of_lt (show i.toNat * n.toNat < UInt32.size by omega),
    Nat.mod_eq_of_lt small]

/-- Physical input representation. The dimensions are natural numbers
so exact extents rule out overflow in descriptor arithmetic. -/
structure Input (s : Slice) (h : Heap) (layout : Layout) (m n : Nat) (A : Data) : Prop where
  extent : s.size.toNat = m * n
  contents : ∃ owned f, Raw s h owned f ∧
    ∀ i j, i < m → j < n → f (layout.offset m n i j) = some (A i j).toBitVec

theorem Input.stable {s dst : Slice} (rep : Input s h layout m n A)
    (frame : Storage.Frame dst h h') (ne : dst.base.id ≠ s.base.id) :
    Input s h' layout m n A := by
  obtain ⟨size, owned, f, live, ok⟩ := rep
  exact ⟨size, owned, f, by unfold Raw; rw [frame.other _ ne]; exact live, ok⟩

theorem Input.load {s : Slice} (rep : Input s h layout m n A)
    (hi : i < m) (hj : j < n) {addr : UInt32}
    (eq : addr.toNat = layout.offset m n i j) :
    s.load addr h = .ok ((A i j).toBitVec, h) := by
  obtain ⟨size, _, _, raw, values⟩ := rep
  exact raw.load addr eq (size.symm ▸ layout.bound hi hj) (values i j hi hj)

theorem Input.row {s : Slice} (rep : Input s h .rows m n.toNat A)
    {i j : UInt32} (hi : i.toNat < m) (hj : j.toNat < n.toNat) :
    s.load (i * n + j) h = .ok ((A i.toNat j.toNat).toBitVec, h) := by
  have small := s.size.toNat_lt
  rw [rep.extent] at small
  exact rep.load hi hj (row_exact (Nat.lt_trans (row_bound hi hj) small))

theorem Input.column {s : Slice} (rep : Input s h .columns m.toNat n A)
    {i j : UInt32} (hi : i.toNat < m.toNat) (hj : j.toNat < n) :
    s.load (j * m + i) h = .ok ((A i.toNat j.toNat).toBitVec, h) := by
  have small := s.size.toNat_lt
  rw [rep.extent, Nat.mul_comm] at small
  exact rep.load hi hj (row_exact (Nat.lt_trans (row_bound hj hi) small))

/-- The output can start uninitialized. Only the completed prefix must
already contain the mathematical result. -/
structure Written (s : Slice) (start h : Heap) (own : Bool) (m n : Nat)
    (C : Data) (count : Nat) : Prop where
  extent : s.size.toNat = m * n
  frame : Storage.Frame s start h
  contents : ∃ f, Raw s h own f ∧
    ∀ i j, i < m → j < n → i * n + j < count → f (i * n + j) = some (C i j).toBitVec

theorem Written.initial {s : Slice} (extent : s.size.toNat = m * n)
    (raw : Raw s h own f) : Written s h h own m n C 0 :=
  ⟨extent, .refl _ _, f, raw, fun _ _ _ _ lt => by omega⟩

theorem row_unique {i j u v n : Nat} (hj : j < n) (hv : v < n)
    (eq : u * n + v = i * n + j) : u = i ∧ v = j := by
  rcases Nat.lt_trichotomy u i with lt | rfl | gt
  · have := row_bound lt hv; omega
  · exact ⟨rfl, by omega⟩
  · have := row_bound gt hj; omega

theorem Written.store {s : Slice} {n i j : UInt32}
    (w : Written s start h own m n.toNat C (i.toNat * n.toNat + j.toNat))
    (hi : i.toNat < m) (hj : j.toNat < n.toNat) :
    ∃ after, s.store (i * n + j) (C i.toNat j.toNat) h = .ok ((), after) ∧
      Written s start after own m n.toNat C (i.toNat * n.toNat + (j.toNat + 1)) := by
  obtain ⟨extent, frame, f, raw, values⟩ := w
  have bound := row_bound hi hj
  rw [← extent] at bound
  obtain ⟨_, store, updated, change⟩ := raw.write _ (C i.toNat j.toNat)
    (row_exact (Nat.lt_trans bound s.size.toNat_lt)) bound
  refine ⟨_, store, extent, frame.trans change, _, updated, ?_⟩
  intro u v hu hv lt
  unfold Cells.write
  split
  · rename_i eq
    obtain ⟨rfl, rfl⟩ := row_unique hj hv eq
    rfl
  · exact values u v hu hv (by omega)

theorem Written.finish {s : Slice} (w : Written s start h own m n C (m * n)) :
    Input s h .rows m n C ∧ Storage.Frame s start h ∧ ∃ f, Raw s h own f := by
  obtain ⟨extent, frame, f, raw, values⟩ := w
  exact ⟨⟨extent, own, f, raw, fun i j hi hj => values i j hi hj (row_bound hi hj)⟩,
    frame, f, raw⟩

end
end Sys.Matrix
