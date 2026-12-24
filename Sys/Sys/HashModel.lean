module
public import Sys.Syntax

/-! A two-way set associative word map. Capacity is fixed by the caller.
Updating an existing key always succeeds. Inserting into a full bucket
reports failure without evicting another binding. -/
open MetaCompilation.Runtime

namespace Sys.Hash
@[expose] public section

inductive Bucket where
  | empty
  | one (key value : UInt32)
  | two (first x second y : UInt32)
  deriving Representation

namespace Bucket

def Good : Bucket → Prop
  | .two k _ l _ => k ≠ l
  | _ => True

def lookup (b : Bucket) (key : UInt32) : Option UInt32 :=
  match b with
  | .empty => none
  | .one k x => if key = k then some x else none
  | .two k x l y => if key = k then some x else if key = l then some y else none

def put (b : Bucket) (key value : UInt32) : Option Bucket :=
  match b with
  | .empty => some (.one key value)
  | .one k x =>
    if key = k then some (.one k value) else some (.two k x key value)
  | .two k x l y =>
    if key = k then some (.two k value l y)
    else if key = l then some (.two k x l value)
    else none

def erase (b : Bucket) (key : UInt32) : Bucket :=
  match b with
  | .empty => .empty
  | .one k x => if key = k then .empty else .one k x
  | .two k x l y =>
    if key = k then .one l y else if key = l then .one k x else b

theorem put_ok {b c : Bucket} (good : b.Good) (hit : b.put k v = some c) :
    c.Good ∧ ∀ j, c.lookup j = if j = k then some v else b.lookup j := by
  cases b <;> simp [put, Good] at good hit <;> (try split at hit) <;> (try split at hit) <;> cases hit <;>
    simp [Good, lookup] <;> grind

theorem put_full {b : Bucket} (miss : b.put k v = none) :
    ∃ a x d y, b = .two a x d y ∧ k ≠ a ∧ k ≠ d := by
  cases b with
  | empty | one => simp [put] at miss <;> grind
  | two a x d y => exact ⟨a, x, d, y, rfl, by unfold put at miss; grind⟩

theorem erase_ok {b : Bucket} (good : b.Good) (k : UInt32) :
    (b.erase k).Good ∧ ∀ j, (b.erase k).lookup j = if j = k then none else b.lookup j := by
  cases b <;> simp [erase, Good] at good ⊢ <;> (try split) <;> (try split) <;>
    simp [lookup] <;> grind

end Bucket

def mix (k : UInt32) : UInt32 := k * 2654435761

def index (count key : UInt32) : Nat := (mix key).toNat % count.toNat

abbrev Rows := Nat → Bucket
abbrev Map := UInt32 → Option UInt32

def lookup (rows : Rows) (count : UInt32) : Map := fun k => (rows (index count k)).lookup k

def set (rows : Rows) (i : Nat) (b : Bucket) : Rows := fun j => if j = i then b else rows j

theorem lookup_set {rows : Rows} {count key : UInt32} {b : Bucket}
    (update : ∀ j, b.lookup j = if j = key then result else (rows (index count key)).lookup j) :
    lookup (set rows (index count key) b) count =
      fun j => if j = key then result else lookup rows count j := by
  funext j
  by_cases same : index count j = index count key
  · simp [lookup, set, same, update]
  · have ne : j ≠ key := by rintro rfl; contradiction
    simp [lookup, set, ne, same]

theorem mod_exact (x n : UInt32) :
    (x - x / n * n).toNat = x.toNat % n.toNat := by
  have bound := Nat.div_mul_le_self x.toNat n.toNat
  have eq : (x / n * n).toNat = x.toNat / n.toNat * n.toNat := by
    rw [UInt32.toNat_mul, UInt32.toNat_div, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound x.toNat_lt)]
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rwa [eq])), eq]
  have h := Nat.div_add_mod x.toNat n.toNat
  rw [Nat.mul_comm n.toNat] at h
  omega

end
end Sys.Hash
