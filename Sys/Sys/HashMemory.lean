module
public import Sys.HashModel
public import Sys.Automation
public import Sys.Storage

/-! Each bucket occupies five contiguous words. The first records its
occupancy. Every stored word is initialized, including unused payloads. -/
open MetaCompilation.Runtime

namespace Sys.Hash
open Sys.Storage
@[expose] public section

structure Image where
  used : UInt32
  k : UInt32
  x : UInt32
  l : UInt32
  y : UInt32
  deriving Representation

def Bucket.image : Bucket → Image
  | .empty => ⟨0, 0, 0, 0, 0⟩
  | .one k x => ⟨1, k, x, 0, 0⟩
  | .two k x l y => ⟨2, k, x, l, y⟩

structure At (f : Cells) (p : Nat) (b : Image) : Prop where
  used : f p = some b.used.toBitVec
  k : f (p+1) = some b.k.toBitVec
  x : f (p+2) = some b.x.toBitVec
  l : f (p+3) = some b.l.toBitVec
  y : f (p+4) = some b.y.toBitVec

def Images (s : Slice) (h : Heap) (own : Bool) (n : Nat) (rows : Rows) :=
  ∃ f, Raw s h own f ∧ ∀ i, i < n → At f (5*i) (rows i).image

def replace (f : Cells) (p : Nat) (b : Image) : Cells :=
  Cells.write (Cells.write (Cells.write (Cells.write (Cells.write f p b.used)
    (p+1) b.k) (p+2) b.x) (p+3) b.l) (p+4) b.y

theorem replace_at : At (replace f p b) p b := by
  constructor <;> simp [replace, Cells.write] <;> grind

theorem At.other (atRow : At f (5*i) a) (ne : i ≠ j) :
    At (replace f (5*j) b) (5*i) a := by
  cases atRow
  constructor <;> simp only [replace, Cells.write] <;> grind

theorem offset {s : Slice} {p : Nat} (endIn : p + 5 ≤ s.size.toNat)
    {base : UInt32} (start : base.toNat = p) (d : UInt32) (small : d.toNat < 5) :
    (base + d).toNat = p + d.toNat := by
  rw [UInt32.toNat_add, start, Nat.mod_eq_of_lt (by have := s.size.toNat_lt; omega)]

def read := sys% (s : Slice, p : UInt32) do
  let used ← get s p
  let k ← get s (p + 1)
  let x ← get s (p + 2)
  let l ← get s (p + 3)
  let y ← get s (p + 4)
  return make Image.mk used k x l y

def write := sys% (s : Slice, p : UInt32, b : Image) do
  set s p (field Image.used b)
  set s (p + 1) (field Image.k b)
  set s (p + 2) (field Image.x b)
  set s (p + 3) (field Image.l b)
  set s (p + 4) (field Image.y b)

def readSpec (b : Image) (policy : Policy) : Contract read policy where
  pre := fun ρ h _ => ∃ f own p, Raw (ρ .here) h own f ∧ At f p b ∧
    (ρ (.there .here)).toNat = p ∧ p + 5 ≤ (ρ .here).size.toNat
  post := fun _ h hist x h' events => h' = h ∧ events = hist ∧ x = Representation.pack b
  correct := by
    rintro ρ h hist ⟨f, own, p, raw, atRow, eq, bound⟩
    unfold read Image.mk.sysBuild
    sys_wp
    refine ⟨_, _, raw.load _ eq (by omega) atRow.used, ?_⟩
    refine ⟨_, _, raw.load _ (offset bound eq 1 (by decide)) (by simp; omega) atRow.k, ?_⟩
    refine ⟨_, _, raw.load _ (offset bound eq 2 (by decide)) (by simp; omega) atRow.x, ?_⟩
    refine ⟨_, _, raw.load _ (offset bound eq 3 (by decide)) (by simp; omega) atRow.l, ?_⟩
    exact ⟨_, _, raw.load _ (offset bound eq 4 (by decide)) (by simp; omega) atRow.y, rfl, rfl⟩

def writeSpec (f : Cells) (own : Bool) (p : Nat) (b : Image) (policy : Policy) :
    Contract write policy where
  pre := fun ρ h _ => Raw (ρ .here) h own f ∧ (ρ (.there .here)).toNat = p ∧
    p + 5 ≤ (ρ .here).size.toNat ∧ ρ (.there (.there .here)) = Representation.pack b
  post := fun ρ h hist _ h' events =>
    Raw (ρ .here) h' own (replace f p b) ∧ Storage.Frame (ρ .here) h h' ∧ events = hist
  correct := by
    rintro ρ h hist ⟨raw, eq, bound, model⟩
    unfold write Image.used.sysField Image.k.sysField Image.x.sysField Image.l.sysField Image.y.sysField
    sys_wp
    obtain ⟨_, w0, r0, f0⟩ := raw.write _ b.used eq (by omega)
    obtain ⟨_, w1, r1, f1⟩ := r0.write _ b.k (offset bound eq 1 (by decide)) (by simp; omega)
    obtain ⟨_, w2, r2, f2⟩ := r1.write _ b.x (offset bound eq 2 (by decide)) (by simp; omega)
    obtain ⟨_, w3, r3, f3⟩ := r2.write _ b.l (offset bound eq 3 (by decide)) (by simp; omega)
    obtain ⟨_, w4, r4, f4⟩ := r3.write _ b.y (offset bound eq 4 (by decide)) (by simp; omega)
    rw [model]
    exact ⟨_, w0, _, w1, _, w2, _, w3, _, w4, r4, f0.trans (f1.trans (f2.trans (f3.trans f4)))⟩

end
end Sys.Hash
