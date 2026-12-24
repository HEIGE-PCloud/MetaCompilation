module

public import Sys.Stored

/-! Arrays of any handle-free Sys representation. Indices count elements,
while the underlying slice, footprint and frame conditions count words. -/
open MetaCompilation.Runtime

namespace Sys.WordLayout
open Sys.Storage
@[expose] public section

def offset (l : WordLayout t) (i : UInt32) := i * UInt32.ofNat l.width

def FitsAt (l : WordLayout t) (s : Slice) (i : UInt32) :=
  i.toNat * l.width + l.width ≤ s.size.toNat

theorem offset_exact {l : WordLayout t} (ok : l.FitsAt s i) :
    (l.offset i).toNat = i.toNat * l.width := by
  have := s.size.toNat_lt
  unfold FitsAt at ok
  rw [offset, UInt32.toNat_mul, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (show l.width < 2^32 by omega), Nat.mod_eq_of_lt (by omega)]

theorem FitsAt.space {l : WordLayout t} (ok : l.FitsAt s i) :
    (l.offset i).toNat + l.width ≤ s.size.toNat := by
  rw [offset_exact ok]
  exact ok

def getAt (l : WordLayout t) : Program [.slice, .u32] t :=
  .bind (.ret (.mul (.var (.there .here)) (.const (UInt32.ofNat l.width))))
    (.call l.load (.cons (.there .here) (.cons .here .nil)))

def setAt (l : WordLayout t) : Program [.slice, .u32, t] .unit :=
  .bind (.ret (.mul (.var (.there .here)) (.const (UInt32.ofNat l.width))))
    (.call l.store (.cons (.there .here) (.cons .here (.cons (.there (.there (.there .here))) .nil))))

def getAtSpec (l : WordLayout t) (x : Value t) (p : Policy) : Contract l.getAt p where
  pre := fun ρ h _ =>
    l.FitsAt (ρ .here) (ρ (.there .here)) ∧ l.Holds (ρ .here) (l.offset (ρ (.there .here))) x h
  post := fun _ h hist y after events => y = x ∧ after = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨_, ready⟩
    unfold getAt
    sys_wp
    exact (l.loadSpec x p).use ready fun _ _ _ ok => ok

def setAtSpec (l : WordLayout t) (own : Bool) (f : Cells) (p : Policy) :
    Contract l.setAt p where
  pre := fun ρ h _ => l.FitsAt (ρ .here) (ρ (.there .here)) ∧ Raw (ρ .here) h own f
  post := fun ρ h hist _ after events =>
    l.Updated (ρ .here) (l.offset (ρ (.there .here))) (ρ (.there (.there .here))) h after own f ∧
    events = hist
  correct := by
    rintro ρ h hist ⟨fits, raw⟩
    unfold setAt
    sys_wp
    exact (l.storeSpec own f p).use ⟨fits.space, raw⟩ fun _ _ _ ok => ok

variable {α : Type} [r : Representation α]

/-- A fully initialized prefix. Any spare words at the end remain framed. -/
structure Elements (l : WordLayout (reprTy α)) (s : Slice) (h : Heap) (xs : List α) : Prop where
  space : xs.length * l.width ≤ s.size.toNat
  values : ∃ own f, Raw s h own f ∧ ∀ j (hj : j < xs.length),
    l.Encoded (r.pack xs[j]) f (j * l.width)

variable {l : WordLayout (reprTy α)} {xs : List α} {i : UInt32}

theorem Elements.fits (ok : l.Elements s h xs) (hi : i.toNat < xs.length) :
    l.FitsAt s i := by
  unfold FitsAt
  rw [← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hi) ok.space

theorem Elements.holds (ok : l.Elements s h xs) (hi : i.toNat < xs.length) :
    l.Holds s (l.offset i) (r.pack xs[i.toNat]) h := by
  obtain ⟨own, f, raw, encoded⟩ := ok.values
  have fits := ok.fits hi
  refine ⟨fits.space, own, f, raw, ?_⟩
  rw [offset_exact fits]
  exact encoded _ hi

theorem Elements.set (ok : l.Elements s h xs) (hi : i.toNat < xs.length) (v : α)
    (raw : Raw s h own f)
    (written : l.Updated s (l.offset i) (r.pack v) h after own f) :
    l.Elements s after (xs.set i.toNat v) := by
  obtain ⟨_, _, original, encoded⟩ := ok.values
  obtain ⟨rfl, rfl⟩ := original.unique raw
  obtain ⟨g, live, value, outside⟩ := written.cells
  rw [offset_exact (ok.fits hi)] at value outside
  refine ⟨by simpa using ok.space, _, _, live, ?_⟩
  intro j hj
  rw [List.getElem_set]
  split
  · subst j; exact value
  · rename_i different
    apply (encoded j (by simpa using hj)).stable
    intro k lo top
    apply outside
    rcases Nat.lt_or_gt_of_ne different with lt | gt
    · right
      have le := Nat.mul_le_mul_right l.width lt
      rw [Nat.succ_mul] at le
      exact Nat.le_trans le lo
    · left
      have le := Nat.mul_le_mul_right l.width gt
      rw [Nat.succ_mul] at le
      exact Nat.lt_of_lt_of_le top le

def arrayGetSpec (layout : WordLayout (reprTy α)) (xs : List α) (p : Policy) :
    Contract layout.getAt p where
  pre := fun ρ h _ => layout.Elements (ρ .here) h xs ∧ (ρ (.there .here)).toNat < xs.length
  post := fun ρ h hist y after events =>
    xs[(ρ (.there .here)).toNat]? = r.decode y ∧ after = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨ok, hi⟩
    apply (layout.getAtSpec _ p).use
    · exact ⟨ok.fits hi, ok.holds hi⟩
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨(List.getElem?_eq_getElem hi).trans (r.roundtrip _).symm, rfl, rfl⟩

def arraySetSpec (layout : WordLayout (reprTy α)) (xs : List α) (v : α) (p : Policy) :
    Contract layout.setAt p where
  pre := fun ρ h _ => layout.Elements (ρ .here) h xs ∧ (ρ (.there .here)).toNat < xs.length ∧
    ρ (.there (.there .here)) = r.pack v
  post := fun ρ h hist _ after events =>
    layout.Elements (ρ .here) after (xs.set (ρ (.there .here)).toNat v) ∧
    Storage.Frame (ρ .here) h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨ok, hi, arg⟩
    obtain ⟨own, f, raw, _⟩ := ok.values
    apply (layout.setAtSpec own f p).use
    · exact ⟨ok.fits hi, raw⟩
    rintro _ _ _ ⟨written, rfl⟩
    refine ⟨ok.set hi v raw ?_, written.frame, rfl⟩
    rw [← arg]
    exact written

end
end Sys.WordLayout
