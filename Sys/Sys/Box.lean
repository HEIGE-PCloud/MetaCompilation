module
public import Sys.Storage
public import Sys.Ownership

/-! A single initialized word with the right to release its allocation.
The resource and the word's logical value are available to source proofs. -/
open MetaCompilation.Runtime

namespace Sys
@[expose] public section

structure Box where
  ptr : Cell
  deriving Representation

namespace Box
open Storage

def Owns (p : Cell) (h : Heap) (x : UInt32) : Prop :=
  ∃ f, Raw p.slice h true f ∧ f 0 = some x.toBitVec

theorem Owns.unique (left : Owns p h x) (right : Owns p h y) : x = y := by
  obtain ⟨_, a, xval⟩ := left
  obtain ⟨_, b, yval⟩ := right
  obtain ⟨_, rfl⟩ := a.unique b
  exact UInt32.toBitVec_inj.mp (Option.some.inj (xval.symm.trans yval))

theorem Owns.whole (own : Owns p h x) : (Sep.Resource.whole p.slice).Holds h := by
  obtain ⟨_, raw, _⟩ := own
  apply Sep.Resource.whole_iff.mpr
  refine ⟨trivial, ?_⟩
  rintro _ rfl
  exact ⟨_, raw, rfl, rfl⟩

def create := sys% (x : UInt32) do
  let p ← alloc
  write p x
  return make Box.mk p

def get := sys% (b : Box) do
  read (field Box.ptr b)

def replace := sys% (b : Box, value : UInt32) do
  let p := field Box.ptr b
  let old ← read p
  write p value
  return old

def destroy := sys% (b : Box) do
  free (field Box.ptr b)

def createSpec : Contract create Policy.reliable where
  pre := fun _ _ _ => True
  post := fun ρ h hist ptr after events =>
    Owns ptr after (ρ .here) ∧ ptr.base.id = h.size ∧ after.size = h.size + 1 ∧
    (∀ i, i < h.size → after[i]? = h[i]?) ∧ events = ⟨.allocate 1, true⟩ :: hist
  correct := by
    intro ρ h hist _
    unfold create Box.mk.sysBuild
    sys_wp
    refine ⟨by intro no; contradiction, fun _ => ?_⟩
    let ptr : Cell := ⟨⟨h.size⟩⟩
    have fresh : Raw ptr.slice (h.push (some ⟨1, true, fun _ => none⟩)) true (fun _ => none) := by
      simp [Raw, ptr]
    obtain ⟨after, store, raw, frame⟩ := fresh.write 0 (ρ .here) rfl (by simp)
    refine ⟨_, store, ⟨_, raw, rfl⟩, rfl, frame.size.trans (Array.size_push _), ?_⟩
    intro i hi
    exact (frame.other i (Nat.ne_of_gt hi)).trans (by simp [Array.getElem?_push, Nat.ne_of_lt hi])

def getSpec (x : UInt32) (p : Policy) : Contract get p where
  pre := fun ρ h _ => Owns (ρ .here) h x
  post := fun _ h hist value after events => value = x ∧ after = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨f, raw, val⟩
    unfold get Box.ptr.sysField
    sys_wp
    exact ⟨_, raw.load 0 rfl (by simp) val, rfl⟩

def replaceSpec (x : UInt32) (p : Policy) : Contract replace p where
  pre := fun ρ h _ => Owns (ρ .here) h x
  post := fun ρ h hist old after events =>
    old = x ∧ Owns (ρ .here) after (ρ (.there .here)) ∧
      Storage.Frame (ρ .here).slice h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨f, raw, val⟩
    unfold replace Box.ptr.sysField
    sys_wp
    obtain ⟨_, store, updated, frame⟩ := raw.write 0 (ρ (.there .here)) rfl (by simp)
    exact ⟨_, _, raw.load 0 rfl (by simp) val, _, store, rfl, ⟨_, updated, rfl⟩, frame⟩

def destroySpec (x : UInt32) (p : Policy) : Contract destroy p where
  pre := fun ρ h _ => Owns (ρ .here) h x
  post := fun ρ h hist _ after events =>
    after[(ρ .here).base.id]? = some none ∧ Storage.Frame (ρ .here).slice h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨f, raw, _⟩
    unfold destroy Box.ptr.sysField
    sys_wp
    simp only [Raw, Cell.slice_base, Cell.slice_size] at raw
    have live : (ρ .here).base.id < h.size := by
      apply Nat.lt_of_not_ge
      intro bad
      simp [Array.getElem?_eq_none bad] at raw
    refine ⟨h.setIfInBounds (ρ .here).base.id none, ?_, by simp [live], Array.size_setIfInBounds,
      fun _ ne => Array.getElem?_setIfInBounds_ne ne⟩
    simp [Heap.dealloc, Heap.lookup, raw, Bind.bind, Except.bind]

end Box
end
end Sys
