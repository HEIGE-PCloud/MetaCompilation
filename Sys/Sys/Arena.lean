module
public import Sys.ArenaModel
public import Sys.Automation

open MetaCompilation.Runtime

namespace Sys.Arena
open Storage
@[expose] public section

/-- Start a fresh arena over writable storage. The returned state has
no tickets or initialized payload words. The allocation stays with the caller. -/
def format := sys% (s : Slice) do
  set s 0 1

def reserve := sys% (s : Slice, n : UInt32) do
  let capacity ← length s
  let start ← get s 0
  if n == 0 then
    return none Region
  else
    if capacity - start < n then
      return none Region
    else
      set s 0 (start + n)
      return some (make Region.mk start n)

def release := sys% (s : Slice, r : Region) do
  set s 0 (field Region.start r)

def get := sys% (s : Slice, r : Region, i : UInt32) do
  get s (field Region.start r + i)

def set := sys% (s : Slice, r : Region, i : UInt32, x : UInt32) do
  set s (field Region.start r + i) x

def formatSpec (own : Bool) (p : Policy) : Contract format p where
  pre := fun ρ h _ => 0 < (ρ .here).size.toNat ∧ ∃ f, Raw (ρ .here) h own f
  post := fun ρ h hist _ h' events =>
    Models (ρ .here) h' own .empty ∧ Storage.Frame (ρ .here) h h' ∧ events = hist
  correct := by
    rintro ρ h hist ⟨positive, f, raw⟩
    unfold format
    sys_wp
    obtain ⟨after, store, updated, frame⟩ := raw.write 0 1 rfl positive
    exact ⟨after, store, ⟨.empty, by simp [State.empty], positive, _, updated, rfl,
      by simp [State.empty]⟩, frame⟩

abbrev Space (s : Slice) (a : State) (n : UInt32) :=
  n ≠ 0 ∧ a.cursor.toNat + n.toNat ≤ s.size.toNat

def Reserved (s : Slice) (a : State) (own : Bool) (n : UInt32)
    (h : Heap) (r : Value (reprTy (Option Region))) (after : Heap) : Prop :=
  (Space s a n ∧ r = Representation.pack (some (a.ticket n).region) ∧ Models s after own (a.push n)) ∨
  (¬ Space s a n ∧ r = Representation.pack (none : Option Region) ∧ after = h)

variable {s : Slice} {a : State} {n : UInt32} {own : Bool} {h : Heap} {t : Ticket}

theorem Models.reserve (ok : Models s h own a) (space : Space s a n) :
    ∃ after, s.store 0 (a.cursor + n) h = .ok ((), after) ∧
      Models s after own (a.push n) ∧ Storage.Frame s h after := by
  obtain ⟨nz, cap⟩ := space
  have positive := ok.layout.positive
  have size := ok.fits
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero (fun eq => nz (UInt32.toNat_inj.mp eq))
  have plus : (a.cursor+n).toNat = a.cursor.toNat+n.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap s.size.toNat_lt)]
  obtain ⟨f, raw, _, values⟩ := ok.data
  obtain ⟨after, store, fresh, frame⟩ := raw.write 0 (a.cursor+n) (j := 0) rfl (by omega)
  refine ⟨_, store, ⟨.push ok.layout pos plus ok.age, ?_, plus.symm ▸ cap, _, fresh,
    rfl, ?_⟩, frame⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | mem
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (ok.age u mem)
  · intro i lo _ x init
    simp only [State.push] at init
    split at init
    · rename_i hi
      simpa only [Cells.write, ite_eq_right (Nat.ne_of_gt lo)] using values i lo hi x init
    contradiction

def reserveSpec (a : State) (own : Bool) (p : Policy) : Contract reserve p where
  pre := fun ρ h _ => Models (ρ .here) h own a
  post := fun ρ h hist r after events =>
    Storage.Frame (ρ .here) h after ∧ events = hist ∧
    Reserved (ρ .here) a own (ρ (.there .here)) h r after
  correct := by
    intro ρ h hist ok
    unfold reserve Expr.someE Expr.noneE Region.mk.sysBuild
    sys_wp
    have positive := ok.layout.positive
    have fit := ok.fits
    obtain ⟨f, raw, header, _⟩ := ok.data
    refine ⟨_, _, raw.length, _, _, raw.load 0 (j := 0) rfl (by omega) header, ?_⟩
    constructor
    · intro zero
      exact ⟨.refl _ _, .inr ⟨fun space => space.1 zero, rfl, rfl⟩⟩
    intro nz
    have diff := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr fit)
    constructor
    · intro full
      have more := UInt32.lt_iff_toNat_lt.mp full
      change ((ρ .here).size - a.cursor).toNat < (ρ (.there .here)).toNat at more
      exact ⟨.refl _ _, .inr ⟨fun space => by have := space.2; omega, rfl, rfl⟩⟩
    · intro enough
      have room := UInt32.le_iff_toNat_le.mp enough
      change (ρ (.there .here)).toNat ≤ ((ρ .here).size - a.cursor).toNat at room
      have space : Space (ρ .here) a (ρ (.there .here)) := ⟨nz, by omega⟩
      obtain ⟨_, store, next, frame⟩ := ok.reserve space
      exact ⟨_, store, frame, .inl ⟨space, rfl, next⟩⟩

def releaseSpec (a : State) (own : Bool) (t : Ticket) (p : Policy) : Contract release p where
  pre := fun ρ h _ => Models (ρ .here) h own a ∧ (∃ rest, a.live = t :: rest) ∧
    ρ (.there .here) = Representation.pack t.region
  post := fun ρ h hist _ after events =>
    Models (ρ .here) after own (a.pop t) ∧ (a.pop t).Expired t ∧
      Storage.Frame (ρ .here) h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨ok, ⟨rest, head⟩, eq⟩
    unfold release Region.start.sysField
    sys_wp
    rw [eq]
    have layout := ok.layout
    rw [head] at layout
    obtain ⟨prior, limit, _⟩ := layout.pop
    have fit := ok.fits
    have positive := prior.positive
    obtain ⟨f, raw, _, data⟩ := ok.data
    obtain ⟨_, store, fresh, frame⟩ := raw.write 0 t.region.start (j := 0) rfl (by omega)
    refine ⟨_, store, ⟨by simpa [State.pop, head] using prior, ?_, Nat.le_trans limit fit,
      _, fresh, rfl, ?_⟩, ok.expire head, frame⟩
    · exact fun u mem => ok.age u (List.mem_of_mem_tail mem)
    · intro i lo hi x init
      simpa only [Cells.write, ite_eq_right (Nat.ne_of_gt lo)] using
        data i lo (Nat.lt_of_lt_of_le hi limit) x init

def getSpec (a : State) (own : Bool) (t : Ticket) (x : UInt32) (p : Policy) : Contract get p where
  pre := fun ρ h _ => Models (ρ .here) h own a ∧ t ∈ a.live ∧
    ρ (.there .here) = Representation.pack t.region ∧
    (ρ (.there (.there .here))).toNat < t.region.count.toNat ∧
    a.values (t.region.start.toNat + (ρ (.there (.there .here))).toNat) = some x
  post := fun _ h hist y after events => y = x ∧ after = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨ok, mem, eq, bound, known⟩
    unfold get Region.start.sysField
    sys_wp
    rw [eq]
    obtain ⟨address, lo, hi⟩ := ok.access mem _ bound
    obtain ⟨f, raw, _, cells⟩ := ok.data
    rw [address] at lo hi
    exact ⟨_, raw.load _ address (Nat.lt_of_lt_of_le hi ok.fits) (cells _ lo hi _ known), rfl⟩

def setSpec (a : State) (own : Bool) (t : Ticket) (p : Policy) : Contract set p where
  pre := fun ρ h _ => Models (ρ .here) h own a ∧ t ∈ a.live ∧
    ρ (.there .here) = Representation.pack t.region ∧
    (ρ (.there (.there .here))).toNat < t.region.count.toNat
  post := fun ρ h hist _ after events =>
    Models (ρ .here) after own (a.write (t.region.start.toNat + (ρ (.there (.there .here))).toNat)
      (ρ (.there (.there (.there .here))))) ∧ Storage.Frame (ρ .here) h after ∧ events = hist
  correct := by
    rintro ρ h hist ⟨ok, mem, eq, bound⟩
    unfold set Region.start.sysField
    sys_wp
    rw [eq]
    obtain ⟨address, lo, hi⟩ := ok.access mem _ bound
    obtain ⟨f, raw, header, cells⟩ := ok.data
    rw [address] at lo hi
    obtain ⟨_, store, stored, frame⟩ := raw.write _ (ρ (.there (.there (.there .here))))
      address (Nat.lt_of_lt_of_le hi ok.fits)
    refine ⟨_, store, ⟨ok.layout, ok.age, ok.fits, _, stored, ?_, ?_⟩, frame⟩
    · exact (ite_eq_right (Nat.ne_of_lt lo)).trans header
    intro i pos lt x init
    simp only [State.write] at init
    unfold Cells.write
    split
    · split at init <;> try contradiction
      cases init; rfl
    · split at init <;> try contradiction
      exact cells _ pos lt _ init

end
end Sys.Arena
