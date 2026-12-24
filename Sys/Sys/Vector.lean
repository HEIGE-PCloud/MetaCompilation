module

public import Sys.VectorMemory
public import Sys.Syntax
public import Sys.ABI
public import Sys.Automation

/-! A growable vector of words. The runtime passes a backing slice and a
logical length. The list parameter in contracts is erased. -/
open MetaCompilation.Runtime

namespace Sys.Vec
@[expose] public section

def make := sys% (capacity : UInt32) do
  allocSlice capacity

def dispose := sys% (v : Slice) do
  release v

def atIndex := sys% (v : Slice, i : UInt32) do
  get v i

def resize := sys% (old : Slice, len : UInt32, capacity : UInt32) do
  let dst ← allocSlice capacity
  fold len () fun i unused => do
    let x ← get old i
    set dst i x
  release old
  return dst

def push := sys% (v : Slice, len : UInt32, x : UInt32) do
  let cap ← length v
  let dst ← if len < cap then
    return v
  else
    let bigger ← if cap == 0 then
      return 1
    else
      return cap + cap
    call resize v len bigger
  set dst len x
  return dst

def makeSpec (t : IndexWidth) : Contract make (allocator t) where
  pre := fun ρ _ _ => 4 * (ρ .here).toNat < t.limit
  post := fun ρ h hist s h' events =>
    s = fresh h (ρ .here) ∧ Owns s h' [] ∧
    h' = h.push (some (buffer (ρ .here) [])) ∧ events = ⟨.allocate (ρ .here), true⟩ :: hist
  correct := by
    intro ρ h hist bound
    unfold make
    sys_wp
    simp [allocator, bound, fresh, buffer, Owns]

def disposeSpec (xs : List UInt32) (p : Policy) : Contract dispose p where
  pre := fun ρ h _ => Owns (ρ .here) h xs
  post := fun ρ h hist _ h' events =>
    h' = dropBuffer (ρ .here) h ∧ h'[(ρ .here).base.id]? = some none ∧ events = hist
  correct := by
    intro ρ h hist own
    unfold dispose
    sys_wp
    exact ⟨_, own.release, rfl, own.dead⟩

def atSpec (xs : List UInt32) (p : Policy) : Contract atIndex p where
  pre := fun ρ h _ => Owns (ρ .here) h xs ∧ (ρ (.there .here)).toNat < xs.length
  post := fun ρ h hist x h' events =>
    xs[(ρ (.there .here)).toNat]? = some x ∧ h' = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨own, bound⟩
    unfold atIndex
    sys_wp
    exact ⟨_, own.load _ bound, List.getElem?_eq_getElem bound⟩

/-- A replacement allocates one fresh slot and retires the old one.
The rest of the caller's heap is unchanged. -/
structure Moved (old : Slice) (h : Heap) (dst : Slice) (after : Heap) : Prop where
  freshId : dst.base.id = h.size
  size : after.size = h.size + 1
  dead : after[old.base.id]? = some none
  frame : ∀ j, j < h.size → old.base.id ≠ j → after[j]? = h[j]?

private def copying (h : Heap) (cap : UInt32) (xs : List UInt32) (hist : History)
    (i : Nat) : Post Unit := fun _ mid events =>
  Owns (fresh h cap) mid (xs.take i) ∧ mid.size = h.size + 1 ∧
    (∀ j, j < h.size → mid[j]? = h[j]?) ∧ events = ⟨.allocate cap, true⟩ :: hist

def resizeSpec (xs : List UInt32) (t : IndexWidth) : Contract resize (allocator t) where
  pre := fun ρ h _ => Owns (ρ .here) h xs ∧ (ρ (.there .here)).toNat = xs.length ∧
    xs.length ≤ (ρ (.there (.there .here))).toNat ∧ 4 * (ρ (.there (.there .here))).toNat < t.limit
  post := fun ρ h hist s h' events =>
    s.size = ρ (.there (.there .here)) ∧ Owns s h' xs ∧ Moved (ρ .here) h s h' ∧
    events = ⟨.allocate s.size, true⟩ :: hist
  correct := by
    rintro ρ h hist ⟨own, len, room, fit⟩
    let cap := ρ (.there (.there .here))
    unfold resize
    sys_wp
    refine ⟨?_, fun _ => ?_⟩
    · simp [allocator, fit]
    rw [len]
    sys_loop (copying h cap xs hist)
    · refine ⟨fresh_owns h cap, Array.size_push _, ?_, rfl⟩
      intro j lt
      simp [Array.getElem?_push, Nat.ne_of_lt lt]
    · rintro i lt _ mid events ⟨dst, size, frame, trace⟩
      have small : (UInt32.ofNat i).toNat = i := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by have := (ρ (.there .here)).toNat_lt; omega)]
      have src := own.frame (frame _ own.live)
      have take : (xs.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
      sys_wp
      refine ⟨_, _, src.load (UInt32.ofNat i) (by omega), ?_⟩
      obtain ⟨next, store, copied, same, kept⟩ := dst.append (UInt32.ofNat i) xs[i]
        (small.trans take.symm) (by rw [take]; exact Nat.lt_of_lt_of_le lt room)
      simp only [small]
      refine ⟨_, store, ?_, same.trans size, ?_, trace⟩
      · rwa [List.take_succ_eq_append_getElem lt]
      · intro j bound
        exact (kept j (Nat.ne_of_gt bound)).trans (frame _ bound)
    · rintro _ mid events ⟨dst, size, frame, trace⟩
      rw [List.take_length] at dst
      have src := own.frame (frame _ own.live)
      refine ⟨_, src.release, dst.frame (Array.getElem?_setIfInBounds_ne
        (Nat.ne_of_lt own.live)), ⟨rfl, Array.size_setIfInBounds.trans size, src.dead, ?_⟩, trace⟩
      intro j lt ne
      exact (Array.getElem?_setIfInBounds_ne ne).trans (frame _ lt)

/-- An in-place push changes just the backing allocation. A moving
push consumes the old allocation and records exactly one grant. -/
def Change (old : Slice) (h : Heap) (hist : History) (s : Slice) (after : Heap)
    (events : History) : Prop :=
  (s = old ∧ after.size = h.size ∧ events = hist ∧
    ∀ j, old.base.id ≠ j → after[j]? = h[j]?) ∨
  (Moved old h s after ∧ events = ⟨.allocate s.size, true⟩ :: hist)

def growth (n : Nat) : Nat := if n = 0 then 1 else n + n

def CanGrow (t : IndexWidth) (n : Nat) : Prop :=
  growth n < 2^32 ∧ 4 * growth n < t.limit

def pushSpec (xs : List UInt32) (t : IndexWidth) : Contract push (allocator t) where
  pre := fun ρ h _ => Owns (ρ .here) h xs ∧ (ρ (.there .here)).toNat = xs.length ∧
    (xs.length = (ρ .here).size.toNat → CanGrow t xs.length)
  post := fun ρ h hist s h' events =>
    Owns s h' (xs ++ [ρ (.there (.there .here))]) ∧ Change (ρ .here) h hist s h' events
  correct := by
    rintro ρ h hist ⟨own, len, bound⟩
    unfold push
    sys_wp
    refine ⟨_, _, own.length, ?_⟩
    constructor
    · intro room
      rw [UInt32.lt_iff_toNat_lt, len] at room
      obtain ⟨after, store, appended, size, frame⟩ :=
        own.append _ (ρ (.there (.there .here))) len room
      exact ⟨_, store, appended, Or.inl ⟨rfl, size, rfl, frame⟩⟩
    · intro full
      have eq : xs.length = (ρ .here).size.toNat := by
        have := own.1
        rw [UInt32.le_iff_toNat_le, len] at full
        omega
      have fits := bound eq
      have larger : xs.length < growth xs.length := by unfold growth; split <;> omega
      have grow (cap : UInt32) (exactCap : cap.toNat = growth xs.length) :
          (resize.denote (Env.push (Env.push (Env.push Env.empty cap) (ρ (.there .here)))
            (ρ .here))).Triple (allocator t) h hist fun dst mid events =>
            ∃ after, dst.store (ρ (.there .here)) (ρ (.there (.there .here))) mid =
              .ok ((), after) ∧ Owns dst after (xs ++ [ρ (.there (.there .here))]) ∧
                Change (ρ .here) h hist dst after events := by
        apply (resizeSpec xs t).use
        · exact ⟨own, len, show xs.length ≤ cap.toNat by omega,
            show 4 * cap.toNat < t.limit by rw [exactCap]; exact fits.2⟩
        rintro dst mid events ⟨size, copied, moved, grant⟩
        change dst.size = cap at size
        obtain ⟨after, store, appended, same, frame⟩ :=
          copied.append _ (ρ (.there (.there .here))) len (by rw [size, exactCap]; exact larger)
        refine ⟨_, store, appended, Or.inr ⟨⟨moved.freshId, same.trans moved.size, ?_, ?_⟩, grant⟩⟩
        · exact (frame _ (moved.freshId ▸ Nat.ne_of_gt own.live)).trans moved.dead
        · intro j lt ne
          exact (frame _ (by rw [moved.freshId]; omega)).trans (moved.frame _ lt ne)
      constructor
      · intro zero
        apply grow 1
        rw [eq, zero]
        rfl
      · intro nz
        apply grow ((ρ .here).size + (ρ .here).size)
        have ne : xs.length ≠ 0 := fun e => nz (UInt32.toNat_inj.mp (eq.symm.trans e))
        have small := fits.1
        simp only [growth, ite_eq_right ne] at small
        rw [UInt32.toNat_add, ← eq, Nat.mod_eq_of_lt small, growth, ite_eq_right ne]


end
end Sys.Vec
