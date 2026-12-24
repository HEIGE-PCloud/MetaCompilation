module

public import Sys.Syntax
public import Sys.Automation

open MetaCompilation.Runtime

namespace Sys.Examples
@[expose] public section

def division (k : IntKind) (rem : Bool) : Program [.int k, .int k] (.int k) :=
  .intDiv rem (.var .here) (.var (.there .here))

def divisionSpec (k : IntKind) (rem : Bool) : Contract (division k rem) Policy.unrestricted where
  pre := fun ρ _ _ => ρ (.there .here) ≠ 0 ∧ ¬ k.divOverflow (ρ .here) (ρ (.there .here))
  post := fun ρ h hist y after events =>
    y = k.divResult rem (ρ .here) (ρ (.there .here)) ∧ after = h ∧ events = hist
  correct := by
    rintro ρ h hist ⟨nz, fits⟩
    exact Program.wp_sound _ _ _ _ _ _ ⟨nz, fits, rfl, rfl, rfl⟩

/-- Exercise both outcomes, including a grant of zero words. -/
def probe := sys% (n : UInt32, value : UInt32) do
  match tryAlloc n with
  | none => return 0
  | some buf =>
    if 0 < n then
      set buf 0 value
      let result ← get buf 0
      release buf
      return result
    release buf
    return 1

def probeSpec (p : Policy) : Contract probe p where
  pre := fun _ _ _ => True
  post := fun ρ h hist result after events =>
    let n := ρ .here
    (events = ⟨.allocate n, false⟩ :: hist ∧ after = h ∧ result = 0) ∨
    (events = ⟨.allocate n, true⟩ :: hist ∧ after = h.push none ∧
      result = if 0 < n then ρ (.there .here) else 1)
  correct := by
    intro ρ h hist _
    unfold probe
    sys_wp
    simp (config := {contextual := true}) [Slice.store, Slice.load, Heap.store, Heap.lookup,
      Heap.load, Heap.dealloc, Slice.index, UInt32.lt_iff_toNat_lt,
      Bind.bind, Except.bind, Array.setIfInBounds, Array.set_push]
    intro _ _
    refine ⟨_, _, ⟨rfl, rfl⟩, h.push none, ?_, rfl, rfl⟩
    simp [Array.set_push]

def increment := sys% (p : Cell, n : UInt32) do
  let old ← read p
  let newValue := old + n
  write p newValue
  return old

def initialized (p : Cell) (h : Heap) (b : Buffer) (old : UInt32) : Prop :=
  h[p.base.id]? = some (some b) ∧ b.size = 1 ∧ b.cell 0 = some old.toBitVec

def updated (b : Buffer) (x : UInt32) : Buffer :=
  { b with cell := fun j => if j = 0 then some x.toBitVec else b.cell j }

theorem initialized.update (old : initialized p h b x) (y : UInt32) :
    initialized p (h.setIfInBounds p.base.id (some (updated b y))) (updated b y) y := by
  have live := (Array.getElem?_eq_some_iff.mp old.1).choose
  exact ⟨by rw [Array.getElem?_setIfInBounds_self, ite_eq_left live], old.2.1, rfl⟩

theorem initialized.unique (left : initialized p h b x) (right : initialized p h c y) :
    x = y := by
  have eq : b = c := Option.some.inj (Option.some.inj (left.1.symm.trans right.1))
  subst c
  exact UInt32.toBitVec_inj.mp (Option.some.inj (left.2.2.symm.trans right.2.2))

/-- Return the old value, update just the named cell and perform no requests. -/
def incrementSpec : Contract increment Policy.unrestricted where
  pre := fun ρ h _ => ∃ b old, initialized (ρ .here) h b old
  post := fun ρ h hist old h' hist' => ∃ b, initialized (ρ .here) h b old ∧ hist' = hist ∧
      h' = h.setIfInBounds (ρ .here).base.id (some (updated b (old + ρ (.there .here))))
  correct := by
    rintro ρ h hist ⟨b, old, found, size, init⟩
    unfold increment
    sys_wp
    refine ⟨old.toBitVec, h, ?_, _, ?_, b, ⟨found, size, init⟩, rfl⟩
    · simp [Heap.load, Heap.lookup, found, size, Bind.bind, Except.bind, init]
    · simp [updated, Heap.store, Heap.lookup, found, size, Bind.bind, Except.bind]

def checkedIncrement := incrementSpec.certify

/-- The caller uses only the increment specification, including its frame.
The second invocation returns the intermediate word. -/
def twice := sys% (p : Cell, n : UInt32) do
  call increment p n
  call increment p n

def twiceSpec : Contract twice Policy.unrestricted where
  pre := incrementSpec.pre
  post := fun ρ h hist mid h' hist' =>
    let p := ρ .here
    let n := ρ (.there .here)
    (∃ b old, initialized p h b old ∧ mid = old + n) ∧
    (∃ b, initialized p h' b (mid + n)) ∧ hist' = hist ∧
    h'.size = h.size ∧ ∀ i, p.base.id ≠ i → h'[i]? = h[i]?
  correct := by
    intro ρ h hist pre
    unfold twice
    sys_wp
    apply incrementSpec.use
    · exact pre
    rintro old _ _ ⟨b, init, rfl, rfl⟩
    apply incrementSpec.use
    · exact ⟨_, _, init.update (old + ρ (.there .here))⟩
    rintro mid _ _ ⟨b', init', rfl, rfl⟩
    have after := init.update (old + ρ (.there .here))
    refine ⟨⟨b, old, init, init'.unique after⟩, ⟨_, init'.update (mid + ρ (.there .here))⟩,
      rfl, ?_, ?_⟩
    · simp
    · intro i ne
      simp only [Args.eval, Env.push, Array.getElem?_setIfInBounds_ne ne]

def roundTrip := sys% (n : UInt32) do
  let p ← alloc
  write p (n * n)
  let x ← read p
  free p
  return x

def checkedRoundTrip : Certified [.u32] .u32 Policy.reliable
    (fun _ _ => True)
    (fun ρ before x h hist => x = ρ .here * ρ .here ∧ h = before.push none ∧ hist = [⟨.allocate 1, true⟩]) where
  program := roundTrip
  correct := by
    intro ρ h _
    unfold roundTrip
    sys_wp
    refine ⟨by intro no; contradiction, fun _ => ?_⟩
    simp [Heap.store, Heap.lookup, Heap.load, Heap.dealloc, Bind.bind, Except.bind,
      Array.setIfInBounds, Array.set_push]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl⟩
    simp [Array.set_push]

-- A source contract proves the division safe for all allowed inputs and heaps.
def quotient : Certified [.u32, .u32] .u32 Policy.unrestricted
    (fun ρ _ => ρ (.there .here) ≠ 0)
    (fun ρ h x h' hist => x = ρ .here / ρ (.there .here) ∧ h' = h ∧ hist = []) where
  program := sys% (a : UInt32, b : UInt32) do checkedDiv a b
  correct := by
    intro ρ h nz
    sys_auto

/-- The division is evaluated only in the nonzero branch. Its result
crosses the region boundary, then feeds a second unsigned comparison. -/
def boundedQuotient : Certified [.u32, .u32, .u32] .u32 Policy.unrestricted
    (fun _ _ => True)
    (fun ρ h x h' hist =>
      let q := if ρ (.there .here) = 0 then 0 else ρ .here / ρ (.there .here)
      x = min q (ρ (.there (.there .here))) ∧ h' = h ∧ hist = []) where
  program := sys% (a : UInt32, b : UInt32, limit : UInt32) do
    let q ← if b == 0 then return 0 else checkedDiv a b
    if q < limit then return q else return limit
  correct := by
    intro ρ h _
    sys_wp
    split <;> simp_all [UInt32.min_def] <;> grind

/-- Replace a word and return its old value, or leave the heap untouched
and return zero when the requested index is outside the slice. -/
def exchange := sys% (s : Slice, i : UInt32, value : UInt32) do
  let n ← length s
  if i < n then
    let old ← get s i
    set s i value
    return old
  else
    return 0

def exchangeSpec : Contract exchange Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist old h' hist' =>
    let s := ρ .here
    let i := (ρ (.there .here)).toNat
    let value := ρ (.there (.there .here))
    hist' = hist ∧ ∀ xs, s.Models h xs →
      if hi : i < xs.length then
        old = xs[i] ∧ s.Models h' (xs.set i value) ∧ h'.size = h.size ∧
        ∀ j, s.base.id ≠ j → h'[j]? = h[j]?
      else old = 0 ∧ h' = h
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold exchange
    sys_wp
    refine ⟨_, _, rep.length, ?_, ?_⟩
    · intro bound
      have hi : (ρ (.there .here)).toNat < xs.length := by
        rw [← rep.1]
        exact bound
      obtain ⟨h', write, model, size, _, other⟩ :=
        rep.store _ (ρ (.there (.there .here))) hi
      refine ⟨_, _, rep.load _ hi, _, write, ?_⟩
      intro ys rep'
      rw [← rep.unique rep']
      simp [hi, model, size]
      exact other
    · intro bound ys rep'
      have hi : ¬ (ρ (.there .here)).toNat < xs.length := by
        rw [← rep.1]
        exact Nat.not_lt.mpr bound
      rw [← rep.unique rep']
      simp [hi]

def sum := sys% (s : Slice) do
  let n ← length s
  fold n 0 fun i acc => do
    let x ← get s i
    return acc + x

def sumSpec : Contract sum Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs
  post := fun ρ h hist total h' hist' =>
    h' = h ∧ hist' = hist ∧ ∀ xs, (ρ .here).Models h xs → total = xs.foldl (· + ·) 0
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold sum
    sys_wp
    sys_slice rep
    sys_loop (fun i acc heap events =>
      heap = h ∧ events = hist ∧ acc = (xs.take i).foldl (· + ·) 0)
    · exact ⟨rfl, rfl, rfl⟩
    · rintro i hi _ _ _ ⟨rfl, rfl, rfl⟩
      have fit : i < UInt32.size := Nat.lt_trans hi (ρ .here).size.toNat_lt
      rw [rep.1] at hi
      have index : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt fit
      have load := rep.load (UInt32.ofNat i) (by rwa [index])
      sys_wp
      refine ⟨_, _, load, ?_⟩
      simp only [index, List.take_succ_eq_append_getElem hi, List.foldl_append]
      exact ⟨trivial, rfl⟩
    · rintro _ _ _ ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      intro ys other
      rw [← rep.unique other, rep.1, List.take_length]

end
end Sys.Examples
