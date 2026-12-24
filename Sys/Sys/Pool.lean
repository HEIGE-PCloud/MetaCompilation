module
public import Sys.LinkedOps

/-! Reuse the linked arena as a homogeneous free list. A slot carries one
payload and one metadata word. The metadata stores either a next link or
a positive reference count. The caller accounts for the live handles. -/
open MetaCompilation.Runtime

namespace Sys.Pool
open Sys.Sep Sys.Linked
@[expose] public section

/-- Requires a nonempty free list. -/
def acquire := sys% (arena : Slice) do
  let p ← get arena 0
  let next ← get arena (p + 1)
  set arena 0 next
  set arena (p + 1) 1
  return p

def retain := sys% (arena : Slice, p : UInt32) do
  let refs ← get arena (p + 1)
  set arena (p + 1) (refs + 1)

def dropRef := sys% (arena : Slice, p : UInt32) do
  let refs ← get arena (p + 1)
  if refs == 1 then
    let next ← get arena 0
    set arena (p + 1) next
    set arena 0 p
  else
    set arena (p + 1) (refs - 1)

/-- The detached node remains separated from every free node. -/
structure Detached (s : Slice) (x : Node) (xs : List Node) (h : Heap) (tag : UInt32) : Prop where
  root : (atWord s 0 (head xs)).holds h
  apart : (node s x tag).perm.Compatible (chain s xs).perm
  slot : (node s x tag).holds h
  free : (chain s xs).holds h

variable {s : Slice} {x : Node} {xs : List Node} {h : Heap} {tag : UInt32}

theorem Detached.not_free (ok : Detached s x xs h tag) : x.addr ∉ xs.map Node.addr := by
  intro dup
  obtain ⟨y, mem, eq⟩ := List.mem_map.mp dup
  exact (node_compatible.mp ok.apart).1 (chain_read.mpr ⟨y, mem, Or.inl (by rw [eq])⟩)

theorem Detached.set (ok : Detached s x xs h tag) (v : UInt32) :
    ∃ after, s.store (x.addr + 1) v h = .ok ((), after) ∧ Detached s x xs after v ∧
      Write s (x.addr + 1) h after := by
  obtain ⟨valid, data, _⟩ := node_iff.mp ok.slot
  obtain ⟨after, store, updated, step⟩ := put (live ok.root) (x.addr + 1) v
    (by rw [valid.next]; exact valid.2)
  have root := step.keepsWord ok.root (by rw [valid.next]; exact Nat.succ_ne_zero _)
  have payload := step.keepsWord data (by rw [valid.next]; omega)
  have clear := node_compatible.mp ok.apart
  exact ⟨_, store, ⟨root, node_compatible.mpr clear, node_iff.mpr ⟨valid, payload, updated⟩,
    step.keepsChain ok.free clear.2⟩, step⟩

theorem Detached.recycle (ok : Detached s x xs h (head xs)) :
    ∃ after, s.store 0 x.addr h = .ok ((), after) ∧ Models s after (x :: xs) ∧
      Write s 0 h after := by
  obtain ⟨after, step, root, change⟩ := putRoot ok.root x.addr
  exact ⟨_, step, ⟨root, change.root (xs := x :: xs) ⟨ok.apart, ok.slot, ok.free⟩⟩, change⟩

/-- Bound changes to the two metadata locations. Every other live word,
including other checked-out slots and all payloads, is preserved. -/
def edits (s : Slice) (x : Node) := Permission.exclusive fun l =>
  l = ⟨s.base, 0⟩ ∨ l = ⟨s.base, (x.addr + 1).toNat⟩

def acquireSpec (x : Node) (xs : List Node) (p : Policy) : Contract acquire p where
  pre := fun ρ h _ => Models (ρ .here) h (x :: xs)
  post := fun ρ h hist result after events =>
    result = x.addr ∧ Detached (ρ .here) x xs after 1 ∧ events = hist ∧
      Preserves (edits (ρ .here) x) h after
  correct := by
    rintro ρ h hist ⟨root, disjoint, first, rest⟩
    obtain ⟨valid, data, link⟩ := node_iff.mp first
    obtain ⟨mid, write, cursor, step⟩ := putRoot root (head xs)
    have old : (chain (ρ .here) (x :: xs)).holds mid := step.root ⟨disjoint, first, rest⟩
    have detached : Detached (ρ .here) x xs mid (head xs) := ⟨cursor, old.1, old.2.1, old.2.2⟩
    obtain ⟨_, store, issued, changed⟩ := detached.set 1
    unfold acquire
    sys_wp
    exact ⟨_, _, load_point root, _, _, load_point link, _, write, _, store, rfl, issued,
      Preserves.trans (step.inside (perm := edits (ρ .here) x) (Or.inl rfl))
        (changed.inside (Or.inr rfl))⟩

def retainSpec (x : Node) (xs : List Node) (n : UInt32) (p : Policy) : Contract retain p where
  pre := fun ρ h _ => ρ (.there .here) = x.addr ∧ Detached (ρ .here) x xs h n ∧
    0 < n.toNat ∧ n.toNat + 1 < 2^32
  post := fun ρ h hist _ after events =>
    Detached (ρ .here) x xs after (n+1) ∧ (n+1).toNat = n.toNat + 1 ∧ events = hist ∧
      Preserves (edits (ρ .here) x) h after
  correct := by
    rintro ρ h hist ⟨addr, slot, _, small⟩
    obtain ⟨_, store, held, step⟩ := slot.set (n+1)
    unfold retain
    sys_wp
    rw [addr]
    refine ⟨_, _, load_point (node_iff.mp slot.slot).2.2, _, store, held, ?_, step.inside (Or.inr rfl)⟩
    exact small

def dropSpec (x : Node) (xs : List Node) (n : UInt32) (p : Policy) : Contract dropRef p where
  pre := fun ρ h _ => ρ (.there .here) = x.addr ∧ Detached (ρ .here) x xs h n ∧ 0 < n.toNat
  post := fun ρ h hist _ after events =>
    (if n = 1 then Models (ρ .here) after (x :: xs)
     else Detached (ρ .here) x xs after (n-1) ∧ (n-1).toNat + 1 = n.toNat ∧ 0 < (n-1).toNat) ∧
    events = hist ∧ Preserves (edits (ρ .here) x) h after
  correct := by
    rintro ρ h hist ⟨addr, slot, positive⟩
    unfold dropRef
    sys_wp
    rw [addr]
    refine ⟨_, _, load_point (node_iff.mp slot.slot).2.2, ?_, ?_⟩
    · intro one
      change n = 1 at one
      obtain ⟨_, store, ready, step⟩ := slot.set (head xs)
      obtain ⟨_, write, returned, done⟩ := ready.recycle
      simp only [ite_eq_left one]
      exact ⟨_, _, load_point slot.root, _, store, _, write, returned,
        Preserves.trans (step.inside (perm := edits (ρ .here) x) (Or.inr rfl))
          (done.inside (Or.inl rfl))⟩
    · intro many
      change n ≠ 1 at many
      obtain ⟨_, store, held, step⟩ := slot.set (n-1)
      simp only [ite_eq_right many]
      have diff : n.toNat ≠ 1 := fun e => many (UInt32.toNat_inj.mp e)
      have size : (n-1).toNat = n.toNat - 1 := UInt32.toNat_sub_of_le _ _
        (UInt32.le_iff_toNat_le.mpr positive)
      exact ⟨_, store, ⟨held, by omega, by omega⟩, step.inside (Or.inr rfl)⟩

/-- Share the head slot, release the first handle, read from the remaining
handle, then return it. The arena is ready for another client. -/
def useSlot := sys% (arena : Slice) do
  let p ← call acquire arena
  call retain arena p
  call dropRef arena p
  let value ← get arena p
  call dropRef arena p
  return value

def useSpec (x : Node) (xs : List Node) (p : Policy) : Contract useSlot p where
  pre := fun ρ h _ => Models (ρ .here) h (x :: xs)
  post := fun ρ h hist value after events =>
    value = x.value ∧ Models (ρ .here) after (x :: xs) ∧ events = hist ∧
      Preserves (edits (ρ .here) x) h after
  correct := by
    intro ρ h hist initial
    unfold useSlot
    sys_wp
    apply (acquireSpec x xs p).use
    · exact initial
    rintro _ first _ ⟨rfl, issued, rfl, a⟩
    apply (retainSpec x xs 1 p).use
    · exact ⟨rfl, issued, by decide, by decide⟩
    rintro _ second _ ⟨two, _, rfl, b⟩
    apply (dropSpec x xs 2 p).use
    · exact ⟨rfl, two, by decide⟩
    rintro _ third _ ⟨stillLive, rfl, c⟩
    have held : Detached (ρ .here) x xs third 1 := stillLive.1
    refine ⟨_, _, load_point (node_iff.mp held.slot).2.1, ?_⟩
    apply (dropSpec x xs 1 p).use
    · exact ⟨rfl, held, by decide⟩
    rintro _ final _ ⟨returned, rfl, d⟩
    exact ⟨rfl, returned, rfl, a.trans (b.trans (c.trans d))⟩

def exercise : Contract useSlot Policy.unrestricted where
  pre := fun ρ h _ => ∃ x xs, Models (ρ .here) h (x :: xs)
  post := fun ρ h hist value after events =>
    events = hist ∧ ∀ x xs, Models (ρ .here) h (x :: xs) →
      value = x.value ∧ Models (ρ .here) after (x :: xs) ∧ Preserves (edits (ρ .here) x) h after
  correct := by
    rintro ρ h hist ⟨x, xs, model⟩
    apply (useSpec x xs Policy.unrestricted).use
    · exact model
    rintro _ _ _ ⟨rfl, returned, rfl, kept⟩
    refine ⟨rfl, ?_⟩
    intro y ys other
    have eq := chain_unique model.2 other.2 (word_unique model.1 other.1)
    cases eq
    exact ⟨rfl, returned, kept⟩


end
end Sys.Pool
