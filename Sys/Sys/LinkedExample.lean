module
public import Sys.LinkedBuild

open MetaCompilation.Runtime

namespace Sys.Linked
@[expose] public section

def runList := sys% (src : Slice) do
  let len ← length src
  let arena ← call build src
  call reverse arena len
  let result ← call digest arena len
  release arena
  return result

theorem New.release {s : Slice} {h after : Heap} (created : New h s after)
    (alive : Live s after) : Heap.dealloc s.size s.base after = .ok ((), h.push none) := by
  obtain ⟨id, size, frame⟩ := created
  obtain ⟨b, found, len, owned⟩ := alive
  rw [id] at found
  simp [Heap.dealloc, Heap.lookup, found, len, owned, Bind.bind, Except.bind, id]
  apply Array.ext_getElem?
  intro i
  rcases Nat.lt_trichotomy i h.size with lt | eq | gt
  · rw [Array.getElem?_setIfInBounds_ne (Nat.ne_of_gt lt), frame i lt,
      Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]
  · subst i
    simp [size]
  · rw [Array.getElem?_eq_none, Array.getElem?_eq_none] <;> simp [size] <;> omega

/-- The entry point receives an initialized input slice and owns the
temporary arena only during this call. -/
def runSpec (t : IndexWidth) : Contract runList (allocator t) where
  pre := fun ρ h _ => ∃ xs, (ρ .here).Models h xs ∧ FitsArena t xs.length
  post := fun ρ h hist result after events =>
    after = h.push none ∧ events = ⟨.allocate (capacity (ρ .here).size), true⟩ :: hist ∧
    ∀ xs, (ρ .here).Models h xs → result = checksum xs
  correct := by
    rintro ρ h hist ⟨xs, rep, space⟩
    unfold runList
    sys_wp
    sys_slice rep
    apply (buildSpec xs t).use
    · exact ⟨rep, space⟩
    rintro arena mid events ⟨cap, new, rfl, nodes, values, model⟩
    have len : (ρ .here).size.toNat = nodes.length := by
      have count := congrArg List.length values
      simpa [rep.1] using count.symm
    apply (reverseSpec nodes (allocator t)).use
    · exact ⟨model, len⟩
    rintro _ turned _ ⟨linked, first, _, rfl⟩
    have count : (ρ .here).size.toNat = nodes.reverse.length := by simp [len]
    apply (digestSpec nodes.reverse (allocator t)).use
    · exact ⟨linked, count⟩
    rintro result final _ ⟨rfl, ⟨root, _⟩, last, _, rfl⟩
    have cleanup := ((new.step first).step last).release (live root)
    refine ⟨_, cleanup, rfl, ?_, ?_⟩
    · rw [cap]; rfl
    · intro ys other
      rw [← rep.unique other, List.map_reverse, values, List.reverse_reverse]

/-- The in-place entry point accepts externally supplied arenas
with an arbitrary physical ordering of live nodes. -/
def reverseChecked : Contract reverse Policy.unrestricted where
  pre := fun ρ h _ => ∃ xs, Models (ρ .here) h xs ∧ (ρ (.there .here)).toNat = xs.length
  post := fun ρ h hist _ after events =>
    events = hist ∧ Frame (ρ .here) h after ∧ ∀ xs, Models (ρ .here) h xs →
      Models (ρ .here) after xs.reverse ∧ Sys.Sep.Preserves (footprint (ρ .here) xs) h after
  correct := by
    rintro ρ h hist ⟨xs, rep, len⟩
    apply (reverseSpec xs Policy.unrestricted).use
    · exact ⟨rep, len⟩
    rintro _ after events ⟨result, frame, kept, trace⟩
    refine ⟨trace, frame, ?_⟩
    intro ys other
    rw [← chain_unique rep.2 other.2 (word_unique rep.1 other.1)]
    exact ⟨result, kept⟩

end
end Sys.Linked
