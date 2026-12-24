module
import Sys.ArenaExample
import Sys.BoxExample
meta import Sys.ArenaExample

open MetaCompilation.Runtime

namespace Sys.Arena.Tests

private def old := State.empty.ticket 2
private def filled := (State.empty.push 2).write 1 37
private def released := filled.pop old
private def reused := released.push 2

-- Same address and extent, different lifetime. A new write is required
-- even if the bytes of the previous reservation remain in memory.
example : (released.ticket 2).region = old.region := rfl
private theorem expired : released.Expired old := ⟨by decide, by simp [released, filled, State.pop, State.write, State.push,
  State.empty]⟩
example : old ∉ reused.live := by
  exact (expired.push 2).stale

example : filled.values 1 = some 37 := rfl
example : reused.values 1 = none := released.uninitialized 2 (by constructor <;> decide)

example : ¬Space ⟨⟨0⟩, 8⟩ .empty 0 := fun space => space.1 rfl
example : ¬Space ⟨⟨0⟩, 4294967295⟩ .empty 4294967295 := fun space => absurd space.2 (by decide)
example : Space ⟨⟨0⟩, 8⟩ .empty 7 := by constructor <;> decide

example (s : Slice) (h : Heap) : ¬(getSpec reused false (released.ticket 2) 37 Policy.reliable).pre
    (Env.push (Env.push (Env.push Env.empty (t := .u32) 0) (Representation.pack old.region)) s)
    h [] := by
  rintro ⟨_, _, _, _, initialized⟩
  contradiction

example (s : Slice) (h : Heap) :
    ¬(releaseSpec (filled.push 1) false old Policy.reliable).pre
      (Env.push (Env.push Env.empty (Representation.pack old.region)) s) h [] := by
  rintro ⟨_, ⟨_, outOfOrder⟩, _⟩
  have same : (filled.ticket 1).id = old.id := congrArg Ticket.id (List.cons.inj outOfOrder).1
  contradiction

example (p : Cell) (h : Heap) (dead : h[p.base.id]? = some none) (x : UInt32) :
    ¬Box.Owns p h x := by
  rintro ⟨_, raw, _⟩
  simp [Storage.Raw, dead] at raw

example : ¬Box.Owns ⟨⟨0⟩⟩ #[some ⟨1, false, fun _ => some 0⟩] 0 := by
  rintro ⟨_, raw, _⟩
  change some (Buffer.mk 1 false (fun _ => some 0)) = some (Buffer.mk 1 true _) at raw
  cases raw

end Sys.Arena.Tests
