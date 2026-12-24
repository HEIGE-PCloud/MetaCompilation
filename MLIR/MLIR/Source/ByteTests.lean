module
import MLIR.Source.ByteCompile
import MLIR.SSA.MemRef

open MetaCompilation.Runtime

namespace MLIR.Source.Bytes.Tests
open SSA

private def a : Ref := ⟨0⟩
private def b : Ref := ⟨1⟩
private def heap : ByteHeap :=
  #[some ⟨6, .borrowed, fun i => match i with
    | 1 => .uninitialized
    | 2 => .poison
    | _ => .value (BitVec.ofNat 8 i)⟩,
    some ⟨6, .heap, fun _ => .value 9⟩, none]

private def run (t : Target) (p : Program) (d s : Region) :=
  (p.lower t).eval (args t d s) heap

private def read (m : ByteHeap) (r : Ref) :=
  [0, 1, 2, 3, 4, 5].map (m.loadByte r)

/-- An overlapping right shift copies the original bytes, including tags. -/
example : (run .p64 .memmove ⟨a, 1, 5⟩ ⟨a, 0, 5⟩).map (fun (_, m) => read m a) =
    .ok [.ok (.value 0), .ok (.value 0), .ok .uninitialized,
      .ok .poison, .ok (.value 3), .ok (.value 4)] := rfl

example : (run .p32 .memcpy ⟨b, 2, 3⟩ ⟨a, 1, 3⟩).map (fun (_, m) => read m b) =
    .ok [.ok (.value 9), .ok (.value 9), .ok .uninitialized,
      .ok .poison, .ok (.value 3), .ok (.value 9)] := rfl

example : run .p64 .memcpy ⟨a, 1, 5⟩ ⟨a, 0, 5⟩ = .error .overlap := rfl
example : run .p32 .memcpy ⟨a, 0, 1⟩ ⟨a, 0, 1⟩ = .error .overlap := rfl
example : run .p64 .memmove ⟨a, 2, 5⟩ ⟨b, 0, 5⟩ = .error .outOfBounds := rfl
example : run .p32 .memcpy ⟨b, 0, 1⟩ ⟨a, 6, 1⟩ = .error .outOfBounds := rfl
example : run .p64 .memmove ⟨a, 0, 0⟩ ⟨⟨2⟩, 0, 0⟩ = .error .invalidRef := rfl
example : (run .p32 .memcpy ⟨a, 6, 0⟩ ⟨a, 6, 0⟩).isOk = true := rfl

-- The signed offset and endpoint must both fit. Never truncate a source
-- argument before checking the representation precondition.
example : run .p32 .memmove ⟨a, 2^31, 0⟩ ⟨b, 0, 0⟩ = .error .indexOverflow := rfl
example : run .p32 .memmove ⟨a, 2^31-1, 1⟩ ⟨b, 0, 1⟩ = .error .indexOverflow := rfl
example : ¬ Fits .p32 ⟨a, 2^32, 0⟩ ⟨b, 0, 0⟩ := by unfold Fits; decide

-- No source proof can turn an unrestricted move contract into permission
-- to issue memcpy.
example : ¬ (∀ m d s, CanMove m d s → Program.memcpy.wp m d s) := by
  intro allows
  have move : CanMove heap ⟨a, 1, 5⟩ ⟨a, 0, 5⟩ :=
    ⟨⟨_, rfl, by decide⟩, ⟨_, rfl, by decide⟩, rfl⟩
  exact (by decide : ¬ Region.Disjoint ⟨a, 1, 5⟩ ⟨a, 0, 5⟩) (allows _ _ _ move).2

example : True := by
  fail_if_success
    have _ : ∀ m d s, CanMove m d s → Program.memcpy.wp m d s := by transfer_safety
  -- A word-heap instruction cannot be spliced into a byte-heap block.
  fail_if_success
    have _ : SSA.Block .p64 [.index] [MemRef.vector] ByteHeap :=
      .letE MemRef.alloc ᵖ[Var.here] (.ret ᵖ[Var.here])
  trivial

end MLIR.Source.Bytes.Tests
