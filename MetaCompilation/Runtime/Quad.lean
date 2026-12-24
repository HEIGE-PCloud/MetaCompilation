module
public import MetaCompilation.Runtime.Basic

namespace MetaCompilation.Runtime
@[expose] public section

structure Quad where
  x : UInt32
  y : UInt32
  z : UInt32
  w : UInt32

namespace Quad

def mul (a b : Quad) : Quad := ⟨a.x * b.x, a.y * b.y, a.z * b.z, a.w * b.w⟩

def sum (a : Quad) := a.x + a.y + a.z + a.w

/-- Check the whole interval in natural numbers before reading any lane. -/
def load (s : UInt32) (base : Ref) (i : Nat) (h : Heap) : Except Fault Quad := do
  let b ← Heap.lookup h base s
  if i + 4 ≤ s.toNat then
    match b.cell i, b.cell (i+1), b.cell (i+2), b.cell (i+3) with
    | some x, some y, some z, some w =>
      return ⟨.ofBitVec x, .ofBitVec y, .ofBitVec z, .ofBitVec w⟩
    | _, _, _, _ => throw .uninitialized
  else throw .outOfBounds

theorem load_bound (ok : load s base i h = .ok q) : i + 4 ≤ s.toNat := by
  by_cases lt : i + 4 ≤ s.toNat
  · exact lt
  cases eq : Heap.lookup h base s <;> simp [load, eq, lt, Bind.bind, Except.bind, throw] at ok

end Quad
end
end MetaCompilation.Runtime
