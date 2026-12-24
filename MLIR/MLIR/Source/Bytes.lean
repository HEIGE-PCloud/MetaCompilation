module
public import MLIR.Semantics
public import MetaCompilation.Runtime.Bytes

/-! Logical contracts for nonvolatile transfers. Source programs use byte
regions and natural lengths, independently of target pointer and index types. -/
open MetaCompilation.Runtime

namespace MLIR.Source.Bytes
@[expose] public section

inductive Program where
  | memcpy
  | memmove

abbrev Pre := ByteHeap → Region → Region → Prop

def Live (m : ByteHeap) (r : Region) : Prop :=
  ∃ a, m[r.base.id]?.join = some a ∧ r.limit ≤ a.size

def CanMove (m : ByteHeap) (dst src : Region) : Prop :=
  Live m dst ∧ Live m src ∧ dst.bytes = src.bytes

def CanCopy (m : ByteHeap) (dst src : Region) : Prop :=
  CanMove m dst src ∧ dst.Disjoint src

def Program.wp : Program → Pre
  | .memcpy => CanCopy
  | .memmove => CanMove

/-- A snapshot of the old source is written to the destination. The equality
on loadByte includes poison and initialization tags. The rest of the heap
and allocation metadata are observable parts of the contract. -/
structure Effect (m : ByteHeap) (dst src : Region) (m' : ByteHeap) : Prop where
  inside : ∀ i, i < dst.bytes →
    m'.loadByte dst.base (dst.offset + i) = m.loadByte src.base (src.offset + i)
  outside : ∀ r i, ¬ dst.Contains r i → m'.loadByte r i = m.loadByte r i
  allocations : m'.size = m.size
  others : ∀ k, k ≠ dst.base.id → m'[k]? = m[k]?
  destination : ∃ before after, m[dst.base.id]?.join = some before ∧
    m'[dst.base.id]?.join = some after ∧ after.size = before.size ∧ after.storage = before.storage

/-- A subsequent transfer may reuse the same spatial facts, even when
its source or destination aliases the previous destination. -/
theorem Effect.live_iff (e : Effect m d s m') (r : Region) : Live m' r ↔ Live m r := by
  by_cases same : r.base.id = d.base.id
  · obtain ⟨before, after, old, new, size, _⟩ := e.destination
    simp [Live, same, old, new, size]
  · simp only [Live, e.others _ same]

/-- Relational semantics includes the source operation's fault conditions. -/
def Program.Executes (p : Program) (m : ByteHeap) (dst src : Region) (m' : ByteHeap) :=
  p.wp m dst src ∧ Effect m dst src m'

structure Certified (P : Pre) where
  program : Program
  safe : ∀ m dst src, P m dst src → program.wp m dst src

def copy : Certified CanCopy := ⟨.memcpy, fun _ _ _ h => h⟩
def move : Certified CanMove := ⟨.memmove, fun _ _ _ h => h⟩

/-- Reduce the copy-specific obligation to separation of source ranges.
The caller can always supply the separation proof directly. -/
macro "transfer_safety" : tactic => `(tactic|
  (intro m d s pre
   simp only [Program.wp, CanCopy, CanMove, Region.Disjoint, Region.limit] at *
   try grind))

/-- Different allocation IDs prove disjointness. Within one allocation the
caller can instead prove either ordering of the endpoints. -/
def copyBetween : Certified (fun m d s => CanMove m d s ∧ d.base ≠ s.base) where
  program := .memcpy
  safe := by transfer_safety

def copyAdjacent : Certified (fun m d s => CanMove m d s ∧ d.limit = s.offset) where
  program := .memcpy
  safe := by transfer_safety

end
end MLIR.Source.Bytes
