module

namespace MetaCompilation.Runtime
@[expose] public section

/-- The newest binding is at the head of the context. -/
inductive Var {α : Type} : List α → α → Type where
  | here : Var (t :: Γ) t
  | there : Var Γ t → Var (u :: Γ) t

/-- Restrict exported function names to portable identifiers. -/
def validName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_')

/-- Portable namespace reserved for externally supplied symbols. -/
def importPrefix := "sys_import_"

abbrev Word := BitVec 32
abbrev Index := BitVec 64

structure Ref where
  id : Nat
  deriving DecidableEq, Repr

/-- Contents at in-bounds indices only. A missing value is uninitialized.
Borrowed arguments cannot be deallocated. -/
structure Buffer where
  size : UInt32
  owned : Bool
  cell : Nat → Option Word

/-- Ref IDs are stable array positions. Deallocation leaves a tombstone.
Allocation always succeeds in this abstract machine, and never reuses an ID. -/
abbrev Heap := Array (Option Buffer)

inductive Fault where
  | invalidRef | wrongSize | outOfBounds | uninitialized | notOwned | divisionByZero
  | misaligned | poison | overlap | allocationFailed
  | invalidLayout | indexOverflow | invalidLoop | invalidTag | foreignContract | assertionFailed
  deriving DecidableEq, Repr

abbrev Exec (α : Type) := Heap → Except Fault (α × Heap)

namespace Heap

def lookup (h : Heap) (r : Ref) (n : UInt32) : Except Fault Buffer :=
  match h[r.id]?.join with
  | none => .error .invalidRef
  | some b => if b.size = n then .ok b else .error .wrongSize

def alloc (n : UInt32) : Exec Ref := fun h =>
  .ok (⟨h.size⟩, h.push (some ⟨n, true, fun _ => none⟩))

def load (n : UInt32) (r : Ref) (i : Index) : Exec Word := fun h => do
  let b ← lookup h r n
  if i.toNat < n.toNat then
    match b.cell i.toNat with
    | none => .error .uninitialized
    | some x => .ok (x, h)
  else .error .outOfBounds

def store (n : UInt32) (r : Ref) (i : Index) (x : Word) : Exec Unit := fun h => do
  let b ← lookup h r n
  if i.toNat < n.toNat then
    let updated := { b with cell := fun j => if j = i.toNat then some x else b.cell j }
    .ok ((), h.setIfInBounds r.id (some updated))
  else .error .outOfBounds

def dealloc (n : UInt32) (r : Ref) : Exec Unit := fun h => do
  let b ← lookup h r n
  if b.owned then .ok ((), h.setIfInBounds r.id none)
  else .error .notOwned

end Heap

/-- The evaluator fixes control flow and arithmetic. Only the four operations
that inspect or modify storage depend on its representation. -/
structure MemoryModel (σ : Type) where
  alloc : UInt32 → σ → Except Fault (Ref × σ)
  load : UInt32 → Ref → Index → σ → Except Fault (Word × σ)
  store : UInt32 → Ref → Index → Word → σ → Except Fault (Unit × σ)
  dealloc : UInt32 → Ref → σ → Except Fault (Unit × σ)

def Heap.model : MemoryModel Heap := ⟨Heap.alloc, Heap.load, Heap.store, Heap.dealloc⟩

end
end MetaCompilation.Runtime
