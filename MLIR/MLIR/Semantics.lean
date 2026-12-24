module

public import MLIR.IR

namespace MLIR
@[expose] public section

abbrev Word := BitVec 32
abbrev Index := BitVec 64

structure Ref where
  id : Nat
  deriving DecidableEq, Repr

abbrev Value : Ty → Type
  | .i1 => Bool
  | .i32 => Word
  | .index => Index
  | .memref _ => Ref

abbrev Inputs := Env Value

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

def Op.evalWith (mem : MemoryModel σ) (ρ : Inputs Γ) : Op Γ t → σ → Except Fault (Value t × σ)
  | .const x => fun h => .ok (x.toBitVec, h)
  | .index x => fun h => .ok (BitVec.ofNat 64 x.toNat, h)
  | .add x y => fun h => .ok ((ρ x : Word) + ρ y, h)
  | .divu x y => fun h =>
    if (ρ y : Word) = 0 then .error .divisionByZero else .ok ((ρ x : Word) / ρ y, h)
  | .ult x y => fun h => .ok (decide ((ρ x : Index).toNat < (ρ y : Index).toNat), h)
  | .alloc n => mem.alloc n
  | .load (n := n) a i => mem.load n (ρ a) (ρ i)

/-- Only the taken path runs. Faults stop execution at the offending operation. -/
def Block.evalWith (mem : MemoryModel σ) (p : Block Γ) (ρ : Inputs Γ) (h : σ) :
    Except Fault (Word × σ) :=
  match p with
  | .ret x => .ok (ρ x, h)
  | .letE op body => do
    let (x, h') ← op.evalWith mem ρ h
    body.evalWith mem (Env.push ρ x) h'
  | .store (n := n) x a i body => do
    let (_, h') ← mem.store n (ρ a) (ρ i) (ρ x) h
    body.evalWith mem ρ h'
  | .dealloc (n := n) a body => do
    let (_, h') ← mem.dealloc n (ρ a) h
    body.evalWith mem ρ h'
  | .branch c yes no => if ρ c = true then yes.evalWith mem ρ h else no.evalWith mem ρ h

abbrev Op.eval (ρ : Inputs Γ) (op : Op Γ t) : Exec (Value t) :=
  op.evalWith Heap.model ρ

abbrev Block.eval (p : Block Γ) (ρ : Inputs Γ) : Exec Word :=
  p.evalWith Heap.model ρ

end
end MLIR
