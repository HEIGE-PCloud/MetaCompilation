module

public import MetaCompilation.Runtime.Region

namespace MetaCompilation.Runtime
@[expose] public section

inductive Endian where
  | little | big
  deriving DecidableEq, Repr

/-- Raw transfers preserve these tags. Only demanding a concrete scalar
turns an uninitialized or poisoned byte into a fault in this fragment. -/
inductive ByteVal where
  | uninitialized | poison | value (bits : BitVec 8)
  deriving DecidableEq, Repr

def ByteVal.force : ByteVal → Except Fault (BitVec 8)
  | .value x => .ok x
  | .uninitialized => .error .uninitialized
  | .poison => .error .poison

def Endian.byte (order : Endian) (x : Word) (i : Nat) : ByteVal :=
  let lane := match order with
    | .little => i
    | .big => 3 - i
  .value (x.extractLsb' (8 * lane) 8)

def Endian.decode (order : Endian) (a b c d : ByteVal) : Except Fault Word := do
  let a ← a.force
  let b ← b.force
  let c ← c.force
  let d ← d.force
  return match order with
    | .little => d ++ c ++ b ++ a
    | .big => a ++ b ++ c ++ d

theorem Endian.decode_byte (order : Endian) (x : Word) :
    order.decode (order.byte x 0) (order.byte x 1) (order.byte x 2) (order.byte x 3) =
      .ok x := by
  suffices h : x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++
      x.extractLsb' 8 8 ++ x.extractLsb' 0 8 = x by
    cases order <;> exact congrArg Except.ok h
  simp (disch := decide) only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
  simp

inductive Storage where
  | heap | borrowed | stack
  deriving DecidableEq, Repr

/-- Allocation-relative addressing. Assume bases aligned to four bytes.
Only offsets strictly below `size` are observable. -/
structure Allocation where
  size : Nat
  storage : Storage
  data : Nat → ByteVal

namespace Allocation

/-- Replace exactly the supplied interval with bytes numbered from zero. -/
def write (a : Allocation) (start len : Nat) (src : Nat → ByteVal) : Allocation :=
  {a with data := fun j => if start ≤ j ∧ j < start + len then src (j - start) else a.data j}

def load32 (a : Allocation) (order : Endian) (offset : Nat) : Except Fault Word :=
  if offset + 4 > a.size then .error .outOfBounds
  else if offset % 4 ≠ 0 then .error .misaligned
  else order.decode (a.data offset) (a.data (offset + 1)) (a.data (offset + 2)) (a.data (offset + 3))

def store32 (a : Allocation) (order : Endian) (offset : Nat) (x : Word) :
    Except Fault Allocation :=
  if offset + 4 > a.size then .error .outOfBounds
  else if offset % 4 ≠ 0 then .error .misaligned
  else .ok (a.write offset 4 (order.byte x))

end Allocation

abbrev ByteHeap := Array (Option Allocation)

namespace ByteHeap

def lookup (m : ByteHeap) (r : Ref) : Except Fault Allocation :=
  match m[r.id]?.join with
  | none => .error .invalidRef
  | some a => .ok a

def buffer (m : ByteHeap) (r : Ref) (n : UInt32) : Except Fault Allocation := do
  let a ← lookup m r
  if a.size = 4 * n.toNat then .ok a else .error .wrongSize

def alloc (m : ByteHeap) (storage : Storage) (bytes : UInt64) : Ref × ByteHeap :=
  (⟨m.size⟩, m.push (some ⟨bytes.toNat, storage, fun _ => .uninitialized⟩))

/-- Save m.size on scope entry. Pop only stack allocations from this scope.
Tombstones prevent a dangling pointer from aliasing the next allocation. -/
def leaveScope (m : ByteHeap) (mark : Nat) : ByteHeap :=
  m.mapIdx fun i entry => match entry with
    | some a => if mark ≤ i ∧ a.storage = .stack then none else entry
    | none => none

/-- Leaving a scope invalidates exactly the live stack allocations introduced
since its mark. Earlier allocations and heap allocations are unchanged. -/
theorem lookup_leaveScope (m : ByteHeap) (mark : Nat) (r : Ref) :
    lookup (m.leaveScope mark) r =
      match lookup m r with
      | .ok a => if mark ≤ r.id ∧ a.storage = .stack then .error .invalidRef else .ok a
      | .error f => .error f := by
  simp only [leaveScope, lookup, Array.getElem?_mapIdx]
  cases m[r.id]? with
  | none => rfl
  | some entry =>
    cases entry with
    | none => rfl
    | some a =>
      by_cases drop : mark ≤ r.id ∧ a.storage = .stack <;> simp [drop]

theorem alloc_fresh (m : ByteHeap) (storage : Storage) (bytes : UInt64) :
    let (r, m') := m.alloc storage bytes
    lookup m r = .error .invalidRef ∧
    lookup m' r = .ok ⟨bytes.toNat, storage, fun _ => .uninitialized⟩ := by
  simp [alloc, lookup]

def loadByte (m : ByteHeap) (r : Ref) (offset : Nat) : Except Fault ByteVal := do
  let a ← lookup m r
  if offset < a.size then .ok (a.data offset) else .error .outOfBounds

def storeByte (m : ByteHeap) (r : Ref) (offset : Nat) (v : ByteVal) : Except Fault ByteHeap := do
  let a ← lookup m r
  if offset < a.size then .ok (m.setIfInBounds r.id (some (a.write offset 1 fun _ => v)))
  else .error .outOfBounds

/-- These four operations implement the existing static i32 memref interface. -/
def model (order : Endian) : MemoryModel ByteHeap where
  alloc n m := .ok (alloc m .heap (4 * n.toUInt64))
  load n r i m := do
    let a ← buffer m r n
    let x ← a.load32 order (4 * i.toNat)
    return (x, m)
  store n r i x m := do
    let a ← buffer m r n
    let a' ← a.store32 order (4 * i.toNat) x
    return ((), m.setIfInBounds r.id (some a'))
  dealloc n r m := do
    let a ← buffer m r n
    if a.storage = .heap then .ok ((), m.setIfInBounds r.id none)
    else .error .notOwned

end ByteHeap
end
end MetaCompilation.Runtime
