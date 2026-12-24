module
public import MetaCompilation.Runtime.Bytes

namespace MetaCompilation.Runtime
@[expose] public section

def Buffer.encode (b : Buffer) (order : Endian) : Allocation where
  size := 4 * b.size.toNat
  storage := if b.owned then .heap else .borrowed
  data j := match b.cell (j / 4) with
    | none => .uninitialized
    | some x => order.byte x (j % 4)

def Heap.encode (h : Heap) (order : Endian) : ByteHeap :=
  h.map (Option.map (fun b => b.encode order))

namespace Buffer

theorem encode_load (b : Buffer) (order : Endian) (i : Nat) :
    (b.encode order).load32 order (4 * i) =
      if i < b.size.toNat then
        match b.cell i with
        | none => .error .uninitialized
        | some x => .ok x
      else .error .outOfBounds := by
  by_cases hi : i < b.size.toNat
  · have hb : ¬ 4 * i + 4 > 4 * b.size.toNat := by omega
    have index (j : Nat) (hj : j < 4) : (4 * i + j) / 4 = i := by omega
    have lane (j : Nat) (hj : j < 4) : (4 * i + j) % 4 = j := by omega
    simp (disch := decide) [Allocation.load32, encode, hb, hi, index, lane]
    cases b.cell i with
    | none => rfl
    | some x => exact order.decode_byte x
  · have hb : 4 * i + 4 > 4 * b.size.toNat := by omega
    simp [Allocation.load32, encode, hb, hi]

theorem encode_write (b : Buffer) (order : Endian) (i : Nat) (x : Word) :
    (b.encode order).write (4 * i) 4 (order.byte x) =
      ({b with cell := fun j => if j = i then some x else b.cell j} : Buffer).encode order := by
  unfold Allocation.write encode
  congr 1
  funext j
  by_cases he : j / 4 = i
  · have hb : 4 * i ≤ j ∧ j < 4 * i + 4 := by omega
    have hoff : j - 4 * i = j % 4 := by omega
    simp [he, hb, hoff]
  · have hb : ¬ (4 * i ≤ j ∧ j < 4 * i + 4) := by omega
    simp [he, hb]

end Buffer

namespace ByteHeap

variable (order : Endian)

theorem buffer_encode (h : Heap) (r : Ref) (n : UInt32) :
    buffer (h.encode order) r n = (Heap.lookup h r n).map (fun b => b.encode order) := by
  simp only [buffer, lookup, Heap.lookup, Heap.encode, Array.getElem?_map]
  cases h[r.id]? with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some b =>
      by_cases e : b.size = n
      · simp [e, bind, Except.bind, Except.map, Buffer.encode]
      · have diff := mt UInt32.toNat_inj.mp e
        have ne : 4 * b.size.toNat ≠ 4 * n.toNat := by omega
        simp [e, ne, bind, Except.bind, Except.map, Buffer.encode]

def liftResult (r : Except Fault (α × Heap)) : Except Fault (α × ByteHeap) :=
  r.map fun (x, h) => (x, h.encode order)

theorem alloc_encode (h : Heap) (n : UInt32) :
    (model order).alloc n (h.encode order) = liftResult order (Heap.alloc n h) := by
  have size := n.toNat_lt
  have len : 4 * n.toNat < 2 ^ 64 := by omega
  simp [model, alloc, liftResult, Heap.alloc, Except.map, Heap.encode, Buffer.encode,
    Nat.mod_eq_of_lt len]

private theorem lookup_size {h : Heap} {r : Ref} {n : UInt32} {b : Buffer}
    (found : Heap.lookup h r n = .ok b) : b.size = n := by
  unfold Heap.lookup at found
  split at found
  · contradiction
  · split at found <;> cases found; assumption

theorem load_encode (h : Heap) (n : UInt32) (r : Ref) (i : Index) :
    (model order).load n r i (h.encode order) = liftResult order (Heap.load n r i h) := by
  simp only [model, buffer_encode, Heap.load]
  cases e : Heap.lookup h r n with
  | error => rfl
  | ok b =>
    simp only [bind, Except.bind, Except.map, Buffer.encode_load, lookup_size e]
    by_cases hi : i.toNat < n.toNat
    · simp only [hi, ↓reduceIte]
      cases b.cell i.toNat <;> rfl
    · simp [hi, liftResult, Except.map]

theorem store_encode (h : Heap) (n : UInt32) (r : Ref) (i : Index) (x : Word) :
    (model order).store n r i x (h.encode order) = liftResult order (Heap.store n r i x h) := by
  simp only [model, buffer_encode, Heap.store]
  cases e : Heap.lookup h r n with
  | error => rfl
  | ok b =>
    have size : (b.encode order).size = 4 * n.toNat := congrArg (4 * ·.toNat) (lookup_size e)
    have bound : 4 * i.toNat + 4 > 4 * n.toNat ↔ ¬ i.toNat < n.toNat := by omega
    by_cases hi : i.toNat < n.toNat <;>
      simp [bind, Except.bind, Except.map, Allocation.store32, size, bound, hi, Buffer.encode_write,
        liftResult, Heap.encode, pure, Except.pure]

theorem dealloc_encode (h : Heap) (n : UInt32) (r : Ref) :
    (model order).dealloc n r (h.encode order) = liftResult order (Heap.dealloc n r h) := by
  simp only [model, buffer_encode, Heap.dealloc]
  cases Heap.lookup h r n with
  | error => rfl
  | ok b =>
    cases e : b.owned <;>
      simp [bind, Except.bind, Except.map, Buffer.encode, e, liftResult, Heap.encode]

end ByteHeap

end
end MetaCompilation.Runtime
