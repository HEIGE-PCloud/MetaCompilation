module

public import MetaCompilation.Runtime.ByteMemory

namespace MetaCompilation.Runtime
@[expose] public section

instance (r s : Region) : Decidable (r.Disjoint s) := by
  unfold Region.Disjoint
  infer_instance

namespace ByteHeap

def resolve (m : ByteHeap) (r : Region) : Except Fault Allocation := do
  let a ← lookup m r.base
  if r.limit ≤ a.size then return a else .error .outOfBounds

/-- The source is the old allocation, even when both IDs coincide. No byte
is forced to a scalar. This also copies uninitialized and poison tags. -/
def memmove (m : ByteHeap) (dst src : Region) : Except Fault ByteHeap := do
  let d ← resolve m dst
  let s ← resolve m src
  if dst.bytes ≠ src.bytes then .error .wrongSize
  else
    let updated := d.write dst.offset dst.bytes (fun j => s.data (src.offset + j))
    return m.setIfInBounds dst.base.id (some updated)

def memcpy (m : ByteHeap) (dst src : Region) : Except Fault ByteHeap :=
  if dst.Disjoint src then memmove m dst src else .error .overlap

theorem resolve_iff {m : ByteHeap} {r : Region} {a : Allocation} :
    m.resolve r = .ok a ↔ m[r.base.id]?.join = some a ∧ r.limit ≤ a.size := by
  unfold resolve lookup
  cases m[r.base.id]?.join with
  | none => simp [bind, Except.bind]
  | some b =>
    by_cases eq : b = a
    · subst b
      by_cases valid : r.limit ≤ a.size <;> simp [valid, bind, Except.bind, pure, Except.pure]
    · by_cases valid : r.limit ≤ b.size <;> simp [eq, valid, bind, Except.bind, pure, Except.pure]

theorem resolve_encode_iff (order : Endian) (h : Heap) (r : Region) :
    (∃ a, (h.encode order).resolve r = .ok a) ↔ r.Valid h := by
  simp only [resolve_iff, Heap.encode, Array.getElem?_map, Region.Valid]
  cases h[r.base.id]? with
  | none => simp
  | some v => cases v <;> simp [Buffer.encode]

theorem memmove_iff (m : ByteHeap) (dst src : Region) :
    (∃ m', m.memmove dst src = .ok m') ↔
    (∃ d, m.resolve dst = .ok d) ∧ (∃ s, m.resolve src = .ok s) ∧ dst.bytes = src.bytes := by
  unfold memmove
  cases m.resolve dst <;> cases m.resolve src <;>
    by_cases len : dst.bytes = src.bytes <;> simp [bind, Except.bind, pure, Except.pure, len]

theorem memmove_encode_iff (order : Endian) (h : Heap) (dst src : Region) :
    (∃ m', (h.encode order).memmove dst src = .ok m') ↔ Region.CanMove h dst src := by
  simp only [memmove_iff, resolve_encode_iff, Region.CanMove]

theorem memcpy_encode_iff (order : Endian) (h : Heap) (dst src : Region) :
    (∃ m', (h.encode order).memcpy dst src = .ok m') ↔ Region.CanCopy h dst src := by
  by_cases d : dst.Disjoint src <;> simp [memcpy, d, Region.CanCopy, memmove_encode_iff]

private theorem read_inside {m : ByteHeap} {r : Region} {a : Allocation}
    (ok : m.resolve r = .ok a) {k : Nat} (hk : k < r.bytes) :
    m.loadByte r.base (r.offset + k) = .ok (a.data (r.offset + k)) := by
  obtain ⟨live, limit⟩ := resolve_iff.mp ok
  unfold Region.limit at limit
  have bound : r.offset + k < a.size := by omega
  simp [loadByte, lookup, live, bound, bind, Except.bind]

private theorem live_in_bounds {m : ByteHeap} {r : Ref} {a : Allocation}
    (live : m[r.id]?.join = some a) : r.id < m.size := by
  by_cases h : r.id < m.size
  · exact h
  · simp [h] at live

private theorem resolve_updated {m : ByteHeap} {r : Region} {a : Allocation}
    (ok : m.resolve r = .ok a) (src : Nat → ByteVal) :
    let updated := a.write r.offset r.bytes src
    resolve (m.setIfInBounds r.base.id (some updated)) r = .ok updated := by
  obtain ⟨live, limit⟩ := resolve_iff.mp ok
  have inside := live_in_bounds (r := r.base) live
  exact resolve_iff.mpr ⟨by simp [inside], limit⟩

theorem move_result {m m' : ByteHeap} {dst src : Region}
    (ok : m.memmove dst src = .ok m') :
    ∃ d s, m.resolve dst = .ok d ∧ m.resolve src = .ok s ∧ dst.bytes = src.bytes ∧
      m' = m.setIfInBounds dst.base.id
        (some (d.write dst.offset dst.bytes fun j => s.data (src.offset + j))) := by
  obtain ⟨⟨d, hd⟩, ⟨s, hs⟩, len⟩ := (memmove_iff m dst src).mp ⟨m', ok⟩
  refine ⟨d, s, hd, hs, len, ?_⟩
  simpa [memmove, hd, hs, bind, Except.bind, len, pure, Except.pure] using ok.symm

theorem memcpy_move {m m' : ByteHeap} {dst src : Region} :
    m.memcpy dst src = .ok m' ↔ dst.Disjoint src ∧ m.memmove dst src = .ok m' := by
  by_cases d : dst.Disjoint src <;> simp [memcpy, d]

/-- Every destination byte agrees with the source before the move, even for
overlap. Equality includes the byte's initialization and poison state. -/
theorem memmove_read {m m' : ByteHeap} {dst src : Region}
    (ok : m.memmove dst src = .ok m') {k : Nat} (hk : k < dst.bytes) :
    m'.loadByte dst.base (dst.offset + k) = m.loadByte src.base (src.offset + k) := by
  obtain ⟨d, s, hd, hs, len, rfl⟩ := move_result ok
  rw [read_inside (resolve_updated hd _) hk, read_inside hs (len ▸ hk)]
  simp [Allocation.write, hk]

/-- All byte observations outside the destination are preserved, even if
the observed byte lies in a different part of the same allocation. -/
theorem memmove_outside {m m' : ByteHeap} {dst src : Region}
    (ok : m.memmove dst src = .ok m') {r : Ref} {i : Nat} (outside : ¬ dst.Contains r i) :
    m'.loadByte r i = m.loadByte r i := by
  obtain ⟨d, s, hd, _, _, rfl⟩ := move_result ok
  by_cases same : dst.base = r
  · subst r
    have live := (resolve_iff.mp hd).1
    have inside := live_in_bounds (r := dst.base) live
    have miss : ¬ (dst.offset ≤ i ∧ i < dst.offset + dst.bytes) :=
      fun p => outside ⟨rfl, p⟩
    simp [inside] at live
    simp [loadByte, lookup, live, inside, Allocation.write, miss, bind, Except.bind]
  · have diff : dst.base.id ≠ r.id := by
      intro he
      exact same (by cases r; exact congrArg Ref.mk he)
    simp [loadByte, lookup, diff]

end ByteHeap
end
end MetaCompilation.Runtime
