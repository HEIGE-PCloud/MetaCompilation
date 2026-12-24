module

public import MetaCompilation.Runtime.Basic

namespace MetaCompilation.Runtime
@[expose] public section

/-- A half-open range of bytes within one allocation. Offsets use unbounded
natural numbers. Check representability before lowering them. -/
structure Region where
  base : Ref
  offset : Nat
  bytes : Nat
  deriving DecidableEq, Repr

namespace Region

def limit (r : Region) := r.offset + r.bytes

/-- A byte belongs to the range only within the original allocation. -/
def Contains (r : Region) (a : Ref) (pos : Nat) : Prop :=
  r.base = a ∧ r.offset ≤ pos ∧ pos < r.limit

/-- A zero-length range may begin exactly one byte past the final element.
The whole allocation must still be live. Initialization is a separate property. -/
def Valid (r : Region) (h : Heap) : Prop :=
  ∃ b, h[r.base.id]?.join = some b ∧ r.limit ≤ 4 * b.size.toNat

/-- Requiring a positive alignment rules out vacuous alignment checks. This
checks relative offsets, assuming the allocation base is suitably aligned. -/
def Aligned (r : Region) (alignment : Nat) : Prop :=
  0 < alignment ∧ r.offset % alignment = 0

def Disjoint (r s : Region) : Prop :=
  r.base ≠ s.base ∨ r.bytes = 0 ∨ s.bytes = 0 ∨ r.limit ≤ s.offset ∨ s.limit ≤ r.offset

/-- Disjointness can be decided by endpoints without iterating through bytes. -/
theorem disjoint_iff (r s : Region) :
    r.Disjoint s ↔ ∀ a i, r.Contains a i → ¬ s.Contains a i := by
  unfold Disjoint Contains limit
  constructor
  · rintro disj a i ⟨rfl, _, _⟩ ⟨eq, _, _⟩
    rcases disj with ne | _ | _ | _ | _
    · exact ne eq.symm
    all_goals omega
  · intro separate
    by_cases eq : r.base = s.base
    · have hn := separate r.base (max r.offset s.offset)
      simp [eq] at hn
      omega
    · exact .inl eq

/-- Spatial preconditions for a move or a non-overlapping copy. The byte
model proves these conditions exact for heaps encoded from word buffers. -/
def CanMove (h : Heap) (dst src : Region) : Prop :=
  dst.Valid h ∧ src.Valid h ∧ dst.bytes = src.bytes

def CanCopy (h : Heap) (dst src : Region) : Prop :=
  CanMove h dst src ∧ dst.Disjoint src

def word (base : Ref) (i : Index) : Region := ⟨base, 4 * i.toNat, 4⟩

theorem word_aligned (a : Ref) (i : Index) : (word a i).Aligned 4 := by
  simp [Aligned, word]

theorem word_disjoint (a : Ref) (i j : Index) :
    (word a i).Disjoint (word a j) ↔ i ≠ j := by
  simp [Disjoint, word, limit]
  rw [← BitVec.toNat_inj]
  omega

/-- A successful shape check connects byte bounds to the index check already
performed by the load and store semantics. -/
theorem word_valid_iff {h : Heap} {a : Ref} {n : UInt32} {b : Buffer}
    (found : Heap.lookup h a n = .ok b) (i : Index) :
    (word a i).Valid h ↔ i.toNat < n.toNat := by
  unfold Heap.lookup at found
  split at found
  · contradiction
  · rename_i buf live
    split at found
    · rename_i size
      simp [Valid, word, limit, live, size]
      omega
    · contradiction

/-- Deallocation invalidates every range based on that allocation, including
empty ranges and aliases with a different offset. -/
theorem invalid_after_free {r : Region} {n : UInt32} {h h' : Heap}
    (freed : Heap.dealloc n r.base h = .ok ((), h')) : ¬ r.Valid h' := by
  simp only [Heap.dealloc, bind, Except.bind] at freed
  split at freed
  · contradiction
  · split at freed
    · cases freed
      by_cases hsize : r.base.id < h.size <;> simp [Valid, hsize]
    · contradiction

theorem limit_fits {r : Region} {h : Heap} (valid : r.Valid h) : r.limit < 2^64 := by
  obtain ⟨b, _, bound⟩ := valid
  have := b.size.toNat_lt
  omega

end Region
end
end MetaCompilation.Runtime
