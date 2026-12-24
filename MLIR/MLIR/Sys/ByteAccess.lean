module
public import MLIR.Sys.ByteLane
public import MLIR.Sys.Storage
public import MLIR.Sys.Syntax
public import MLIR.Sys.Compile

namespace MLIR.Sys.ByteAccess
open MLIR.Sys.Storage ByteLane
@[expose] public section

def low (x : UInt32) := x.toBitVec.extractLsb' 0 8

/-- Both operations require an initialized containing word. A partial
write cannot initialize the other lanes of an uninitialized word. -/
def Ready (s : Slice) (i : UInt32) (h : Heap) :=
  i.toNat < 4 * s.size.toNat ∧
    ∃ owned f, ∃ word : UInt32, Raw s h owned f ∧ f (i.toNat / 4) = some word.toBitVec

theorem encode_patch (order : Endian) {f : Cells} {i word : UInt32}
    (old : f (i.toNat / 4) = some word.toBitVec) (v : UInt32) :
    ((Buffer.mk n own f).encode order).write i.toNat 1 (fun _ => .value (low v)) =
      (Buffer.mk n own (Cells.write f (i.toNat / 4) (patch word (shift order i) v))).encode order := by
  unfold Allocation.write Buffer.encode
  congr 1
  funext j
  by_cases same : j / 4 = i.toNat / 4
  · have eq : (i.toNat ≤ j ∧ j < i.toNat + 1) ↔ j % 4 = i.toNat % 4 := by omega
    simp only [Cells.write, same, old, ite_true, eq, patch_eq order word i v (j % 4) (by omega), low]
  · have outside : ¬(i.toNat ≤ j ∧ j < i.toNat + 1) := by omega
    simp only [outside, ite_false, Cells.write, same]

theorem store_encoded (order : Endian) {s : Slice} {word i : UInt32} (v : UInt32)
    (bound : i.toNat < 4 * s.size.toNat) (raw : Raw s h own f)
    (old : f (i.toNat / 4) = some word.toBitVec)
    (updated : Raw s after own (Cells.write f (i.toNat / 4) (patch word (shift order i) v)))
    (frame : Storage.Frame s h after) :
    (h.encode order).storeByte s.base i.toNat (.value (low v)) = .ok (after.encode order) := by
  have before := Option.join_eq_some_iff.mp raw
  have final := Option.join_eq_some_iff.mp updated
  have live := (Array.getElem?_eq_some_iff.mp before).choose
  have lookup : (h.encode order).lookup s.base = .ok ((Buffer.mk s.size own f).encode order) := by
    simp [ByteHeap.lookup, Heap.encode, before]
  simp only [ByteHeap.storeByte, lookup, Bind.bind, Except.bind]
  rw [ite_eq_left (show i.toNat < ((Buffer.mk s.size own f).encode order).size from bound),
    encode_patch order old]
  apply congrArg Except.ok
  apply Array.ext_getElem?
  intro j
  by_cases same : s.base.id = j
  · subst j
    simp [Heap.encode, live, final]
  · simp [Heap.encode, Array.getElem?_setIfInBounds_ne same, frame.other _ same]

theorem load_encoded (order : Endian) {s : Slice} {word i : UInt32}
    (bound : i.toNat < 4 * s.size.toNat) (raw : Raw s h own f)
    (old : f (i.toNat / 4) = some word.toBitVec) :
    ∃ b : BitVec 8, (h.encode order).loadByte s.base i.toNat = .ok (.value b) ∧
      (read word (shift order i)).toBitVec = b.setWidth 32 := by
  have before := Option.join_eq_some_iff.mp raw
  refine ⟨_, ?_, read_eq order word i⟩
  simp [ByteHeap.loadByte, ByteHeap.lookup, Heap.encode, before, Buffer.encode, bound, old,
    Bind.bind, Except.bind]
  rfl

def count (order : Endian) :=
  match order with
  | .little => sys% (i : UInt32) do return (i &&& 3) * 8
  | .big => sys% (i : UInt32) do return 24 - (i &&& 3) * 8

def countSpec (order : Endian) (p : Policy) : Contract (count order) p where
  pre := fun _ _ _ => True
  post := fun ρ h hist x after events => x = shift order (ρ .here) ∧ after = h ∧ events = hist
  correct := by
    intro ρ h hist _
    cases order <;> exact triple_pure ⟨rfl, rfl, rfl⟩

def load (order : Endian) :=
  let offset := count order
  sys% (s : Slice, i : UInt32) do
    let w ← get s (i >>> 2)
    let bits ← call offset i
    return (w >>> bits) &&& 255

def store (order : Endian) :=
  let offset := count order
  sys% (s : Slice, i : UInt32, v : UInt32) do
    let slot := i >>> 2
    let w ← get s slot
    let bits ← call offset i
    let clear := (255 <<< bits) ^^^ 4294967295
    set s slot ((w &&& clear) ||| ((v &&& 255) <<< bits))

def loadSpec (order : Endian) (p : Policy) : Contract (load order) p where
  pre := fun ρ h _ => Ready (ρ .here) (ρ (.there .here)) h
  post := fun ρ h hist x after events =>
    after = h ∧ events = hist ∧ ∃ b : BitVec 8,
      (h.encode order).loadByte (ρ .here).base (ρ (.there .here)).toNat = .ok (.value b) ∧
      x.toBitVec = b.setWidth 32
  correct := by
    rintro ρ h hist ⟨bound, own, f, word, live, old⟩
    let i := ρ (.there .here)
    have lt : i.toNat / 4 < (ρ .here).size.toNat := by unfold i; omega
    unfold load
    sys_wp
    refine ⟨_, _, live.load _ (index i) lt old, ?_⟩
    apply (countSpec order p).use trivial
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, load_encoded order bound live old⟩

def storeSpec (order : Endian) (p : Policy) : Contract (store order) p where
  pre := fun ρ h _ => Ready (ρ .here) (ρ (.there .here)) h
  post := fun ρ h hist _ after events =>
    let i := ρ (.there .here)
    events = hist ∧ Ready (ρ .here) i after ∧
      (h.encode order).storeByte (ρ .here).base i.toNat (.value (low (ρ (.there (.there .here))))) =
        .ok (after.encode order)
  correct := by
    rintro ρ h hist ⟨bound, own, f, word, live, old⟩
    let i := ρ (.there .here)
    let v := ρ (.there (.there .here))
    have lt : i.toNat / 4 < (ρ .here).size.toNat := by unfold i; omega
    unfold store
    sys_wp
    refine ⟨_, _, live.load _ (index i) lt old, ?_⟩
    apply (countSpec order p).use trivial
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    obtain ⟨after, ok, updated, frame⟩ :=
      live.write _ (patch word (shift order i) v) (index i) lt
    exact ⟨after, ok, rfl, ⟨bound, own, _, _, updated, ite_eq_left rfl⟩,
      store_encoded order v bound live old updated frame⟩

def exchange (order : Endian) :=
  let getByte := load order
  let setByte := store order
  sys% (s : Slice, i : UInt32, v : UInt32) do
    let before ← call getByte s i
    call setByte s i v
    return before

def exchangeSpec (order : Endian) (p : Policy) : Contract (exchange order) p where
  pre := fun ρ h _ => Ready (ρ .here) (ρ (.there .here)) h
  post := fun ρ h hist old after events =>
    let s := ρ .here
    let i := ρ (.there .here)
    events = hist ∧ Ready s i after ∧
      (h.encode order).storeByte s.base i.toNat (.value (low (ρ (.there (.there .here))))) =
        .ok (after.encode order) ∧
      ∃ b : BitVec 8, (h.encode order).loadByte s.base i.toNat = .ok (.value b) ∧
        old.toBitVec = b.setWidth 32
  correct := by
    intro ρ h hist ready
    unfold exchange
    sys_wp
    apply (loadSpec order p).use
    · exact ready
    rintro old _ _ ⟨rfl, rfl, readOk⟩
    apply (storeSpec order p).use
    · exact ready
    rintro _ _ _ ⟨rfl, next, written⟩
    exact ⟨rfl, next, written, readOk⟩

def compiled (order : Endian) (t : SSA.Target) :=
  compile t (exchangeSpec order (allocator t)).certify

end
end MLIR.Sys.ByteAccess
