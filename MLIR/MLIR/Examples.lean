module

public import MLIR

namespace MLIR.Examples
@[expose] public section

open Var

def read := mlir% (a : .memref 16, i : .index) {
  let x := load a i;
  return x
}

def readable : Pre [.memref 16, .index] := fun ρ h =>
  ∃ b x, Heap.lookup h (ρ here) 16 = .ok b ∧
    (ρ (there here)).toNat < 16 ∧ b.cell (ρ (there here)).toNat = some x

theorem read_safe : Safe readable read := by
  unfold readable read
  mlir_safety

def guarded := mlir% (a : .memref 16, i : .index) {
  let n := index 16;
  let inBounds := ult i n;
  if inBounds then {
    let x := load a i;
    return x
  } else {
    let zero := const 0;
    return zero
  }
}

def initialized : Pre [.memref 16, .index] := fun ρ h =>
  ∃ b, Heap.lookup h (ρ here) 16 = .ok b ∧ ∀ j, j < 16 → ∃ x, b.cell j = some x

/-- Every 64-bit index is allowed. The read leaves the entire heap unchanged. -/
theorem guarded_correct (ρ : Inputs [.memref 16, .index]) (h : Heap) (b : Buffer)
    (found : Heap.lookup h (ρ here) 16 = .ok b)
    (cells : ∀ j, j < 16 → ∃ x, b.cell j = some x) :
    let i := (ρ (there here)).toNat
    guarded.eval ρ h = .ok ((if i < 16 then (b.cell i).getD 0 else 0), h) := by
  simp [guarded, Block.eval, Op.eval, Env.push, Heap.load, found, bind, Except.bind]
  by_cases hi : (ρ (there here)).toNat < 16
  · obtain ⟨x, hx⟩ := cells _ hi
    simp [hi, hx]
  · simp [hi]

theorem guarded_safe : Safe initialized guarded := by
  apply (safe_iff _ _).mpr
  rintro ρ h ⟨b, found, cells⟩
  exact ⟨_, h, guarded_correct ρ h b found cells⟩

def wrappingAdd := mlir% (x : .i32, y : .i32) {
  let sum := add x y;
  return sum
}

def checkedAdd : Verified (Γ := [.i32, .i32]) (fun _ _ => True) where
  code := wrappingAdd
  safe := by
    unfold wrappingAdd
    mlir_safety

def quotient := mlir% (x : .i32, y : .i32) {
  let q := divu x y;
  return q
}

theorem quotient_safe : Safe (fun ρ _ => ρ (there here) ≠ 0) quotient := by
  unfold quotient
  mlir_safety

def roundTrip := mlir% (x : .i32) {
  let a := alloc 1;
  let i := index 0;
  memref.store x, a[i];
  let y := load a i;
  memref.dealloc a;
  return y
}

theorem roundTrip_correct (x : Word) :
    Triple (fun ρ _ => ρ here = x) roundTrip (fun y _ => y = x) := by
  unfold roundTrip
  mlir_safety
  simp [Heap.lookup]

theorem roundTrip_safe : Safe (fun _ _ => True) roundTrip := by
  intro ρ h _
  exact (roundTrip_correct (ρ here)).safe ρ h rfl

/-- The uses of a and b are individually well typed even when they alias. -/
def releaseThenRead := mlir% (a : .memref 1, b : .memref 1) {
  memref.dealloc a;
  let i := index 0;
  let x := load b i;
  return x
}

def separate : Pre [.memref 1, .memref 1] := fun ρ h =>
  ∃ a b x, Heap.lookup h (ρ here) 1 = .ok a ∧ a.owned = true ∧
    Heap.lookup h (ρ (there here)) 1 = .ok b ∧ b.cell 0 = some x ∧
    (ρ here).id ≠ (ρ (there here)).id

theorem releaseThenRead_safe : Safe separate releaseThenRead := by
  unfold separate releaseThenRead
  mlir_safety

def checkedRelease : Verified separate := ⟨releaseThenRead, releaseThenRead_safe⟩
def checkedRead : Verified readable := ⟨read, read_safe⟩
def checkedGuarded : Verified initialized := ⟨guarded, guarded_safe⟩
def checkedQuotient : Verified (Γ := [.i32, .i32]) (fun ρ _ => ρ (there here) ≠ 0) :=
  ⟨quotient, quotient_safe⟩
def checkedRoundTrip : Verified (Γ := [.i32]) (fun _ _ => True) :=
  ⟨roundTrip, roundTrip_safe⟩

end
end MLIR.Examples
