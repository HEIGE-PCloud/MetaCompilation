module

import MLIR.Examples
meta import MLIR.Examples

namespace MLIR.Tests
open Examples Var

/-- error: unknown SSA value -/
#guard_msgs in
#check mlir% (x : .i32) { return y }

-- A binding introduced in one region cannot escape to its sibling.
/-- error: unknown SSA value -/
#guard_msgs in
#check mlir% (c : .i1) {
  if c then { let x := const 1; return x } else { return x }
}

/-- error: duplicate SSA value -/
#guard_msgs in
#check mlir% (x : .i32) { let x := const 0; return x }

/-- error: literal must fit in UInt32 -/
#guard_msgs in
#check mlir% () { let x := const 4294967296; return x }

example : True := by
  fail_if_success
    have _ := mlir% (a : .memref 1, i : .i32) { let x := load a i; return x }
  fail_if_success
    have _ := guarded.emit "unchecked"
  fail_if_success
    have _ := checkedGuarded.emit "bad name"
  trivial

private def two {a b : Ty} (x : Value a) (y : Value b) : Inputs [a, b] :=
  Env.push (Env.push (Env.empty (F := Value)) y) x

private def inputs (i : Index) : Inputs [.memref 16, .index] := two (⟨0⟩ : Ref) i

private def heap : Heap := #[some ⟨16, false, fun j => some (BitVec.ofNat 32 (j + 1))⟩]

private def result (r : Except Fault (Word × Heap)) : Except Fault Word :=
  r.map Prod.fst

example : result (guarded.eval (inputs 15) heap) = .ok 16 := by rfl
example : result (guarded.eval (inputs 16) heap) = .ok 0 := by rfl
example : result (guarded.eval (inputs (-1)) heap) = .ok 0 := by rfl
example : result (read.eval (inputs 16) heap) = .error .outOfBounds := by rfl
example : result (read.eval (inputs 0) #[]) = .error .invalidRef := by rfl
example : result (read.eval (inputs 0) #[some ⟨15, true, fun _ => none⟩]) =
    .error .wrongSize := by rfl

-- A concrete counterexample rules out the stronger contract for the unguarded load.
example : ¬ Safe initialized read := by
  intro safe
  have init : initialized (inputs 16) heap :=
    ⟨_, rfl, fun j _ => ⟨_, rfl⟩⟩
  have bad : False := safe (inputs 16) heap init
  exact bad

private def badFree := mlir% (a : .memref 16, i : .index) {
  memref.dealloc a;
  let x := load a i;
  return x
}

example : result (badFree.eval (inputs 0) heap) = .error .notOwned := by rfl
example : result (badFree.eval (inputs 0) #[some ⟨16, true, fun _ => some 5⟩]) =
    .error .invalidRef := by rfl

private def refs (a b : Nat) : Inputs [.memref 1, .memref 1] := two (⟨a⟩ : Ref) (⟨b⟩ : Ref)

private def owned : Option Buffer := some ⟨1, true, fun _ => some 42⟩

example : result (releaseThenRead.eval (refs 0 0) #[owned]) = .error .invalidRef := by rfl
example : result (releaseThenRead.eval (refs 0 1) #[owned, owned]) = .ok 42 := by rfl

private def badStore := mlir% () {
  let a := alloc 1;
  let i := index 1;
  let x := const 42;
  memref.store x, a[i];
  return x
}

example : result (badStore.eval Env.empty #[]) = .error .outOfBounds := by rfl

private def doubleFree := mlir% () {
  let a := alloc 1;
  memref.dealloc a;
  memref.dealloc a;
  let x := const 0;
  return x
}

private def uninitialized := mlir% () {
  let a := alloc 1;
  let i := index 0;
  let x := load a i;
  return x
}

private def overwrite := mlir% () {
  let a := alloc 1;
  let i := index 0;
  let x := const 4294967295;
  let one := const 1;
  let zero := add x one;
  memref.store x, a[i];
  memref.store zero, a[i];
  let y := load a i;
  memref.dealloc a;
  return y
}

example : result (doubleFree.eval Env.empty #[]) = .error .invalidRef := by rfl
example : result (uninitialized.eval Env.empty #[]) = .error .uninitialized := by rfl
example : result (overwrite.eval Env.empty #[]) = .ok 0 := by rfl

private def pair (x y : Word) : Inputs [.i32, .i32] := two x y

example : result (wrappingAdd.eval (pair 4294967295 1) #[]) = .ok 0 := by rfl
example : result (quotient.eval (pair 9 0) #[]) = .error .divisionByZero := by rfl
example : result (quotient.eval (pair 9 2) #[]) = .ok 4 := by rfl

#guard checkedRead.emit "read" == "module {
  func.func @read(%arg0: memref<16xi32>, %arg1: index) -> i32 {
    %v0 = memref.load %arg0[%arg1] : memref<16xi32>
    func.return %v0 : i32
  }
}
"

end MLIR.Tests
