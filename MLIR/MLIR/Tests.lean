module

import MLIR.Examples
import MLIR.SSA.Tests
import MLIR.Source.Tests
import MLIR.Source.MutTests
import MLIR.Source.ByteTests
import MLIR.Sys.Tests
import MLIR.Sys.DataTests
import MLIR.Sys.BuilderTests
import MLIR.Sys.HashTests
import MLIR.Sys.ArenaTests
import MLIR.Sys.FlowTests
import MLIR.Sys.ArrayTests
import MLIR.Sys.LinkTests
import MLIR.Sys.OptimizeTests
import MLIR.Sys.MatrixTests
import MLIR.Sys.ByteTests
import MLIR.Sys.StoredTests
import MLIR.Sys.LoanTests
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
  exact safe (inputs 16) heap init .outOfBounds ((Frame.finishes_iff_eval _ _ _ _).mpr rfl)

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

-- Two eight-byte regions overlap by one word. Moving is allowed, copying is not.
private def span (offset bytes : Nat) : Region := ⟨⟨0⟩, offset, bytes⟩

example : Region.CanMove heap (span 4 8) (span 0 8) := by
  exact ⟨⟨_, rfl, by decide⟩, ⟨_, rfl, by decide⟩, rfl⟩

example : ¬ Region.CanCopy heap (span 4 8) (span 0 8) := by
  intro copy
  exact (Region.disjoint_iff _ _).mp copy.2 ⟨0⟩ 4
    ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩

example : Region.CanCopy heap (span 8 8) (span 0 8) := by
  exact ⟨⟨⟨_, rfl, by decide⟩, ⟨_, rfl, by decide⟩, rfl⟩, by simp [Region.Disjoint, span, Region.limit]⟩

example : (span 64 0).Valid heap := ⟨_, rfl, by decide⟩
example : ¬ (span 64 1).Valid heap := by
  simp [Region.Valid, heap, span, Region.limit]

-- Exhausting a budget establishes neither divergence nor safety.
example : Frame.machine.run 1 (.start quotient (pair 9 2) #[]) = none := by rfl
example : Frame.machine.run 2 (.start quotient (pair 9 2) #[]) = some (.ok (4, #[])) := by rfl
example : Frame.machine.run 1 (.start quotient (pair 9 0) #[]) =
    some (.error .divisionByZero) := by rfl

example (x : Word) (h : Heap) (n : Nat) : counter.run n (increment x h) = none :=
  (counter.diverges_iff _).mp (counter_diverges x h) n

example (x : Word) (h : Heap) : ¬ counter.Terminates (increment x h) :=
  (counter_diverges x h).not_terminates

-- The first iteration releases the first buffer. The second tries to free
-- the same ID again. The restart must retain the *updated* heap.
private def releaseAgain (_ : Word) (h : Heap) :=
  Frame.start releaseThenRead (refs 0 1) h

private def repeatRelease := Frame.machine.loop releaseAgain
private def firstRelease := releaseAgain 0 #[owned, owned]

example : repeatRelease.run 4 firstRelease = none := by rfl
example : repeatRelease.run 5 firstRelease = some (.error .invalidRef) := by rfl
example : ¬ repeatRelease.Safe firstRelease := by
  intro safe
  exact safe .invalidRef (repeatRelease.run_sound (fuel := 5) rfl)

#guard checkedRead.emit "read" == "module {
  func.func @read(%arg0: memref<16xi32>, %arg1: index) -> i32 {
    %v0 = memref.load %arg0[%arg1] : memref<16xi32>
    func.return %v0 : i32
  }
}
"

end MLIR.Tests
