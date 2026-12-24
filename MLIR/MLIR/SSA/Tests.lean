module
import MLIR.SSA.Examples
import MLIR.SSA.Range

open MetaCompilation.Runtime

namespace MLIR.SSA.Tests
open Var

-- Bad bindings must fail even when their results are unused.
example : True := by
  fail_if_success
    have _ : Block .p64 [word] [word] :=
      ssa% (x : word) {
        let (a, b) := (Math.ctpop 32) (x);
        return (x)
      }
  fail_if_success
    have _ : Block .p64 [word] [word] :=
      ssa% (x : word) {
        let (y) := (Arith.binary .add 16) (x, x);
        return (y)
      }
  fail_if_success
    have _ : Edge [[word]] [flag] := ⟨here, ᵖ[here]⟩
  fail_if_success
    have _ : Block .p64 [MemRef.vector] [word] :=
      .letE (MemRef.load [none]) ᵖ[here] (.ret ᵖ[here])
  fail_if_success
    have _ := (Sum.function .p64).emit "unchecked"
  trivial

/-- error: unknown SSA value -/
#guard_msgs in
#check ssa% (c : flag) {
  let (y) := if c then {
    let (x) := (Arith.const 32 1) ();
    return (x)
  } else { return (x) };
  return (y)
}

private def data : Heap := #[some ⟨4, false, fun i => if i = 3 then none else some 7⟩]

example : (Arith.signedDiv false 8 (t := .p64)).eval ᵖ[249, 3] (fun i => Fin.elim0 i) data =
    .ok (ᵖ[254], data) := rfl
example : (Arith.signedDiv true 8 (t := .p64)).eval ᵖ[249, 3] (fun i => Fin.elim0 i) data =
    .ok (ᵖ[255], data) := rfl
example : (Arith.signedDiv false 8 (t := .p64)).eval ᵖ[128, 255] (fun i => Fin.elim0 i) data =
    .error .poison := rfl
example : (Arith.signedDiv true 8 (t := .p64)).eval ᵖ[128, 255] (fun i => Fin.elim0 i) data =
    .error .poison := rfl
example : (Arith.signedDiv false 64 (t := .p64)).eval ᵖ[0, 0] (fun i => Fin.elim0 i) data =
    .error .divisionByZero := rfl

example : (Arith.shift .arithmetic 8 (t := .p64)).eval ᵖ[128, 7] (fun i => Fin.elim0 i) data =
    .ok (ᵖ[255], data) := rfl
example : (Arith.shift .logical 8 (t := .p64)).eval ᵖ[128, 7] (fun i => Fin.elim0 i) data =
    .ok (ᵖ[1], data) := rfl
example : (Arith.shift .left 8 (t := .p64)).eval ᵖ[1, 8] (fun i => Fin.elim0 i) data =
    .error .poison := rfl
example : (Arith.remu 16 (t := .p64)).eval ᵖ[23, 0] (fun i => Fin.elim0 i) data =
    .error .divisionByZero := rfl
example : (Arith.resize 8 16 true (t := .p64)).eval ᵖ[255] (fun i => Fin.elim0 i) data =
    .ok (ᵖ[65535], data) := rfl
example : (Arith.resize 8 16 false (t := .p64)).eval ᵖ[255] (fun i => Fin.elim0 i) data =
    .ok (ᵖ[255], data) := rfl
example : (Arith.resize 16 8 true (t := .p64)).eval ᵖ[511] (fun i => Fin.elim0 i) data =
    .ok (ᵖ[255], data) := rfl

example : (Sum.function .p32).eval ᵖ[View.vector ⟨0⟩ 3] data = .ok (ᵖ[21], data) := rfl
example : (Sum.function .p64).eval ᵖ[View.vector ⟨0⟩ 0] data = .ok (ᵖ[0], data) := rfl
example : (Sum.function .p64).eval ᵖ[View.vector ⟨0⟩ 4] data = .error .uninitialized := rfl
example : (Sum.function .p64).eval ᵖ[View.vector ⟨0⟩ 5] data = .error .invalidLayout := rfl
example : (Sum.function .p64).eval ᵖ[View.vector ⟨1⟩ 1] data = .error .invalidRef := rfl

private def read (v : View) (i j : BitVec 64) :=
  Examples.checkedRead2D.code.eval ᵖ[v, i, j] data

example : read ⟨⟨0⟩, [2, 2], 0, [1, 2]⟩ 0 1 = .ok (ᵖ[7], data) := rfl
example : read ⟨⟨0⟩, [2, 2], 0, [2, 1]⟩ 0 2 = .error .outOfBounds := rfl
example : read ⟨⟨0⟩, [2, 2], 0, [1, 1]⟩ 0 0 = .error .invalidLayout := rfl
example : read ⟨⟨0⟩, [2, 2], 1, [2, 1]⟩ 0 0 = .error .invalidLayout := rfl
example : read ⟨⟨0⟩, [4], 0, [1]⟩ 0 0 = .error .wrongSize := rfl

-- A recursive call can consume and return multiple values. The second
-- invocation sees a cleared flag, then its caller swaps the results.
private def swapOnce (depth : Nat) : Block .p64 [word, word, flag] [word, word] :=
  let swap : Op .p64 [word, word, flag] [word, word] := recursiveCall depth fun self =>
    .single <| ssa% (x : word, y : word, again : flag) {
      let (a, b) := if again then {
        let (stop) := (Arith.const 1 0) ();
        let (u, v) := (self) (x, y, stop);
        return (v, u)
      } else { return (x, y) };
      return (a, b)
    }
  .letE swap (Vars.all _) (.ret ᵖ[here, there here])

example : (swapOnce 1).eval ᵖ[3, 7, 0] data = .ok (ᵖ[3, 7], data) := rfl
example : (swapOnce 1).eval ᵖ[3, 7, 1] data = .error .assertionFailed := rfl
example : (swapOnce 2).eval ᵖ[3, 7, 1] data = .ok (ᵖ[7, 3], data) := rfl

-- Two simultaneous results and a non-unit step.
private def swapLoop : Block .p64 [.index, word, word] [word, word] :=
  ssa% (n : Ty.index, x : word, y : word) {
    let (start) := (Arith.index 0) ();
    let (step) := (Arith.index 2) ();
    let (a, b) := for i in start:n:step with (u := x, v := y) {
      return (v, u)
    };
    return (a, b)
  }

example : swapLoop.eval ᵖ[3, 5, 7] #[] = .ok (ᵖ[5, 7], #[]) := rfl
example : swapLoop.eval ᵖ[5, 5, 7] #[] = .ok (ᵖ[7, 5], #[]) := rfl

private def keep : SCF.Body .p32 [word] := fun ᵖ[_, x] h => .ok (ᵖ[x], h)
example : SCF.loop keep 0 9 0 ᵖ[1] data = .error .invalidLoop := rfl
-- The executed index fits, but adding the step would overflow signed index.
example : SCF.loop keep (2^31 - 2) (2^31 - 1) 2 ᵖ[1] data = .error .indexOverflow := rfl

private def scratch : Block .p64 [.index, word] [word] :=
  ssa% (n : Ty.index, x : word) {
    let (a) := (MemRef.alloc) (n);
    let (i) := (Arith.index 0) ();
    let () := (MemRef.store [none]) (x, a, i);
    let (y) := (MemRef.load [none]) (a, i);
    let () := (MemRef.dealloc) (a);
    return (y)
  }

example : scratch.eval ᵖ[2, 9] #[] = .ok (ᵖ[9], #[none]) := rfl
example : scratch.eval ᵖ[0, 9] #[] = .error .outOfBounds := rfl
example : scratch.eval ᵖ[2^32, 9] #[] = .error .indexOverflow := rfl

-- A fault in a callee propagates. An untaken branch never invokes it.
private def divide : Func .p64 [word, word] [word] :=
  .single (.letE (Arith.binary .divu 32) ᵖ[here, there here] (.ret ᵖ[here]))

private def guarded : Block .p64 [flag, word, word] [word] :=
  ssa% (c : flag, x : word, y : word) {
    let (q) := if c then {
      let (z) := (divide.call) (x, y);
      return (z)
    } else { return (x) };
    return (q)
  }

example : guarded.eval ᵖ[1, 8, 0] data = .error .divisionByZero := rfl
example : guarded.eval ᵖ[0, 8, 0] data = .ok (ᵖ[8], data) := rfl

-- A client can instrument the arithmetic without changing loop semantics.
private def counted : Op .p64 [word, word] [word] 0 Nat :=
  let add := Arith.binary (t := .p64) (σ := Nat) .add 32
  { add with eval := fun xs run n => add.eval xs run (n + 1) }

private def instrumented : Block .p64 [word, word, flag] [word] Nat :=
  Range.loop .never here (there here)
    (.ifE (there (there (there (there (there (there (there (there here))))))))
      (.letE counted ᵖ[here, there (there here)] (.ret ᵖ[here]))
      (.ret ᵖ[there (there here)]) (.ret ᵖ[here]))
    (.ret ᵖ[here])

example : instrumented.eval ᵖ[3, 7, 1] 5 = .ok (ᵖ[10], 8) := rfl
example : instrumented.eval ᵖ[3, 7, 0] 5 = .ok (ᵖ[7], 5) := rfl

end MLIR.SSA.Tests
