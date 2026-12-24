module

import MLIR.Examples
import Sys.Target.MLIR
meta import Sys.Target.MLIR.Compile
import Sys.ArrayExample
import Sys.LinkExample
import Sys.Validate
import all Sys.CoreTests
import all Sys.IntegerTests
import all Sys.FlowTests
import all Sys.RecursionTests
import all Sys.FallibleTests
import all Sys.DataTests
import all Sys.ArrayTests
import all Sys.StreamTests
import all Sys.BuilderTests
import all Sys.LoanTests
import all Sys.LinkTests
import all Sys.OptimizeTests

open MetaCompilation.Runtime MLIR Sys.Target.MLIR

namespace Sys.Tests
example := Sys.Target.MLIR.compile .p32 selectSpec.certify
example := Sys.Target.MLIR.compile .p64 selectSpec.certify

private def initial (h : Heap) := World.ofHandler Policy.reliable.fallback h []

example := compileOptimized .p32 RecursionTests.treeSpec.certify optimize
example := compileOptimized .p64 RecursionTests.treeSpec.certify optimize

example : (RecursionTests.tree.function .p32).eval ᵖ[2] (initial #[]) =
    .ok (ᵖ[4], initial #[]) := rfl
example : (RecursionTests.tree.function .p64).eval ᵖ[3] (initial #[]) =
    .error .assertionFailed := rfl

-- Changing only the bound leaves assembly identical, even at a depth at
-- which unfolding the call tree would be impractical.
private def rendered (depth : Nat) : String :=
  let body : Program [.u32] .u32 (some ([.u32], .u32)) :=
    .branch (.eq (.var .here) (.const 0)) (.ret (.const 1))
      (.bind (.ret (.sub (.var .here) (.const 1))) (.selfCall (.cons .here .nil)))
  let (entry, state) := (((Program.recFun depth body).function .p64).render "f" false).run {}
  String.join state.functions ++ entry

#guard rendered 3 == rendered 1000000

example : (guarded.function .p64).eval ᵖ[SSA.View.vector ⟨0⟩ 1, 0] (initial #[]) =
    .ok (ᵖ[7], (initial #[])) := rfl

example : (guarded.function .p64).eval ᵖ[SSA.View.vector ⟨0⟩ 1, 1] (initial #[]) =
    .error .invalidRef := rfl

private def writeResult (x : Word) := do
  let (_, h) ← (chooseCell.function .p32).eval
    ᵖ[SSA.View.vector ⟨0⟩ 1, SSA.View.vector ⟨1⟩ 1, x] (initial twoCells)
  let (a, _) ← Heap.load 1 ⟨0⟩ 0 h.heap
  let (b, _) ← Heap.load 1 ⟨1⟩ 0 h.heap
  return (a, b)

example : writeResult 0 = .ok (4294967295, 9) := rfl
example : writeResult 3 = .ok (7, 2) := rfl

example : (fill.function .p32).eval ᵖ[SSA.View.vector ⟨0⟩ 1, 2] (initial twoCells) =
    .error .outOfBounds := rfl

example : (fill.function .p32).eval ᵖ[SSA.View.vector ⟨0⟩ 1, 0] (initial twoCells) =
    .ok (ᵖ[], (initial twoCells)) := rfl

example : (IntegerTests.inRange.function .p32).eval ᵖ[253] (initial #[]) =
    .ok (ᵖ[1], initial #[]) := rfl
example : (IntegerTests.outside.function .p64).eval ᵖ[12] (initial #[]) =
    .ok (ᵖ[0], initial #[]) := rfl
example : (IntegerTests.flags.function .p64).eval ᵖ[1, 0] (initial #[]) =
    .ok (ᵖ[1], initial #[]) := rfl
example : (IntegerTests.safeQuotient.function .p32).eval ᵖ[32768, 65535] (initial #[]) =
    .ok (ᵖ[0], initial #[]) := rfl

example : (IntegerTests.signedQ.function .p32).eval ᵖ[128, 255] (initial #[]) =
    .error .poison := rfl
example : (IntegerTests.signedR.function .p64).eval ᵖ[128, 255] (initial #[]) =
    .error .poison := rfl
example : (IntegerTests.unsignedR.function .p64).eval ᵖ[7, 0] (initial #[]) =
    .error .divisionByZero := rfl
example : (IntegerTests.guarded.function .p32).eval ᵖ[32768, 65535] (initial #[]) =
    .ok (ᵖ[32768], initial #[]) := rfl
example := compileOptimized .p64 (Sys.Examples.divisionSpec .i64 true).certify optimize

example : (IntegerTests.shift.function .p32).eval ᵖ[128, 255] (initial #[]) =
    .ok (ᵖ[0xffffffffffffffff], initial #[]) := rfl
example : (IntegerTests.shift.function .p64).eval ᵖ[128, 8] (initial #[]) =
    .ok (ᵖ[0xffffffffffffff80], initial #[]) := rfl
example : (IntegerTests.mix.function .p64).eval ᵖ[0xabc0] (initial #[]) =
    .ok (ᵖ[0xeb], initial #[]) := rfl
example : (IntegerTests.signedLess.function .p64).eval ᵖ[0x80000000] (initial #[]) =
    .ok (ᵖ[1], initial #[]) := rfl

-- Shifts follow UInt32 semantics, even where a raw MLIR shift is poison.
def shift := sys% (n : UInt32) do return 1 <<< n
example : (shift.function .p32).eval ᵖ[32] (initial #[]) = .ok (ᵖ[1], (initial #[])) := rfl
example : (shift.function .p64).eval ᵖ[63] (initial #[]) = .ok (ᵖ[2147483648], (initial #[])) := rfl

private def allocateAndRelease := sys% (n : UInt32) do
  let s ← allocSlice n
  release s

private def twice := sys% () do
  for i in [:2] do
    call allocateAndRelease i
  return 7

-- Through a loop and a call, events are newest first and retain the size.
example : (twice.function .p64).eval ᵖ[] (initial #[]) =
    .ok (ᵖ[7], World.ofHandler Policy.reliable.fallback #[none, none]
      [⟨.allocate 1, true⟩, ⟨.allocate 0, true⟩]) := by rfl

-- The same semantic domain includes the infinite counter from Phase 1.
example (x : Word) (h : Heap) :
    (ofMachine MLIR.Examples.counter (MLIR.Examples.increment x)).Safe Policy.reliable h :=
  (safe_ofMachine ..).mpr (MLIR.Examples.counter_safe x h)

example (x : Word) (h : Heap) :
    ¬ (ofMachine MLIR.Examples.counter (MLIR.Examples.increment x)).Terminates Policy.reliable h := by
  intro terminates
  obtain ⟨n, a, heap, done⟩ := terminates Policy.reliable.fallback
  rw [run_ofMachine, (MLIR.Examples.counter.diverges_iff _).mp (MLIR.Examples.counter_diverges x h) n] at done
  contradiction

end Sys.Tests

namespace Sys.FallibleTests

example := compile .p32 (Examples.probeSpec
  ((fallibleAllocator .p32).withLibrary (fun _ x _ => x))).certify
example := compileOptimized .p32 (Examples.probeSpec (fallibleAllocator .p32)).certify optimize
example := compileOptimized .p64 (Examples.probeSpec Policy.unrestricted).certify optimize

-- Repeating an identical request can yield a different answer. The loop
-- must pass the denial to the handler before the second attempt.
example : (retry.function .p64).eval ᵖ[7] (World.ofHandler afterDenial #[] []) =
    .ok (ᵖ[11], World.ofHandler afterDenial #[none]
      [⟨.allocate 7, true⟩, ⟨.allocate 7, false⟩]) := rfl

end Sys.FallibleTests

namespace Sys.FlowTests
-- Stop recognition checks both the tested variable and the returned state.
-- A similar-looking flag or a different payload must not end a loop.
abbrev Control := Ty.prod .bool .u32
abbrev LoopBody := Program [.u32, Control, Control] Control
def state : Expr [.u32, Control, Control] Control := .var (.there .here)
def other : Expr [.u32, Control, Control] Control := .var (.there (.there .here))
def stopped (body : LoopBody) : Bool :=
  body.stop.test (t := .p64) (encode .p64 (a := Control) (true, 7))

#guard stopped (.branch (.fst state) (.ret state) (.ret other))
#guard !stopped (.branch (.fst other) (.ret state) (.ret other))
#guard !stopped (.branch (.fst state) (.ret other) (.ret state))

-- An inert branch permits stopping even when the skipped body would fault.
#guard match SSA.Range.iterate (a := .prod SSA.flag SSA.word) (t := .p32)
    .first (fun _ _ => .error .divisionByZero) (2^32 - 1) 0 ᵖ[(1, 7)] (#[] : Heap) with
  | .ok (ᵖ[(_, v)], _) => v == 7
  | .error _ => false

end Sys.FlowTests

namespace Sys.DataTests
example : (reprTy Message).lower.leaves =
    [SSA.word, SSA.flag, SSA.word, SSA.word, SSA.word, SSA.word] := by rfl

end Sys.DataTests

namespace Sys.ArrayTests
example : (reprTy (WordArray 4)).lower = SSA.MemRef.vector := rfl

example := compile .p32 (Stream.spec StreamTests.alternate Policy.unrestricted).certify
example := compileOptimized .p64 (Stream.spec StreamTests.alternate Policy.unrestricted).certify optimize

-- State registers must be independent of the scratch allocation.
example : ¬ Nonempty (WordLayout (reprTy Slice)) := by
  rintro ⟨layout⟩
  cases layout

example := compile .p32 (Slice.mapSpec Tables.element Policy.unrestricted).certify
example := compileOptimized .p64 (Slice.mapSpec Tables.element Policy.unrestricted).certify optimize

-- A postcondition that forgets the entire heap cannot justify a
-- subsequent read by the adapter, even for a one-word buffer.
example : ¬ CLI.ReturnsBuffer (fun _ _ _ _ _ => True) := by
  intro ready
  let ρ : Env [.slice] := Env.push (t := .slice) Env.empty ⟨⟨0⟩, 1⟩
  let h : Heap := #[some ⟨1, true, fun _ => some 7⟩]
  have live : (ρ .here).Models h [7] := by
    refine ⟨rfl, ⟨1, true, fun _ => some 7⟩, rfl, rfl, ?_⟩
    intro i hi
    have : i = 0 := by simp at hi; omega
    subst i
    rfl
  obtain ⟨_, _, _, found, _⟩ := ready ρ h [7] #[] [] live trivial
  simp at found

-- Arbitrary Lean functions cannot become native callbacks.
example : True := by
  fail_if_success have _ := CLI.map (fun x : UInt32 => x + 1)
  trivial

example := Sys.Target.MLIR.compile .p32 (Tables.spec 4 ⟨0, by decide⟩).certify
example := Sys.Target.MLIR.compile .p64 (WordArray.tabulateSpec 0 Tables.element false Policy.unrestricted).certify

end Sys.ArrayTests

namespace Sys.Builder.Tests
example := Sys.Target.MLIR.compile .p32 divide.contract.certify

example := Sys.Target.MLIR.compile .p64 scaledSum.contract.certify

example := Sys.Target.MLIR.compile .p32 countUp.contract.certify

end Sys.Builder.Tests

namespace Sys.Loan.Tests
example := Sys.Target.MLIR.compile .p64 checked.certify

end Sys.Loan.Tests

namespace Sys.LinkTests
open LinkExample
example := Sys.Target.MLIR.compile .p32 (remainder.spec Policy.unrestricted remainder.link
  (remainder.agrees_link _)).certify

example : True := by
  fail_if_success have _ := (Sys.Target.MLIR.compile .p64 spec.certify).target.emit "sys_import_remainder"
  trivial

end Sys.LinkTests

namespace Sys.OptimizeTests
example : Compiled .p32 LinkExample.spec.certify :=
  compileOptimized .p32 LinkExample.spec.certify (optimize.thenP optimize)

example : Compiled .p32 originalSpec.certify :=
  compileReplacement .p32 originalSpec.certify (Validate.accept _ candidate)

example : True := by
  fail_if_success
    have _ := compileReplacement .p64 originalSpec.certify (Validate.accept _ x)
  trivial

end Sys.OptimizeTests
