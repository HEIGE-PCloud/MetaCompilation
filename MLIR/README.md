# Proof-carrying MLIR in Lean

[MLIR](MLIR.lean) is an independent library for building typed intermediate
representations, defining their semantics and proving safety. A caller can
construct a block directly or use this library as a compiler target.

Start with [a guarded load](#a-first-proof), explore the [extensible SSA
interface](#extensible-ssa), or study the [small example compilers](#verified-compilation)
for array folds, pair updates and byte transfers. The [shared execution
model](../MetaCompilation/Runtime.lean) provides typed variables, memory,
index widths and observable requests. Use `open MetaCompilation.Runtime` for shared names such as `Heap` and
`Var`. No source language is required.

```sh
lake build MLIR MLIR.Tests mlirExample
lake exe mlirExample guarded
lake exe mlirExample reverse
python3 MLIR/check.py
```

The library certifies the typed program under its caller contract.
Printing and downstream compilation remain trusted. See the
[checks](#checking-the-implementation), [roadmap](#roadmap) and
[verification log](#verification-log).

## Verified compilation

The following function adds the integer quotients `100 / x` for every nonzero
element. The conditional protects the division, so the caller can pass any
initialized slice, including an empty one. The safety tactic proves this from
the source expression.

```lean
import MLIR.Source.Compile
open MLIR.Source

def guardedSum : Certified (fun _ => True) (fun _ _ => True) where
  program := .fold 0 fun a x => a + .ifZero x 0 (100 / x)
  correct := by fold_safety

#eval IO.print ((compile .p64 guardedSum).target.emit "guarded_sum")
```

Removing the guard leaves a source goal that the current element is nonzero.
[Examples.lean](MLIR/Source/Examples.lean) shows how to satisfy that goal
with a caller contract and an invariant on the remaining elements. Its
`sum` example uses `fold_vc` with a prefix-sum invariant to prove the exact
result. The examples import only the [source language](MLIR/Source/Fold.lean).

The fold compiler supplies two guarantees for every supported program.

- `Compiled.target` packages typed MLIR with a proof of safety. Its caller
  contract combines the source precondition with the [slice representation](MLIR/SSA/Vector.lean).
- `Compiled.refines` proves that the emitted function's Lean model returns
  the source result, satisfies the source postcondition and leaves the
  entire heap unchanged.

[`Expr.lower_correct`](MLIR/Source/Lower.lean) covers nested arithmetic,
register bindings and conditionals. [`Program.lower_correct`](MLIR/Source/Compile.lean)
relates each `scf.for` iteration to one step over the remaining input.
Neither proof imports the handwritten SSA summation example. Folds support
one accumulator, wrapping arithmetic, unsigned division and zero tests.

## In-place reversal

The [mutable source fragment](MLIR/Source/Mutation.lean) visits pairs
of elements from opposite ends of one slice. At iteration `i`, both
expressions see the old values at `i` and `length - 1 - i`. The loop stops
after `length / 2` iterations, leaving an odd middle element untouched.

```lean
import MLIR.Source.MutCompile
import MLIR.Source.Reverse
open MLIR.Source.Mut

def swapPairs : Certified (fun _ => True) (fun _ _ => True) where
  program := .mapPairs fun left right => (right, left)
  correct := by pair_safety

example : swapPairs.program = reverse.program := rfl
#eval IO.print ((compile .p64 reverse).target.emit "reverse_in_place")
```

`pair_safety` proves safety for the swap. [`reverse`](MLIR/Source/Reverse.lean)
also proves the final slice equals `List.reverse` of the input. The invariant
tracks which positions at both ends have their final values. The proof of
`reverseTwice` uses the two function contracts and `List.reverse_reverse`.
It never reasons about the callee's loop or the generated MLIR.

The caller supplies a writable, initialized, contiguous prefix of one live
allocation. The [store rule](MLIR/SSA/Store.lean) preserves all other
allocations, all cells beyond the slice, the capacity and ownership.
The [loop proof](MLIR/Source/PairLower.lean) establishes safe index arithmetic
and composes these facts across iterations. The [compiler](MLIR/Source/MutCompile.lean)
preserves the same guarantees across sequential calls, passing the updated
heap to each callee. Arbitrary subviews and multiple mutable arguments
remain outside this fragment.

## Byte transfers

[`Source.Bytes`](MLIR/Source/Bytes.lean) describes a transfer between two
byte ranges. Both must be live, in bounds and the same length. A zero-length
range may start at the end of its allocation. The destination must be writable.

- `memmove` accepts overlapping ranges. Each destination byte must match
  the source byte from **before** the move.
- `memcpy` also requires disjoint ranges. Different allocations suffice.
  In one allocation, proving that one range ends where the other begins
  also works.

```lean
import MLIR.Source.ByteCompile
open MLIR.Source.Bytes

def copyRight : Certified (fun m dst src =>
    CanMove m dst src ∧ src.limit ≤ dst.offset) where
  program := .memcpy
  safe := by transfer_safety

#eval IO.print ((compile .p64 copyRight).target.emit "copy_right")
```

The source tactic can use endpoint inequalities or distinct allocation
identities. A programmer can also supply the source separation proof directly.
[`Program.lower_success_iff`](MLIR/Source/ByteCompile.lean) proves the source
conditions are necessary and sufficient for success in the generated SSA
model on representable inputs with a common length.

The [LLVM dialect operations](MLIR/SSA/ByteOps.lean) compute two byte pointers
and invoke the nonvolatile copy or move intrinsic. The compiler proves that
transfers preserve every byte observation outside the destination, allocation
identities, sizes and storage classes. Raw transfers preserve uninitialized
and poisoned bytes without interpreting them as scalars. These tag guarantees
are about the Lean model. The native checks use initialized data.

The native arguments in order are destination base pointer, destination byte
offset, source base pointer, source byte offset and byte count. Two ranges in
one allocation use the same base pointer. Callers must supply valid pointers
and respect the contract. Both range endpoints must fit the nonnegative
signed range of the selected index width. The emitted functions do not check
these conditions at runtime.

## Array summation

[Sum.lean](MLIR/SSA/Sum.lean) is the original handwritten backend example.
The [compiler tests](MLIR/Source/Tests.lean) check that lowering the source
sum produces this same program. The SSA loop passes the previous
sum into each iteration and returns the initial zero for an empty vector.

```lean
import MLIR.SSA.Sum
open MLIR.SSA

def sumWords : Block t [MemRef.vector] [word] :=
  ssa% (a : MemRef.vector) {
    let (lo) := (Arith.index 0) ();
    let (step) := (Arith.index 1) ();
    let (n) := (MemRef.dim [none]) (a, lo);
    let (zero) := (Arith.const 32 0) ();
    let (sum) := for i in lo:n:step with (acc := zero) {
      let (x) := (MemRef.load [none]) (a, i);
      let (next) := (Arith.binary .add 32) (acc, x);
      return (next)
    };
    return (sum)
  }

example : sumWords (t := t) = Sum.program := rfl
#eval IO.print ((Sum.checked .p64).emit "array_sum")
```

`Sum.Input` requires a live contiguous vector whose initialized prefix contains
the input list. Its length must fit the buffer, and the allocation's byte size
must fit a signed target index. Capacities in the shared heap are 32-bit
word counts. The proof works for any supported length on either target.

- `VectorRep.bound` and `VectorRep.index` cover the last increment and the conversion
  from mathematical indices. `VectorRep.load` proves each read succeeds.
- `invariant` tracks the sum of the first `i` elements modulo 2³² while the
  remaining iteration count decreases to zero.
- `correct` proves the actual function returns that sum with the **entire
  original heap**. `checked` packages this result as a safety certificate.

## Extensible SSA

The [core](MLIR/SSA/Core.lean) types operands, result lists and nested region
signatures. A region can capture outer values. Its local bindings stay inside.
The [named syntax](MLIR/SSA/Syntax.lean) elaborates to these same blocks.
An operation is an ordinary Lean term, so adding one needs no parser change.

| Example argument | What runs |
| --- | --- |
| `sum`, `sum32` | The source sum compiled with 64-bit or 32-bit indices |
| `foldGuarded`, `foldDivide` | Source division guarded by a conditional or a nonzero input contract |
| `reverse`, `reverse32` | In-place reversal with 64-bit or 32-bit indices |
| `reverseTwice` | Two calls on the same mutable slice, restoring the original contents |
| `memcpy`, `memcpy32` | Non-overlapping byte copies with 64-bit or 32-bit offsets and lengths |
| `memmove`, `memmove32` | Overlap-safe byte moves with 64-bit or 32-bit offsets and lengths |
| `weighted` | A private two-result function with typed block arguments, both branch forms, a value-producing `scf.if` and wrapping `i16` arithmetic |
| `read2d` | A load from a rank-two dynamic memref with a runtime offset and strides |
| `popcount` | The [math dialect extension](MLIR/SSA/Math.lean) defining `math.ctpop`, its semantics, printing and correctness lemma |

[Integer arithmetic](MLIR/SSA/Arith.lean) includes signed and unsigned
extension, truncation, signed and unsigned quotient and remainder, and both
logical and arithmetic shifts. Signed division rounds toward zero. The model
rejects the minimum signed value divided by −1 for both signed operations.
An excessive shift count produces poison. `Arith.shift_mod` proves that
reducing the count modulo the width first avoids this fault when the width
fits in the register. Remainder by zero is a separate fault.

`Verified.emitPairDefs` renders two certified functions with distinct
public names. Both use the same symbol table so private callees receive
fresh names and repeated imports are emitted once.

[Functions](MLIR/SSA/Func.lean) support forward `cf` branches, ordinary calls
and bounded self-recursion. An ordinary call carries its definition, which
is emitted as a fresh private function. `SSA.recursiveCall depth build` gives
the builder a typed operation for invoking the same function. The evaluator
faults on entry with no frames left. The printer emits one function with
direct calls to its private symbol. The bound has no runtime representation.
The safety proof rules out depth exhaustion in the model. As with other
calls, the native stack must accommodate the program's call chain.
[Structured loops](MLIR/SSA/SCF.lean) carry multiple values and support
nonnegative bounds and positive steps. [Memrefs](MLIR/SSA/MemRef.lean) hold
`i32` elements. The layout check admits contiguous storage and a conservative
subset of positive strides, including padding and axis permutations.

`SSA.Verified` requires a successful evaluation for every input satisfying
the entry contract, including all reachable calls. These programs terminate
by construction. Blocks and their callees share one heap representation.
Folds and pair updates use the word heap. Transfers use the byte heap.
Raw tagged transfers still use their own source fragment.
Phase 1's small-step and byte equivalence theorems currently
apply only to the original `MLIR.Block` language. Each dialect's semantics
defines what its proof means. We trust its assembly printer, the surrounding
emitter and downstream compilation. No precondition checks are inserted.

## A first proof

This function divides two unsigned 32-bit words. Its caller must supply a
nonzero divisor. The second argument has position `there here` in the input
context. Each let binding pushes its result onto the front of that context.

```lean
import MLIR
open MLIR MetaCompilation.Runtime MetaCompilation.Runtime.Var

def divide := mlir% (x : .i32, y : .i32) {
  let q := divu x y;
  return q
}

def nonzero : Pre [.i32, .i32] := fun ρ _ => ρ (there here) ≠ 0

def checked : Verified nonzero where
  code := divide
  safe := by
    unfold nonzero divide
    mlir_safety

#eval IO.print (checked.emit "divide")
```

`mlir_safety` unfolds the evaluator, simplifies SSA lookups and applies known
facts about the heap and inputs. It leaves any remaining goals in Lean.
[Examples.lean](MLIR/Examples.lean) shows how to prove a guarded load correct
by splitting on the index, and how to supplement `mlir_safety` with a heap
lemma for a store followed by a load.

| Example argument | Result | Caller obligations in the model |
| --- | --- | --- |
| `read` | Element at the supplied index | Live buffer of 16 words, index below 16, selected cell initialized |
| `guarded` | Element for indices below 16, zero otherwise | Live buffer of 16 initialized words, any 64-bit index |
| `add` | Sum modulo 2³² | Any two 32-bit words |
| `quotient` | Unsigned integer quotient | Nonzero divisor |
| `roundTrip` | Original argument via a temporary allocation | Any 32-bit word |
| `release` | Free the first buffer and read the second | Distinct live one-word allocations, first owned, second initialized |

## What Lean checks in the original fragment

[Syntax](MLIR/Syntax.lean) translates names to [typed variables](MLIR/IR.lean).
The context enforces scope and operand types. The original fragment supports
`i1`, `i32`, 64-bit `index`, static one-dimensional `memref<Nxi32>`, constants,
wrapping addition, unsigned division and comparison, allocation, deallocation,
loads, stores, and tail-position `scf.if`. Functions return one `i32`.

[Evaluation](MLIR/Semantics.lean) is deterministic and terminates for this
fragment. References identify whole allocations. Aliases share an ID.
A freed ID is never reused. A missing cell in a live allocation is
uninitialized. The evaluator rejects invalid references, shape mismatches,
out-of-bounds accesses, uninitialized reads, deallocation of borrowed
buffers and zero divisors.

[Safety](MLIR/Safety.lean) rules out faults on every finite execution prefix
from an input and heap satisfying the contract. For the current terminating
blocks, `safe_iff` proves this is equivalent to returning a value and a final
heap. A `Triple` also constrains that result. `Verified.emit` requires a proof
of safety. Its output contains no runtime check for the precondition. As with any conditional theorem,
an unsatisfiable precondition gives a vacuous guarantee.

The contract used by `Verified.emit` assumes well-formed, aligned, contiguous
MLIR descriptors on a 64-bit target and [successful allocation](#observable-requests).
Ownership in the original fragment controls permission
to free an allocation. The original fragment does not cover raw pointers, overlapping
subviews, concurrency or leaks.
The original `mlir%` syntax has no loop instructions.
For now we trust [emission](MLIR/Emit.lean) and the downstream compiler
through executable generation. Phase 7 is deferred.

## Execution model

[Execution.lean](../MetaCompilation/Runtime/Execution.lean) represents a deterministic execution
as a total step function. Each instruction produces a successor, a normal
return or an explicit fault. `Machine.Finishes` records a finite sequence of
steps ending in either kind of outcome. No rule allows a stuck state.

| Observation | Meaning |
| --- | --- |
| `run n s = none` | The first `n` instructions used up the budget. Future behavior is unknown. |
| `run n s = some (.ok (v, h))` | The program returned `v` with heap `h`. |
| `run n s = some (.error f)` | The execution reached fault `f`. |
| `Safe s` | No budget exposes a fault. |
| `Diverges s` | Every finite budget runs out. |

`finishes_iff` connects finite derivations with the executable runner in both
directions. `run_mono` proves that increasing the budget preserves an observed
outcome. `PartialCorrect` adds a postcondition to safety for all normal returns.
`TotalCorrect` also requires a normal return. For a safe source, `Refines`
requires the target to be safe and agree on returns in both directions,
including the final heap. This preserves divergence. Comparing whole heaps
is deliberately strict for now.

[SmallStep.lean](MLIR/SmallStep.lean) steps through the typed SSA block,
environment and heap. `Frame.finishes_iff_eval` proves agreement with
`Block.eval` on the exact result or fault for every block. Both interpreters
share the primitive operations. `wp_iff_totalCorrect` and `safe_iff_triple`
let existing weakest-precondition proofs establish the new safety contract.

The [counter](MLIR/Examples.lean) feeds the result of a wrapping increment
back into its next iteration. Lean proves that it diverges safely for every
initial value and heap. In [the repeated release test](MLIR/Tests.lean),
the first four instructions also exhaust the budget. Instruction five frees
the same allocation again and faults. Both examples use `Machine.loop` to
drive blocks in Lean. Neither adds a loop to the emitted MLIR dialect.

### Why small steps

| Representation | Return | Fault | Safe infinite counter |
| --- | --- | --- | --- |
| Small steps | Finite path to a value | Finite path to an error | Invariant preserved on every restart |
| [Interaction trees](https://arxiv.org/abs/1906.00046) | Return node | Explicit error result or event | Unbounded sequence of silent steps |
| [Choice trees](https://arxiv.org/abs/2211.06863) | Return node | Error on any permitted branch | Every permitted path keeps advancing safely |

The comparison is conceptual. We implemented small steps because they let
us reuse the operation evaluator, inspect individual instructions and prove
the interpreter correspondence by induction.

### Observable requests

[Effects.lean](MLIR/Effects.lean) lets the machine ask the environment for
a reply. A policy specifies which replies are permitted given the event
history and supplies at least one permitted reply for every request.
`System.Safe` rules out faults for every permitted handler and fuel budget.
The history remains available on fault or fuel exhaustion.

The SSA machine requests permission before allocating. A refusal produces
`allocationFailed`. When every request succeeds, `Frame.run_reliable` proves
that the outcome agrees with the deterministic machine at every fuel budget,
and `Frame.safe_reliable` proves the two safety predicates equivalent.
[`roundTrip_requires_allocation`](MLIR/Examples.lean) shows why that assumption
matters. A handler that refuses the first allocation can fault in one step.
The request type also supports external calls. Phase 2 handles internal
calls directly. The heap-carrying external request remains a model-only feature.

### Byte ranges

[Region.lean](../MetaCompilation/Runtime/Region.lean) describes half-open byte ranges relative to
an allocation ID. `word_valid_iff` connects a four-byte access to the existing
index check after validating the buffer shape. `disjoint_iff` proves the
endpoint test equivalent to having no shared byte. `invalid_after_free`
covers all offsets, including empty ranges. `CanMove` requires two live,
in-bounds ranges of equal length. `CanCopy` additionally requires disjointness.

### Byte-addressable memory

[Bytes.lean](../MetaCompilation/Runtime/Bytes.lean) addresses each byte by allocation ID and offset.
Only heap allocations can be freed explicitly. Leaving a scope invalidates
the stack allocations created since entry. Word accesses assume an aligned
base and check four-byte alignment and bounds. Reading an uninitialized or
poisoned byte as part of a scalar faults in this fragment.

[`ByteHeap.eval_encode`](MLIR/ByteRefinement.lean) proves that for every
original `MLIR.Block`, input and word heap, running on the encoded bytes gives the
same first fault or the same return value and the encoding of the entire
final heap. This holds for both byte orders. `Verified.eval_bytes` transfers
the safety guarantee to those encoded heaps under the caller's precondition.
The allocation policy proof and the byte encoding proof are separate.

[Transfer.lean](../MetaCompilation/Runtime/Transfer.lean) proves that on encoded heaps, `memmove`
and `memcpy` succeed exactly when `CanMove` and `CanCopy` hold respectively.
A move reads the original source bytes even when the ranges overlap.
It preserves initialization and poison tags and leaves every byte outside
the destination unchanged. A successful copy agrees with a disjoint move.
[Byte transfers](#byte-transfers) now compile from source. Stack scopes
remain available only in Lean.

## Checking the implementation

`lake build MLIR.Tests` checks [positive and negative examples](MLIR/Tests.lean)
at elaboration time. The repository's `lake test` imports those checks too.
The tests include an explicit proof that the unguarded read fails the
guarded read's contract.

With Python 3, Clang, `mlir-opt` and `mlir-translate` on PATH, run the optional
native check from the repository root.

```sh
python3 MLIR/check.py
# Or supply the MLIR tools through Nix
nix shell nixpkgs#llvmPackages.mlir -c python3 MLIR/check.py
```

[check.py](check.py) lowers each example to LLVM IR, compiles it as a shared
library and calls it on concrete inputs. The host uses 64-bit pointers.
Examples ending in `32` explicitly set 32-bit indices in each conversion pass.
When compiling separately, match the index width printed in the module
comment. The comment alone does not configure the toolchain.
Faulting inputs run only in the [Lean checks](MLIR/SSA/Tests.lean).

## Roadmap

### Phase 0 — Proof of concept (complete)

- [x] Encode typed SSA operands, scoped bindings and branches in [IR.lean](MLIR/IR.lean).
- [x] Elaborate named `mlir%` syntax into typed blocks in [Syntax.lean](MLIR/Syntax.lean).
- [x] Execute blocks against a heap with explicit faults in [Semantics.lean](MLIR/Semantics.lean).
- [x] Define `wp`, `Triple`, `Safe` and `Verified`. Prove `safe_iff` and provide an initial [safety tactic](MLIR/Safety.lean).
- [x] Require a safety proof for [MLIR emission](MLIR/Emit.lean) and exercise both automatic and manual proofs in [Examples.lean](MLIR/Examples.lean).
- [x] Prove the guarded load returns the specified result without modifying memory. Exhibit a [counterexample](MLIR/Tests.lean) to the same safety contract for the unguarded load.
- [x] Exercise every supported operation in [native examples](check.py) and every modeled fault in [Lean tests](MLIR/Tests.lean).

### Phase 1 — Execution and memory semantics (complete for the current fragment)

- [x] [Compare execution models](#why-small-steps) on a return, a fault and a safe infinite loop. Choose small steps for the deterministic fragment.
- [x] Define [prefix safety, termination, partial correctness, total correctness and refinement](../MetaCompilation/Runtime/Execution.lean). [Prove agreement](MLIR/SmallStep.lean) with the current evaluator.
- [x] Prove the fuel-bounded interpreter sound and complete for finite executions. [Test exhaustion](MLIR/Tests.lean) separately from faults and divergence.
- [x] Model [observable requests, permitted replies and allocation failure](MLIR/Effects.lean). Prove safety equivalence when allocations always succeed.
- [x] Model [byte storage](../MetaCompilation/Runtime/Bytes.lean), allocation IDs and offsets, stack and heap lifetimes, alignment, initialization, poison and both byte orders for the current 32-bit words. [Prove agreement with the word evaluator](MLIR/ByteRefinement.lean).
- [x] Specify [valid memory regions and overlap](../MetaCompilation/Runtime/Region.lean) for indexing, `memcpy` and `memmove`.
- [x] Execute [byte copies and moves](../MetaCompilation/Runtime/Transfer.lean). Prove the overlap rules, tag propagation and preservation outside the destination.

### Phase 2 — MLIR coverage and extensibility (complete for the sequential fragment)

- [x] Generalize [integer widths, target indices, signatures and multiple results](MLIR/SSA/Core.lean). Support [dynamic, multidimensional and strided memrefs](MLIR/SSA/MemRef.lean).
- [x] Expand [arithmetic](MLIR/SSA/Arith.lean), [structured control flow](MLIR/SSA/SCF.lean) and memory operations. Support loop-carried values and conditional results used by later operations.
- [x] Add [modules, internal calls, typed blocks and branches](MLIR/SSA/Func.lean). Exercise them together in [weighted](MLIR/SSA/Examples.lean).
- [x] Make operation signatures, region types, semantics, safety lemmas and printing extensible by dialect. Add [math.ctpop](MLIR/SSA/Math.lean) through the public interface.

M3 adds allocation-relative byte pointers and a small LLVM dialect fragment.
Add further pointer operations, aggregates, floating point and vectors as
programs need them. Extend into `vector` and `gpu` as their semantics become available.

### Phase 3 — Example compilers (complete)

- [x] [Compile array summation](MLIR/Source/Compile.lean) from a source contract and loop invariant. Derive target safety and refinement without invoking the example-specific `Sum.correct` proof.
- [x] Prove [verification conditions for scalar expressions and folds](MLIR/Source/Fold.lean) sound. Separate initialization, preservation and exit. Use the remaining slice length as the termination measure.
- [x] Add mutable slice updates, prove a [store rule](MLIR/SSA/Store.lean) that preserves unaffected cells and compile [M2 in-place reversal](MLIR/Source/Reverse.lean) with source-level proofs.
- [x] Verify [composition of single-slice calls](MLIR/Source/MutCompile.lean) and prove that calling reversal twice restores the input using only the source contracts.
- [x] Check pair updates with `pair_safety` and [test unsafe division](MLIR/Source/MutTests.lean). Prove soundness of initialization, preservation and exit obligations for the pair loop.
- [x] Compile [M3 byte copies and moves](MLIR/Source/ByteCompile.lean). Check disjointness with `transfer_safety` and prove snapshot semantics, preservation outside the destination and exact index conversion.

### Phase 7 — From MLIR to machine code (deferred)

- [ ] Check that printed MLIR represents the certified block. Track the parser, serializer and compiler components that remain trusted.
- [ ] Verify selected lowering passes and relate their results to a formal LLVM or target ISA model. Evaluate a verified native backend for a useful subset.
- [ ] Benchmark execution time, compilation, proof checking, code size, memory usage and proof automation coverage against comparable implementations.

## Verification log

### Execution state in structured control flow

- Arithmetic, `scf.if` and counted ranges accept the same state parameter
  as typed SSA blocks and calls. Their renderers are unchanged.
- [SSA tests](MLIR/SSA/Tests.lean) thread a counter through three iterations
  and verify that only the selected branch increments it.

### Independent library

- The library, tests and emitter build without any frontend checkout.
  The native suite exercises 20 entry points. Shared memory, effects
  and machine semantics now live under [Runtime](../MetaCompilation/Runtime).

### 2026-12-24 — Phase 3 byte transfers and M3

- `lake build MLIR.Tests mlirExample`, `lake build` and `lake test` passed.
  [Lean checks](MLIR/Source/ByteTests.lean) cover overlap, one-past-end empty
  ranges, dead allocations, offset and endpoint overflow, uninitialized and
  poisoned bytes, and rejection of a copy with only a move contract.
- `#print axioms` on the transfer certificates and key lowering and preservation
  proofs reported only `propext`, `Classical.choice` and `Quot.sound` across the checks.
- All twenty entries in [check.py](check.py) passed on arm64 Darwin. For
  each index width the harness compared 625 copies and 770 moves with Python
  snapshots for ranges within one or two nine-byte buffers. Overlapping
  nonempty copies were excluded from native execution.

### 2026-12-24 — Phase 3 mutable slices and M2

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all
  sixteen entries in `python3 MLIR/check.py` passed locally on arm64 Darwin.
  All four Lean snippets in this README compiled.
- `#print axioms` on the store, lowering, compiler and reversal proofs reported
  only `propext`, `Classical.choice` and `Quot.sound` across the checks.
- [Lean checks](MLIR/Source/MutTests.lean) cover an odd middle element,
  simultaneous reads before writes, division by zero, the untouched buffer
  suffix and an unrelated allocation.
- [Native checks](check.py) compare both index widths with Python reversal
  on empty, singleton, odd and even slices, check two sentinel words after
  every slice and exercise two sequential calls.

### 2026-12-24 — Phase 3 verified fold compiler

- `lake build MLIR.Tests mlirExample`, `lake build` and `lake test` passed.
  [Source tests](MLIR/Source/Tests.lean) cover a zero-divisor counterexample,
  the translated caller contract, nested expressions across a branch and
  agreement with the handwritten SSA sum.
- `#print axioms` reported only `propext` and `Quot.sound` for the compiler,
  expression and loop lowering, verification conditions and the three source certificates.
- `python3 MLIR/check.py` passed for all thirteen entries on arm64 Darwin,
  including the generated sum at both index widths and both division examples.

### 2026-12-24 — Phase 2 and M1 complete

- `lake build MLIR.Tests`, `lake build` and `lake test` passed locally.
  The [new checks](MLIR/SSA/Tests.lean) include invalid SSA bindings,
  bad branch arguments, out-of-bounds and uninitialized loads, malformed
  layouts, final increment overflow, allocation and release, and callee faults.
- `#print axioms` on `Sum.correct`, the four example certificates,
  `MemRef.load_ok`, `Math.ctpop_correct` and `SCF.loop_unit` reported only
  `propext` and `Quot.sound` across the checks.
- [Native checks](check.py) passed for all eleven entries on arm64 Darwin
  with MLIR 21.1.8. Both index widths matched Python's sum modulo 2³² on
  empty, singleton, wrapping and longer lists. The input bytes were unchanged.
  Both branch paths, padded and transposed layouts and population counts
  also matched their references.

### 2026-12-24 — Phase 1 byte memory and observable requests

- `lake build MLIR.Tests`, `lake build` and `lake test` passed locally.
  The inspected byte encoding, transfer, scope and allocation proofs used
  only `propext`, `Classical.choice` and `Quot.sound` across the checks.
- Local Lean examples exercised byte order, misalignment, overlapping moves,
  rejected copies, uninitialized and poisoned bytes, scope exit and a call handler.
- `python3 MLIR/check.py` passed for all six existing emitted functions with
  MLIR 21.1.8 and Apple Clang 21 on arm64 Darwin. This checks the existing
  emission path. Byte transfers and handler choices were checked in Lean.

### 2026-12-24 — Phase 1 execution and byte ranges

- `lake build MLIR MLIR.Tests mlirExample`, `lake build` and `lake test` passed locally.
  The proofs cover all existing SSA blocks, the infinite counter and byte-range bounds,
  disjointness and deallocation. The inspected execution and memory theorems used
  only `propext`, `Quot.sound` and `Classical.choice` across the checks.
- `python3 MLIR/check.py` passed for all six emitted functions on arm64 Darwin.
  The new loop and region checks run in Lean.

### 2026-12-24 — Phase 0 and M0 complete

- **Lean 4.36.0.** `lake build MLIR MLIR.Tests mlirExample`, `lake build` and `lake test` passed locally.
  [`guarded_correct`](MLIR/Examples.lean) covers every 64-bit index under the initialized-buffer contract and proves heap preservation.
  [`roundTrip_correct`](MLIR/Examples.lean) covers every 32-bit input.
  `#print axioms` on both theorems, `safe_iff` and the six verified examples reported only `propext` and `Quot.sound` across the checks.
- **Native execution.** `python3 MLIR/check.py` passed on arm64 Darwin with MLIR 21.1.8 and Apple Clang 21.0.0.
  All six examples lowered to LLVM IR and ran on concrete inputs, including large unsigned indices and wrapping addition.
  These checks exercise the printer, ABI and compiler. The Lean proofs end at the modeled operations.
