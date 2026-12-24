# Proof-carrying MLIR in Lean

Write a typed SSA block, prove that it executes safely under a caller contract,
then emit one MLIR function. The library uses the repository's Lean toolchain
and has no external Lean dependencies.

**Phase 1 complete for the current fragment · M0 complete · Next program is M1, array summation.**
The [execution model](#execution-model) separates safety from termination.
Every current block agrees with its [byte-level evaluation](#byte-addressable-memory).
Phase 2 starts with dynamic memrefs and a loop-carried sum in `scf.for`.
See the [roadmap](#roadmap), the
[program milestones](#program-milestones) and the [verification log](#verification-log).

```sh
lake build MLIR MLIR.Tests mlirExample
.lake/build/bin/mlirExample guarded
```

## A first proof

This function divides two unsigned 32-bit words. Its caller must supply a
nonzero divisor. The second argument has position `there here` in the input
context. Each let binding pushes its result onto the front of that context.

```lean
import MLIR
open MLIR MLIR.Var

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

## What Lean checks

[Syntax](MLIR/Syntax.lean) translates names to [typed variables](MLIR/IR.lean).
The context enforces scope and operand types. The current fragment supports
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
Ownership here controls permission
to free an allocation. There is no general borrow checker yet. The model
does not cover raw pointers, overlapping subviews, concurrency or leaks.
The emitter does not yet support loop instructions.
For now we trust [emission](MLIR/Emit.lean) and the downstream compiler
through executable generation. Phase 7 is deferred.

## Execution model

[Execution.lean](MLIR/Execution.lean) represents a deterministic execution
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
The request type also supports external calls. SSA and the emitter do not
yet include call instructions.

### Byte ranges

[Region.lean](MLIR/Region.lean) describes half-open byte ranges relative to
an allocation ID. `word_valid_iff` connects a four-byte access to the existing
index check after validating the buffer shape. `disjoint_iff` proves the
endpoint test equivalent to having no shared byte. `invalid_after_free`
covers all offsets, including empty ranges. `CanMove` requires two live,
in-bounds ranges of equal length. `CanCopy` additionally requires disjointness.

### Byte-addressable memory

[Bytes.lean](MLIR/Bytes.lean) addresses each byte by allocation ID and offset.
Only heap allocations can be freed explicitly. Leaving a scope invalidates
the stack allocations created since entry. Word accesses assume an aligned
base and check four-byte alignment and bounds. Reading an uninitialized or
poisoned byte as part of a scalar faults in this fragment.

[`ByteHeap.eval_encode`](MLIR/ByteRefinement.lean) proves that for every
current block, input and word heap, running on the encoded bytes gives the
same first fault or the same return value and the encoding of the entire
final heap. This holds for both byte orders. `Verified.eval_bytes` transfers
the safety guarantee to those encoded heaps under the caller's precondition.
The allocation policy proof and the byte encoding proof are separate.

[Transfer.lean](MLIR/Transfer.lean) proves that on encoded heaps, `memmove`
and `memcpy` succeed exactly when `CanMove` and `CanCopy` hold respectively.
A move reads the original source bytes even when the ranges overlap.
It preserves initialization and poison tags and leaves every byte outside
the destination unchanged. A successful copy agrees with a disjoint move.
These transfers and stack scopes are currently available only in Lean.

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
library and calls it on concrete inputs. It assumes the 64-bit expanded
memref calling convention. Faulting inputs run only in the Lean model.

## Roadmap

The goal is a systems programming eDSL whose programs compile to typed MLIR
with a proof of safety. The MLIR library should remain usable on its own.
We define safety independently of automation. A programmer can build a block
first and prove it safe afterwards, or use a builder that supplies proofs as
it goes. Both interfaces must meet the same contract.

The phases group related work. The [milestones](#program-milestones) give
the order in which we exercise it on real programs. Update the checkboxes
and current milestone as work lands. Link the relevant proof or test and
record what ran in the [verification log](#verification-log).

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
- [x] Define [prefix safety, termination, partial correctness, total correctness and refinement](MLIR/Execution.lean). [Prove agreement](MLIR/SmallStep.lean) with the current evaluator.
- [x] Prove the fuel-bounded interpreter sound and complete for finite executions. [Test exhaustion](MLIR/Tests.lean) separately from faults and divergence.
- [x] Model [observable requests, permitted replies and allocation failure](MLIR/Effects.lean). Prove safety equivalence when allocations always succeed.
- [x] Model [byte storage](MLIR/Bytes.lean), allocation IDs and offsets, stack and heap lifetimes, alignment, initialization, poison and both byte orders for the current 32-bit words. [Prove agreement with the word evaluator](MLIR/ByteRefinement.lean).
- [x] Specify [valid memory regions and overlap](MLIR/Region.lean) for indexing, `memcpy` and `memmove`.
- [x] Execute [byte copies and moves](MLIR/Transfer.lean). Prove the overlap rules, tag propagation and preservation outside the destination.

### Phase 2 — MLIR coverage and extensibility

- [ ] Generalize integer widths, target-dependent indices, function signatures and multiple results. Add dynamic, multidimensional and strided memrefs. Introduce pointers, aggregates, floating point and vectors as examples require them.
- [ ] Expand `arith`, `scf` and `memref` first. Support loop-carried values and conditional results usable by later operations.
- [ ] Add `func` calls and modules, then `cf` blocks and branches. Extend into `llvm`, `vector` and `gpu` as their semantics become available.
- [ ] Make operation signatures, region types, semantics, safety lemmas and printing extensible by dialect. Test the design by adding a dialect without editing the SSA core.

### Phase 3 — Compositional verification

- [ ] Derive rules for sequencing, memory operations, branches and calls. Prove verification-condition generation sound against the semantics.
- [ ] Specify function preconditions, postconditions and which memory stays unchanged. Verify callers using those contracts without unfolding callees.
- [ ] Support loop invariants and termination measures. Prove the initialization, preservation and exit obligations separately.
- [ ] Extend automation for symbolic execution, bounds, overflow, initialization and invariants. Leave unsupported cases as readable Lean goals.
- [ ] Verify binary search on arbitrary supported lengths, including absence of a match.

### Phase 4 — Ownership and borrowing

- [ ] Define a resource logic for owned cells, arrays, shared reads and exclusive writes. Prove splitting, framing, transfer and recombination sound.
- [ ] Support lifetimes, reborrowing, partial borrows, slices and returned references.
- [ ] Implement borrowing as a proof-producing tactic. Demonstrate that a manual disjointness proof can discharge obligations for even and odd views of one allocation.
- [ ] Test the rules on a growable vector and a linked list. Explore alternatives such as arenas, memory pools and reference counting.

### Phase 5 — Systems programming eDSL

- [ ] Define source semantics and ergonomic syntax for mutation, control flow, functions, structs, enums, arrays, slices and references.
- [ ] Add methods, generics, pattern matching, iterators and contracts for foreign calls. Use Lean for compile-time computation.
- [ ] Provide a proof-guided builder alongside the separate program and proof interface.
- [ ] Build a small standard library around slices, `Option`, `Box`, `Vec`, a hash map and an allocator.

### Phase 6 — Verified compilation and optimization

- [ ] Prove that source compilation preserves safety and refines the specified behavior under corresponding input contracts.
- [ ] Generalize [Program and Pass](../MetaCompilation/Program.lean) where the effectful model requires it.
- [ ] Verify constant folding, dead-code elimination and common subexpression elimination. Account for faults and observable effects.
- [ ] Prove bounds-check and allocation elimination, loop fusion, vectorization and layout changes under explicit side conditions.
- [ ] Explore translation validation so an independent checker can certify individual outputs from an untrusted optimizer.

### Phase 7 — From MLIR to machine code (deferred)

- [ ] Check that printed MLIR represents the certified block. Track the parser, serializer and compiler components that remain trusted.
- [ ] Verify selected lowering passes and relate their results to a formal LLVM or target ISA model. Evaluate a verified native backend for a useful subset.
- [ ] Benchmark execution time, compilation, proof checking, code size, memory usage and proof automation coverage against comparable implementations.

### Phase 8 — Further research

- [ ] **Concurrency.** Model atomics, memory ordering, synchronization, race freedom and lock-free algorithms.
- [ ] **GPU programming.** Verify indexing, shared memory, barriers, tiling and parallel transformations.
- [ ] **Operating systems.** Explore virtual memory, interrupts, device access, privileged instructions and long-running services.
- [ ] **Agent-generated compilers.** Let agents propose representations, compilers and optimizations. Check proofs against the original specification before benchmarking candidates.

## Program milestones

Each milestone should include an executable example, a Lean safety proof and
an independent check of behavior. Record performance once there is a meaningful
baseline. A milestone can draw on more than one phase.

| ID | Status | Program | What it demonstrates |
| --- | --- | --- | --- |
| M0 | Complete | [Guarded array access](MLIR/Examples.lean) | Typed SSA, explicit faults, safety and a result proof |
| M1 | Next | Array summation | Dynamic lengths, loop-carried values and an invariant |
| M2 | Planned | In-place reversal | Mutation, disjoint accesses and functional correctness |
| M3 | Planned | `memcpy` and `memmove` | Memory regions, overlap and separation |
| M4 | Planned | Binary search | Arithmetic safety, invariants and termination |
| M5 | Planned | Even and odd mutable slices | Borrow automation with an explicit disjointness proof |
| M6 | Planned | Growable vector | Reallocation, ownership transfer and initialized prefixes |
| M7 | Planned | Linked list | Recursive ownership and pointers |
| M8 | Planned | Hash map | Modular proofs of representation invariants |
| M9 | Planned | Memory allocator | Raw storage and abstraction boundaries |
| M10 | Planned | Matrix multiplication | Specialization, optimization and vectorization |
| M11 | Planned | Concurrent queue | Atomics and concurrent ownership |
| M12 | Planned | GPU matrix transpose | Parallel indexing, race freedom and synchronization |

### M1 acceptance criteria

Sum an initialized, contiguous array of 32-bit words for any supported length,
including zero. At the start of iteration `i`, the accumulator should equal
the sum of the first `i` elements modulo 2³².

- [ ] Express the dynamic length and loop in the eDSL and emit MLIR.
- [ ] Prove each read is in bounds and initialized.
- [ ] Prove the entire input heap is unchanged.
- [ ] Prove termination and representability of the final induction variable.
- [ ] Prove the result equals the mathematical sum modulo 2³².
- [ ] Run the lowered program against an independent reference on empty, singleton, wrapping and multi-element inputs.

## Verification log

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
