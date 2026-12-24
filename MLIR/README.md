# Proof-carrying MLIR in Lean

Write a typed SSA block, prove that it executes safely under a caller contract,
then emit one MLIR function. The library uses the repository's Lean toolchain
and has no external Lean dependencies.

**Phase 0 complete · M0 verified locally · Next up is M1, array summation.**
The next design decision is how to represent executions that may run forever
and distinguish them from faults. See the [roadmap](#roadmap), the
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

[Safety](MLIR/Safety.lean) is a property of the program independent of the
tactic. The theorem `safe_iff` says that every input and heap satisfying
the precondition yield a value and a final heap. A `Triple` also constrains
that result. `Verified.emit` requires a proof of safety. Its output contains
no runtime check for the precondition. As with any conditional theorem,
an unsatisfiable precondition gives a vacuous guarantee.

The model assumes well-formed, aligned, contiguous MLIR descriptors on a
64-bit target and successful allocation. Ownership here controls permission
to free an allocation. There is no general borrow checker yet. The model
does not cover raw pointers, overlapping subviews, concurrency, leaks, loops,
or arbitrary MLIR operations. The [printer](MLIR/Emit.lean) and downstream
compiler are outside the proof.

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

### Phase 1 — Execution and memory semantics

- [ ] Compare a small-step relation, interaction trees and choice trees on a terminating program, a fault and a safe infinite loop. Decide how to expose external calls, observable effects, nondeterminism and allocation failure.
- [ ] Define safety for all permitted execution prefixes. Separate termination, partial correctness, total correctness and refinement. Prove agreement with the current evaluator on the terminating fragment.
- [ ] Keep an executable interpreter and prove how its results relate to the reference semantics. Treat fuel exhaustion separately from a program fault.
- [ ] Model byte-addressable storage, allocation identities and provenance, lifetimes, alignment, initialization, offsets, stack and heap allocation, poison and target layout. Connect whole-buffer operations to this model.
- [ ] Specify valid memory regions and overlap for indexing, `memcpy` and `memmove`.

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

### Phase 7 — From MLIR to machine code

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

### 2026-12-24 — Phase 0 and M0 complete

- **Lean 4.36.0.** `lake build MLIR MLIR.Tests mlirExample`, `lake build` and `lake test` passed locally.
  [`guarded_correct`](MLIR/Examples.lean) covers every 64-bit index under the initialized-buffer contract and proves heap preservation.
  [`roundTrip_correct`](MLIR/Examples.lean) covers every 32-bit input.
  `#print axioms` on both theorems, `safe_iff` and the six verified examples reported only `propext` and `Quot.sound` across the checks.
- **Native execution.** `python3 MLIR/check.py` passed on arm64 Darwin with MLIR 21.1.8 and Apple Clang 21.0.0.
  All six examples lowered to LLVM IR and ran on concrete inputs, including large unsigned indices and wrapping addition.
  These checks exercise the printer, ABI and compiler. The Lean proofs end at the modeled operations.
