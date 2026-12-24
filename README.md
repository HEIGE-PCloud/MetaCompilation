# MetaCompilation

**A compiler can be worth writing even if it only ever compiles one program.**

Suppose an AI agent can write machine code directly. Why would it still want a programming language?

For the same reason a mathematician introduces a definition halfway through a proof. A good abstraction lets you state a fact once, see which choices matter, and rule out whole families of mistakes. Sometimes the most useful language for solving a problem is one you invent along the way.

MetaCompilation is a research project in Lean 4 about giving people and agents that freedom. Its premise is that **the abstractions we use to reason about a program and the bits we want the machine to execute are independent design choices.**

The goal is a library of reusable parts for building languages, compilers, and proofs of their correctness. The first working application is a [frontend for the Nix store](Nix/README.md). A second library embeds a [small fragment of MLIR](MLIR/README.md) in Lean and requires a safety proof to emit a function. The [Sys language](Sys/README.md) has its own semantics, optimizer and proof automation. Its [first compilation target](Sys/Sys/Target/MLIR.lean) consumes a source certificate and produces verified MLIR.

## What does a path mean?

Consider a build recipe that runs Bash. The builder needs a path to an executable. The build system also needs to know which store object supplies it.

Here are two ways to construct the path using the library in this repository.

```lean
import Nix
open Nix

def tracked (bash : StorePath) : BuildString :=
  nix!"{bash}/bin/bash"

def literal (bash : StorePath) (dir : StoreDir) : BuildString :=
  bash.path dir ++ "/bin/bash"

example (bash : StorePath) (dir : StoreDir) :
    (tracked bash).render dir = (literal bash dir).render dir := by rfl

example (bash : StorePath) :
    (tracked bash).inputs = [.source bash] := by rfl

example (bash : StorePath) (dir : StoreDir) :
    (literal bash dir).inputs = [] := by rfl
```

The paths are identical. Only the first expression remembers where the path came from. Replacing it with the second would preserve every character of the command and could break the build.

**What must stay the same when we change the implementation?** If we define equivalence by comparing rendered strings, Lean can prove the replacement correct. We would have proved the wrong theorem. The specification has to account for the dependency graph too.

## Compilation as computation

An artifact is data. A compiler is a function from one representation to another. Its correctness is a separate claim about the relationship between its input and output.

```lean
def Correct {A B : Type} (compile : A → B) (spec : A → B → Prop) : Prop :=
  ∀ a, spec a (compile a)
```

In Lean, we can define the representations, implement the function, state the claim, and prove it in the same language. We can also write a function that *constructs a compiler* specialized to a particular problem, then prove a theorem about every compiler it produces.

Lean serves as the metalanguage, the language we use to build other languages. A Lean function can enumerate memory layouts, construct a dependency graph, and use a proof to justify a schedule. The generated program might contain just a sequence of loads, arithmetic instructions, and stores. It need never allocate a graph or run a layout search.

For a kernel that runs billions of times, an expensive search during compilation can be a good trade. The author decides which work happens during generation and which operations to represent as data for later execution. A pure, terminating Lean function can describe a server that runs indefinitely, a concurrent operating system kernel, or a build graph.

## What would we give an agent?

Consider a GPU kernel that transposes a matrix. We can specify the result by swapping two indices.

```lean
def transpose {α : Type} {m n : Nat} (a : Fin m → Fin n → α) :
    Fin n → Fin m → α := fun j i => a i j
```

That definition leaves almost every performance decision open. Which thread moves each element? How should threads cooperate through shared memory? What happens when the dimensions are not multiples of the tile size?

Imagine an agent inventing a small language for mapping matrix coordinates to threads and memory locations. It proves that a family of mappings writes each destination exactly once. It can now search that family without repeating the proof for each tile size.

A subtle case arises at the edge of the matrix. A thread with no element to load might still need to participate in a barrier. A proof about coordinates alone says nothing about whether the other threads can proceed. The agent needs a model of synchronization and a separate argument about progress.

An agent should be able to **invent a representation, prove a useful law about it, and use that law to explore implementations**. A language for thread layouts might serve just this kernel. A verified transformation that removes redundant barriers could become part of the next agent's toolkit.

The human sets the contract, the assumptions, and the performance objective. The agent can try existing verified transformations or propose a new algorithm with its own proof. A checker evaluates the evidence against the original contract. Benchmarks on the target hardware tell us which accepted implementation to prefer.

## How far does a proof reach?

The [Sys compiler](Sys/Sys/Target/MLIR/Compile.lean) proves that typed MLIR implements its source contract. The frontend and the IR share [memory and execution models](MetaCompilation/Runtime.lean). Both build independently. The experimental transpose kernel illustrates how the proof obligations change across representations.

```text
Mathematical transpose
        ↓  Which values must appear in the output?
Parallel program
        ↓  Are accesses in bounds, writes race-free, and barriers safe?
MLIR
        ↓  Does lowering preserve those guarantees?
Machine code
```

The [MLIR examples](MLIR/MLIR/Examples.lean) start with a smaller question. When can we free one buffer and still read another? Both arguments can have type `memref<1xi32>`. The proof uses distinct allocation IDs to show that freeing the first leaves the second intact. A [counterexample](MLIR/MLIR/Tests.lean) passes the same allocation twice.

A proof about MLIR ends at MLIR. To make a claim about the executable, we need to verify the remaining transformations, independently validate the final artifact, or explicitly trust the downstream tools. The same question arises when a Lean definition computes a list of bytes and an external process writes a file.

We want to support both proofs about **every input to a compiler** and evidence about **one particular output**. The latter lets an untrusted optimizer use any search strategy it likes, provided we can independently check its result.

For a pure generator with explicit inputs, Lean's reduction rules define the reference result. A fast native implementation could supply candidate bytes together with a certificate. If a verified checker establishes that those bytes equal the reference result, we can leave the native implementation out of the trusted computing base for that claim. We still rely on the proof checker, the permitted axioms, and the specification itself.

Often the relationship we want is *refinement*. A specification can permit many behaviors, and the implementation must stay within those permissions while meeting any progress requirements. A numerical kernel might allow a bounded rounding error. An OS kernel might have to preserve isolation between security domains. A distributed protocol might have to make progress under explicit assumptions about failures and message delivery. Each needs its own semantics. Lean gives us a common language in which to express them.

## What belongs in the library?

This is the central research question. **Which parts of building a verified compiler can we reuse without dictating how the next language works?**

Our approach is to build real applications and extract the parts that carry useful laws across domains. There is no required intermediate representation, backend, or sequence of passes. MLIR is one possible target. A language may also emit machine code directly or produce several related artifacts from one specification.

[Program and Pass](MetaCompilation/Program.lean) are our first reusable pieces. A program pairs an ordinary function with a code generator and a proof that they agree. A pass rewrites code and proves that its meaning is preserved. The [Nix package compiler](Nix/README.md#target-architecture) uses them to fuse output selection and interpolation before emitting Lean source for a specialized evaluator.

In the [Nix frontend](Nix/), the result of registering one derivation can determine the next recipe. [`Nix.Plan`](Nix/Nix/Plan.lean) captures this pattern. The same plan can run against the real Nix store or a deterministic model in a test. Lean proves that interpreting two composed plans agrees with sequencing their interpretations.

In the general evaluator, the [package graph compiler](Nix/Nixpkgs/Graph.lean) schedules the dependencies of the requested packages and emits one shared plan. Lean proves that interpreting this plan agrees with executing the schedule directly. The graph traversal itself is tested against hand-written plans.

The [Darwin bootstrap](Nix/README.md#bootstrap-darwin-from-lean) gives us an independent reference for a concrete output. Lean generates 27 derivations from two binary seeds through the first compiler-equipped environment. A test compares their paths and bytes against a pinned Nixpkgs evaluated in a separate store.

The [stage-1 packages](Nix/README.md#select-pinned-stage-1-packages) extend that comparison to 113 derivations across 26 roots. From the pinned source tree, Lean generates [all 503 derivations of the final Darwin `stdenv`](Nix/README.md#final-darwin-stdenv). An independent comparison checks every store path and byte against Nixpkgs after Lean finishes.

For now, `Plan` belongs to Nix. We will extract a shared abstraction when another application shows which parts of the representation and its laws are useful beyond Nix.

## Try it

Run these commands from the repository root with the [pinned Lean toolchain](lean-toolchain).

```sh
lake build Nix
lake build Nixpkgs
lake build MLIR MLIR.Tests
lake build Sys Sys.Tests
lake build SysMLIR Sys.Target.MLIR.Tests
./Sys/Example/run Gcd 1071 462
lake build
lake test
```

The [Nix eDSL](Nix/Nix.lean), [Nixpkgs package set](Nix/Nixpkgs.lean), [MLIR library](MLIR/README.md) and [Sys frontend](Sys/README.md) build independently. `SysMLIR` builds the compiler that connects Sys to MLIR. Run `lake exe mlirExample` to print a guarded load or `lake exe sysExample sysSearch` to print the output of the Sys compiler. The [standalone examples](Sys/Example/README.md) require MLIR and Clang. The GCD example prints `21`.

To [select and customize packages in Lean](Nix/README.md#use-the-package-set), use the package set API. For an end-to-end example, read the [GNU Hello package definition](Nix/Nixpkgs/Hello.lean) and follow the [Nix build instructions](Nix/README.md). Lean constructs the fetch and build recipes directly. Nix computes the store paths, writes the `.drv` files, and runs the build. The current proofs cover specific properties of plans, dependency tracking, and local validation. JSON encoding and build execution remain outside those proofs.
