# MetaCompilation

**Compilation as computation in dependent type theory.**

MetaCompilation is a proposed general-purpose framework in Lean 4 for defining languages, specifying semantics, composing transformations, and generating artifacts through pure, dependently typed computation.

The objective is to maximize **expressiveness, control over generated artifacts, and achievable target performance**, while minimizing the trusted computing base. Familiar syntax, a shallow learning curve, and fast compilation are secondary objectives.

There is no privileged object language, intermediate representation, or backend. Machine code, MLIR, HTML, Markdown, Nix expressions, hardware descriptions, and other structured artifacts are all potential targets.

> **Status** — Research prototype. The Nix frontend below is implemented. The broader framework interfaces and compiler examples are design sketches.

## Library and first application

[MetaCompilation](MetaCompilation/) contains the domain-independent Lean library. Its first abstraction, [Plan](MetaCompilation/Plan.lean), describes pure programs of requests with continuations. The library proves that interpreting composed plans respects sequencing. Build it independently with `lake build MetaCompilation`.

[Nix](Nix/README.md) is a separate Lake target in this workspace. It specializes `Plan` to build recipes, models store derivations, and registers them directly through Nix. Its first package is [GNU Hello](Nix/Examples/Hello.lean). Run `lake build` and `lake test` from the repository root to build the project and run the daemon-free tests.

## Motivation

Conventional programming languages must reconcile high-level abstraction, runtime representation, metaprogramming, and efficient execution within a single language and compiler. MetaCompilation separates these concerns.

Lean is the metalanguage. Its types, functions, inductive families, pattern matching, and proofs describe and construct artifacts. The generated artifact has its own semantics and execution model, if any.

The entire Lean computation is the generation stage. There is no need for a dedicated `comptime` construct, nor is there a requirement for generated programs to inherit Lean's runtime, memory model, or type representations.

A generated kernel may use explicit memory management, SIMD, or hardware-specific instructions. A generated document may contain no executable code at all. Both are results of the same general pattern: computation over structured representations.

## Core idea

A compiler, at its simplest, is a function between representations:

```lean
universe u v

abbrev Compiler (A : Type u) (B : Type v) := A → B
```

Its correctness specification is independent of its implementation:

```lean
structure VerifiedCompiler
    (A : Type u) (B : Type v)
    (Correct : A → B → Prop) where
  compile : A → B
  sound : ∀ a, Correct a (compile a)
```

The relation `Correct` is chosen by the domain. It may express semantic preservation, refinement, memory safety, numerical error bounds, structural validity, or any other relevant property.

Compiler passes can be ordinary Lean functions. Their composition is ordinary function composition. Domain-specific transformations can introduce additional structure and invariants without changing the fundamental model.

A conceptual compilation pipeline is simply:

```lean
def artifact :=
  source
    |> specialize config
    |> optimize
    |> lower
    |> encode
```

No particular sequence of passes is mandatory. A single specification may produce multiple mutually consistent artifacts, and a pipeline may branch, combine representations, or target multiple backends.

## Design principles

- **Generality.** No mandatory universal IR, computational model, effect system, or backend. Domain-specific abstractions should be expressible as libraries.
- **Expressiveness first.** Reuse Lean's dependent types, inductive types, higher-order functions, type classes, elaboration, and proof machinery rather than artificially restricting the metalanguage.
- **Explicit staging.** Ordinary Lean computation happens during generation. Object-language computations are represented as data. Meta-level abstractions need not survive into the generated artifact.
- **Performance ceiling.** The framework should permit direct control over representation, layout, instructions, scheduling, and specialization. It should not impose a runtime abstraction cost or promise automatically optimal code.
- **Purity and totality.** The trusted computational core consists of terminating, reducible definitions with explicit inputs. It does not depend on IO, unsafe execution, or noncomputable definitions to construct artifacts.
- **Compositionality.** Languages, semantics, interpretations, and transformations should compose. Algebraic and categorical structures are useful where they expose genuine laws, not compulsory abstractions.
- **Optional verification.** Users may introduce machine-checked guarantees at the granularity their application requires. Generating an artifact alone does not imply that its semantics have been verified.
- **Minimal trust.** Correctness should not require trusting the native Lean compiler or an external optimization pipeline when the relevant results can instead be independently checked.

The project accepts conceptual complexity where it buys expressive power or control. It does not seek accidental complexity, unnecessary boilerplate, or poor compositionality.

## Architecture

```text
                  Lean 4
        Types · Functions · Proofs
                       │
                       ▼
              MetaCompilation
    Representations · Semantics · Passes
                       │
          ┌────────────┼────────────┐
          ▼            ▼            ▼
       Compute      Documents      Build
        DSLs          DSLs          DSLs
          │            │            │
          ▼            ▼            ▼
    MLIR / Assembly  HTML / MD      Nix
```

The framework is intended to provide reusable mechanisms for defining typed representations, binding and scope, interpretation, rewriting, specialization, pass composition, and correctness proofs. These mechanisms should be independently usable rather than requiring every language to adopt the same architecture.

Lean's type system can enforce object-language invariants through indexed inductive types. For example, the following hypothetical scalar DSL makes mixed-type addition unrepresentable:

```lean
inductive ScalarTy where
  | i32
  | f32

inductive Code : ScalarTy → Type where
  | int   : Int32 → Code .i32
  | float : Float32 → Code .f32
  | addI  : Code .i32 → Code .i32 → Code .i32
  | addF  : Code .f32 → Code .f32 → Code .f32
```

The constructors encode typing rules; Lean checks their use. More sophisticated DSLs can encode contexts, resource permissions, tensor shapes, and proof obligations. Runtime control flow, binding, and memory safety must still be modelled explicitly in the object language.

## Compilation by reduction

The foundational execution model is logical computation, not native execution of a metacompiler binary.

A pure Lean definition computes an artifact as data. For example:

```lean
-- x86-64: mov eax, 42; ret
-- These bytes assume the usual little-endian instruction encoding.
def artifactBytes : List UInt8 :=
  [0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]

#reduce artifactBytes
```

A more substantial definition could construct the same bytes through instruction selection, register allocation, and machine-code encoding. A proof can establish properties of that computation or of the resulting byte sequence.

The intended verification model is to establish that a concrete artifact equals the result of the logical computation, or that it satisfies a separately specified correctness relation.

```text
Pure specification + generator
              │
              ▼
       Logical computation
              │
              ▼
       Artifact as data
              │
              ▼
       Serialized artifact
```

Native Lean execution may be used as an **untrusted accelerator**. Its output is a candidate, not an authority. An independent checker can validate the candidate through definitional equality, explicit proof terms, or domain-specific certificates with proven soundness. Certificates must be represented as computational data if they are to survive proof erasure.

Logical reduction is the reference model; efficient verified evaluation, reflection, and proof-producing computation are possible future execution strategies. The framework should not tie its semantics to any one evaluator.

### Trust boundary

This architecture does not eliminate trust. A reliable implementation must account for the proof checker's executable implementation, the foundations and permitted axioms, the intended specification, and the correspondence between logical artifacts and actual emitted bytes.

Using an independently implemented or verified kernel can reduce trust in Lean's native compilation pipeline, but source-level verification of a checker does not by itself verify the checker's machine code. Likewise, proving properties of emitted MLIR or assembly does not establish binary-level correctness through an unverified downstream toolchain. Such guarantees require verified lowering or validation of the actual final artifact against an appropriate semantics.

Purity and totality constrain the **generator**, not its output. Generated programs may be nonterminating, stateful, concurrent, or effectful.

## Scope

MetaCompilation is not intended to be a new general-purpose systems language, a replacement for LLVM or MLIR, a universal intermediate representation, or an automatic optimizer capable of discovering optimal implementations for arbitrary programs. Existing compiler infrastructure may be used wherever appropriate, without becoming foundational to the framework.

The aim is to make language and compiler construction ordinary mathematical programming in Lean, with a high performance ceiling and an explicit trust model.

## Initial research roadmap

The following are proposed milestones, not completed features:

1. Establish the minimal abstractions for representations, interpretations, and typed transformations.
2. Develop a small intrinsically typed computational DSL and a direct machine-code or assembly backend.
3. Develop a structurally different DSL, such as a document generator targeting HTML and Markdown, to test the generality of the abstractions.
4. Define formal semantics and prove correctness of representative transformations; validate concrete outputs independently of native generator execution.
5. Explore reusable binding, substitution, effect and resource abstractions, and optional MLIR integration.
6. Measure logical evaluation performance and investigate verified or proof-producing acceleration.

## Related work

MetaCompilation builds on ideas from staged programming, typed embeddings, algebraic semantics, and verified compilation. Relevant starting points include:

- [Lightweight Modular Staging](https://scala-lms.github.io/) — staged DSLs and optimizing compiler libraries.
- [MetaOCaml](https://okmij.org/ftp/ML/MetaOCaml.html) — typed multi-stage programming.
- [Staged Compilation with Two-Level Type Theory](https://arxiv.org/abs/2209.09729) — dependent types and staging.
- [Tagless-final embeddings](https://okmij.org/ftp/tagless-final/) — compositional language interfaces and interpretations.
- [A Type and Scope Safe Universe of Syntaxes with Binding](https://arxiv.org/abs/2001.11001) — generic typed syntax and binding infrastructure.
- [Compiling to Categories](https://conal.net/papers/compiling-to-categories/) — categorical compilation and interpretation.
- [Lean-MLIR](https://github.com/opencompl/lean-mlir) — formal reasoning about SSA representations and transformations in Lean.
- [CakeML](https://cakeml.org/) — verified compilation and proof-grounded bootstrapping.

---

**Compilers are mathematical objects. Compilation is computation.**
