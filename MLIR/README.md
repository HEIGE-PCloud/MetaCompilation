# Proof-carrying MLIR in Lean

The goal is a high-level systems programming language embedded in Lean.
Programmers write source code and supply source-level proofs when automation
needs help. The verified compiler must generate typed MLIR and its safety
certificate without asking for a proof about the generated code.

The verified compiler supports [typed Sys programs](#the-sys-language), folds over immutable slices of 32-bit words,
[in-place pair updates](#in-place-reversal) and [byte transfers](#byte-transfers).
It uses the repository's Lean toolchain and has no external Lean dependencies.

**M0–M12 implemented.** The four Phase 8 experiments cover specific programs.
Phase 7 remains deferred. The current Sys compiler supports finite programs
with bounded loops. See [the language](#the-sys-language) for its scope.

Try [standalone Sys programs](Example/README.md) with one command.
Each file includes the program, its source proof and the verified compiler
invocation. The [typed CLI](MLIR/Sys/CLI.lean) adds a trusted native MLIR
`@main` that uses platform routines for I/O. The runner leaves a native binary, MLIR and LLVM IR under
`.lake/build/Example/`.

```sh
./MLIR/Example/run Pages 4097 4096
./MLIR/Example/run Gcd 1071 462
./MLIR/Example/run WordCount "one  two three"
./MLIR/Example/run PrefixSum 3 1 4 1 5
./MLIR/Example/run Decimal "1_024KiB"
printf 'hello\nthere' | ./MLIR/Example/run FirstLine
```

Start with [the new systems eDSL](#the-sys-language) for the shared source language,
[verified compilation](#verified-compilation) for the existing source fragments,
[array summation](#array-summation) for the extensible SSA interface,
or [a first proof](#a-first-proof) for the smaller fragment with a safety tactic.
See the [roadmap](#roadmap), [program milestones](#program-milestones)
and [verification log](#verification-log).

```sh
lake build MLIR MLIR.Tests mlirExample
.lake/build/bin/mlirExample sum
.lake/build/bin/mlirExample foldGuarded
.lake/build/bin/mlirExample reverse
.lake/build/bin/mlirExample memmove
.lake/build/bin/mlirExample sysIncrement
.lake/build/bin/mlirExample sysSum
.lake/build/bin/mlirExample sysSearch
.lake/build/bin/mlirExample sysParity
.lake/build/bin/mlirExample sysVec
.lake/build/bin/mlirExample sysSpan
.lake/build/bin/mlirExample sysHandle
.lake/build/bin/mlirExample sysHash
.lake/build/bin/mlirExample sysBox
.lake/build/bin/mlirExample sysArena
.lake/build/bin/mlirExample sysMean
.lake/build/bin/mlirExample sysTable
.lake/build/bin/mlirExample sysForeign
.lake/build/bin/mlirExample sysBaseline
.lake/build/bin/mlirExample sysOptimized
.lake/build/bin/mlirExample sysScratch
.lake/build/bin/mlirExample sysSeparate
.lake/build/bin/mlirExample sysFused
.lake/build/bin/mlirExample sysMatrix
.lake/build/bin/mlirExample sysMatrixColumns
.lake/build/bin/mlirExample sysMatrixVector
.lake/build/bin/mlirExample sysByteLE
.lake/build/bin/mlirExample sysByteBE
.lake/build/bin/mlirExample sysStored
.lake/build/bin/mlirExample sysList
.lake/build/bin/mlirExample sysListReverse
.lake/build/bin/mlirExample sysWindow
.lake/build/bin/mlirExample sysWindowSum
.lake/build/bin/mlirExample sysPool
```

## The Sys language

The [source syntax](MLIR/Sys/Syntax.lean) uses Lean's `do` parser. Each
accepted form builds a [typed source program](MLIR/Sys/Program.lean).

```lean
import MLIR
open MLIR

def increment := sys% (p : Cell, n : UInt32) do
  let old ← read p
  let newValue := old + n
  write p newValue
  return old
```

Lean infers `Sys.Program [.cell, .u32] .u32`. The input context fixes the
types of `p` and `n`. Each binding adds a typed variable to the context.
The macro only looks up source variables and recognizes these forms.

| Form | Supported today |
| --- | --- |
| Types | `Cell` (one word), `Slice` (contiguous words), `Window`, `WindowMut`, `UInt32`, `Bool`, `Unit`, products, `Sum`, `Option` and types with `Representation` |
| Data | `make T.ctor args`, `field T.name x`, pairs, `fst`, `snd`, `some x`, `none T`, `inl`, `inr`, exhaustive `match` |
| Expressions | Variables, 32-bit unsigned literals, `()`, parentheses, booleans, wrapping `+`, `-`, `*`, unsigned `<`, word equality `==`, bitwise `&&&`, `|||`, `^^^`, shifts `<<<` and `>>>` with counts modulo 32 |
| Statements | `let x := e`, `let x ← action`, sequenced actions, `assert test`, `if ... then ... else ...`, final action or `return e` |
| Locals and iteration | `let mut x := e`, `x := e`, `x ← action`, `for i in [:n]`, `for x in s`, `while test decreasing measure do`, `break`, `continue`, one-sided `if` and early returns |
| Calls | `call f x y`, `x.f y`, `foreign decl x y` |
| Actions | `alloc`, `read p`, `write p x`, `free p`, `allocSlice n`, `release s`, `length s`, `get s i`, `set s i x`, `checkedDiv x y`, `checkedRem x y`, `atomicOr s i x`, `atomicSwap s i x`, `dot4 a i b j`, `call f x y`, `fold n init fun i acc => do ...` |
| Borrows | `borrow s start count`, `borrowMut s start count`, `narrow w start count`, `reborrow w start count`, `width w`, `peek w i`, `poke w i x` |

For example, `return x * x` builds a multiplication node. Writing
`return square x` fails even if Lean has a definition of `square` in scope.
That definition can still appear in a postcondition. There is no constructor
that embeds an arbitrary Lean function or semantic action in a program.

An `if` can return a value to a surrounding binding. The branches must
agree on their result type. Only the selected branch executes. For example,
the following function can divide safely for every input.

```lean
def bounded := sys% (a : UInt32, b : UInt32, limit : UInt32) do
  let q ← if b == 0 then return 0 else checkedDiv a b
  if q < limit then return q else return limit
```

Use `call` with a typed Sys program and named arguments. Bind computed
arguments to locals first. A [contract](MLIR/Sys/Safety.lean) takes the
incoming history, environment and heap. Its postcondition can say which
memory is unchanged. [The caller proof for twice](MLIR/Sys/Examples.lean)
uses `incrementSpec.use` twice without unfolding the callee. Calls currently
form an acyclic graph. The printer emits a private function per call site.

A fold runs over the half-open range from zero to a `UInt32` count.
The body returns the next carried value. For example, the shared Sys
language now covers the summation milestone.

```lean
def sum := sys% (s : Slice) do
  let n ← length s
  fold n 0 fun i acc => do
    let x ← get s i
    return acc + x
```

[Loop lowering](MLIR/SSA/Range.lean) widens the unsigned bound to
`i64` before the signed `scf.for` comparison. The [simulation proof](MLIR/Sys/Compile.lean)
establishes that each visible induction value fits back into a word.
The decreasing measure is the remaining number of iterations. Multiple mutable locals travel together as a product through a fold.
Assignments introduce new typed bindings. They do not allocate storage.

```lean
def stats := sys% (s : Slice, limit : UInt32) do
  let mut count := 0
  let mut total := 0
  for x in s do
    if x < limit then
      count := count + 1
      total := total + x
  return (total, count)

def mean := sys% (s : Slice, limit : UInt32) do
  let result ← call stats s limit
  let n := snd result
  if n == 0 then return 0
  checkedDiv (fst result) n
```

[The proof](MLIR/Sys/Iteration.lean) uses a wrapping sum and only divides
when the count is positive. A slice loop captures the descriptor on entry
and reads each element from live storage. Range loops accept `[:n]` and
`[0:n]`. An early return can leave through an `if` or `match` in the
enclosing block. Inside either kind of `for`, use `continue` to skip the
rest of the current iteration or `break` to leave the innermost loop.
[Decimal](Example/Decimal.lean) demonstrates both. Assignments before a
jump survive. A loop containing `break` carries a stop flag and bypasses
the entire body, including the implicit slice load, on subsequent iterations.
The source denotation still advances its counter. The [evaluator](MLIR/Sys/Eval.lean)
recognizes the branch that returns the unchanged loop state when the stop
flag is set. It proves that the remaining iterations preserve the state,
heap and history. The [loan checker](MLIR/Sys/Audit.lean) uses the same
test. A [simulation proof](MLIR/Sys/Compile.lean) connects it to the
[native loop](MLIR/SSA/Range.lean), which uses `scf.while` to exit
immediately. Ordinary counted loops keep `scf.for`.

A `return` leaves the enclosing program even from nested loops. A separate
flag distinguishes a function return from an inner `break` when both appear.
The loop needs an initial value for its inactive return slot.
`LoopSlot` uses `Representation.Padding` when available. For handles it
requires a binding of the same type in the incoming scope. It also builds
products of these values. It never invents a null handle. General recursion remains open.

[FirstLine](Example/FirstLine.lean) uses an early return to find the first LF.
`sys_find rep with (· == 10)` proves agreement with `List.findIdx` and
preservation of the heap and history. Its invariant records whether the first
match precedes the current index and, if so, where it occurred.

A `while` takes a pure boolean guard and an unsigned word measure.
[Euclid's algorithm](Example/Gcd.lean) uses the divisor as its measure.

```lean
def euclid := sys% (x : UInt32, y : UInt32) do
  let mut a := x
  let mut b := y
  while 0 < b decreasing b do
    let r ← checkedRem a b
    a := b
    b := r
  return a
```

The initial measure bounds the number of body executions. Each fallthrough
or `continue` must strictly decrease the measure. A `break` or `return`
exits without this obligation. If the bound runs out without a jump,
the guard must be false, including when the initial measure is zero.
Violating either condition causes an `assertionFailed` fault in the
source model. An explicit `assert test` has the same fault when its
boolean is false. A source certificate rules these faults out, so the
[lowering proof](MLIR/Sys/Compile.lean) permits erasing the checks.
Use ordinary branching to handle invalid runtime input.

The [`sys_while` tactic](MLIR/Sys/VCGen.lean) accepts a value invariant
and a natural-number measure for loops preserving the heap and history.
Its invariant takes a stop flag followed by the carried state. Mutable
locals are bundled newest first. Use `while_rule` directly for an invariant
that tracks memory or events. The executable interpreter and native loops both stop early.

Methods put the receiver first. For example, `x.f y` calls a typed Sys
program with arguments `x` and `y`. Primitives such as `s.set i v` use
the same spelling. [PureFn](MLIR/Sys/Function.lean) packages a typed
program with its Lean specification and a proof for every input.
Specialization picks the program at construction time. [WordArray n](MLIR/Sys/Array.lean)
checks a slice's extent, erases the size proof and supports static indices
of type `Fin n.toNat`. [The table example](MLIR/Sys/ArrayExample.lean)
specializes a generator composed of two such programs.

[Foreign declarations](MLIR/Sys/Foreign.lean) give a symbol and a partial
model for a terminating, memory-free function of two words returning a word.
`none` excludes an input. A wrong reply or excluded input faults in Sys.
[The caller](MLIR/Sys/LinkExample.lean) proves the divisor guard and the
history of both requests. The compiler emits one declaration per imported
symbol under the reserved `sys_import_` prefix. The linker must supply a
deterministic implementation satisfying all reachable contracts for that
symbol. The model generates no runtime check. The compiler theorem relates
the result and final heap. It does not certify C code or the native call trace.

[Byte access](MLIR/Sys/ByteAccess.lean) exposes `load order`, `store order`
and `exchange order` on slices. Bind the specialized program to a name
and call it with a byte offset. Reads zero-extend and writes take the low
eight bits. A partial write needs an initialized containing word. The proof
relates the entire final heap to a one-byte store on the encoding in the
selected byte order, independent of host byte order.

[WordLayout](MLIR/Sys/WordLayout.lean) computes a fixed word layout from
a Lean type with `Representation`. Words and booleans take one slot each,
unit takes none, and a product concatenates its components. This also
stores tags and canonical padding. The [typed storage proof](MLIR/Sys/Stored.lean)
shows that a subsequent load decodes to the original Lean value. It requires
evidence that the stored encoding is valid. Raw bytes supplied by a caller
are not automatically validated. Handles have no layout.

```lean
structure Entry where
  key : UInt32
  enabled : Bool
  value : Option UInt32
  deriving Representation

def layout := Sys.WordLayout.ofType Entry
```

[The executable example](MLIR/Sys/StoredExample.lean) uses `layout.store`
and `layout.load` at a dynamic word offset. Its contract preserves other
slots, the ownership flag and other allocations.

The [interpreter](MLIR/Sys/Program.lean) maps `increment` and an environment
to a [`Sys UInt32` computation](MLIR/Sys/Core.lean). Each observation budget
counts requests, silent transitions and the terminal outcome. Straight-line
atomic operations compose without extra transitions. The computation uses
the word heap and records the history of replies, including on exhaustion.
Allocation refusal and division by zero are explicit faults.

The [`sys_wp` tactic](MLIR/Sys/Safety.lean) reduces a source triple to
conditions on the inputs, heap and permitted replies. A proof guarantees
that no finite execution faults and that every return satisfies the
postcondition. Termination is a separate property. The [examples](MLIR/Sys/Examples.lean)
prove that `increment` returns the old word and updates only the specified
cell, and that an allocation, write, read and free returns the square under
a reliable allocator. They also show a source certificate for division.

[Source tactics](MLIR/Sys/Automation.lean) can share work with manual
proofs. `sys_auto` runs symbolic execution and tries simple path conditions.
`sys_bounds` handles unsigned arithmetic, including wrapping addition.
`sys_slice rep` uses a `Slice.Models` hypothesis to discharge a length or load,
or produce the updated list model for an indexed store. `sys_loop inv`
produces initialization, preservation and exit goals.

The [slice library](MLIR/Sys/Slice.lean) registers the length of a live
slice with `@[grind →]`. A multi-pattern equates two lists only when both
describe the same slice in the same heap. A prefix fold advances when its
successor occurs and the index is in bounds. For arithmetic proofs,
`open scoped MLIR.Sys.WordBounds` enables rules for guarded subtraction,
zero tests, division bounds, unsigned remainders and reduction modulo 2^32. [Pages](Example/Pages.lean)
uses `sys_vcgen` and `grind [needed]` to prove its natural-number specification.
[WordCount](Example/WordCount.lean) and [Decimal](Example/Decimal.lean)
use `sys_scan rep with scan` for read-only loops. This rule uses the
mathematical scan of the prefix as the running state and preserves the
heap and event history. For instance, the entire WordCount proof is

```lean
  correct := by
    rintro ρ h hist ⟨xs, rep⟩
    unfold wordCount Program.assign
    sys_scan rep with scan <;> grind [scan, step]
```

[PrefixSum](Example/PrefixSum.lean) needs an explicit invariant for its
updated buffer. `sys_vcgen using rep` supplies a model to the first slice
access and resumes verification on its continuation.
See [the tests](MLIR/Sys/Tests.lean) for examples and counterexamples.

The optional [VCGen adapter](MLIR/Sys/VCGen.lean) interprets Lean's
`Std.WP` directly through `Sys.Triple`. `sys_vcgen` expands the program's
denotation, runs Lean's experimental `vcgen` and simplifies the obligations.
The `@[spec]` rules cover atomic steps, policy requests, checked division
and folds starting at zero. They preserve the existing fault and history
semantics. Use `sys_wp` for structured programs where the continuation
needs to stay visible under a heap witness. Both tactics produce proofs
for the same source contract. The compiler still takes only typed Sys code.

When extending the library, put effect rules on the semantic operation
with [`@[spec]`](https://lean-lang.org/doc/reference/latest/The--vcgen--tactic/).
Use [`grind` annotations](https://lean-lang.org/doc/reference/latest/The--grind--tactic/Annotating-Libraries-for--grind/)
for consequences of those rules. Prefer a forward rule for cheap facts
such as a model's length, a multi-pattern when two facts must meet, and
a scope for arithmetic that would otherwise trigger on unrelated programs.
Keep the invariant or a source lemma explicit when it expresses the
algorithm's intended behavior. Include a test that drops a premise or
substitutes a wrong invariant to check the automation boundary.

To start from a specification, use [`Builder.Task`](MLIR/Sys/Builder.lean).
Each refinement builds typed syntax and leaves local safety goals.
`Builder.branch` provides the relevant condition in each arm. `Builder.step`
and `Builder.call` carry the callee's result and contract into the next
step. `Builder.fold` exposes initialization, preservation and exit.
Finish with `Builder.ret` or a `sys%` fragment via `Builder.finish`.
The [builder examples](MLIR/Sys/BuilderTests.lean) compile a guarded
division, a call to sum and a loop via `builder.contract.certify`.
The initial environment, heap and history stay available to proofs only.

The [compiler](MLIR/Sys/Compile.lean) accepts a `Sys.Certified` program.
It generates typed SSA, a safety proof and a refinement proof. The following
uses the source certificate for the example above.

```lean
import MLIR.Sys.Examples
open MLIR

def compiled := Sys.compile .p64 Sys.Examples.checkedIncrement
#eval compiled.target.emit "increment"
#check compiled.refines
```

For optimization, use `Sys.compileOptimized .p64 certificate Sys.optimize`.
[IndexedPass](../MetaCompilation/Program.lean) generalizes passes to typed
contexts, effectful results and execution configurations. The [Sys instance](MLIR/Sys/Pass.lean)
requires equality of the entire computation for all inputs, preserving
every observation budget, heap, fault and possible reply. It also requires
preservation of target support under each allocation policy. Passes compose
with `thenP`. The compiler still proves refinement of the original program.
A [Replacement](MLIR/Sys/Pass.lean) can specialize a particular program
using its source precondition.

[The optimizer](MLIR/Sys/Optimize.lean) folds literal operations at word
width, prunes known branches and zero-trip folds, and reuses previously
bound pure expressions in nested scopes. [Partial renaming](MLIR/Sys/Rename.lean)
removes unused pure bindings and propagates aliases, including in call
arguments. It leaves reads and potentially faulting or interactive operations
intact even when their results are unused. A malformed sum tag still faults.

[Translation validation](MLIR/Sys/Validate.lean) can certify an independently
proposed replacement of a straight-line word return. The checker collects
coefficients across additions and right multiplication by constants. It
treats other subexpressions and terms beyond its depth budget as opaque.
Equal term lists suffice for equivalence. A failed comparison is inconclusive.
[Examples](MLIR/Sys/OptimizeTests.lean) accept `x * 7 + 4` in place of
`x * 3 + (x + 1) * 4` and reject incorrect coefficients.

[Specialization](MLIR/Sys/Specialize.lean) can eliminate a length query
and a bounds check when the contract proves the descriptor is live and
the index in range. [Scratch](MLIR/Sys/SpecializeExample.lean) also removes
the fallback allocation. A reachable allocation request remains observable.
[Loop fusion](MLIR/Sys/Fusion.lean) combines two independent pure reductions
over the same range. Each update sees its own accumulator, the common
index and the original inputs. [Moments](MLIR/Sys/FusionExample.lean)
uses a nested `let moments ← do` block and combines sums and sums of squares.

[Evaluation](MLIR/Sys/Eval.lean) agrees with the denotation under every
permitted handler. Each successful run produces the same encoded result
and final heap in SSA. The source postcondition can mention the request
history. The SSA evaluator has no event log, so this theorem relates the
returned values and memory only. Generated allocations assume a reliable
allocator. A program that can reach an allocation refusal cannot establish
the required source safety certificate.

The ABI maps `UInt32` to `i32`, `Bool` to `i1` and both `Cell` and
`Slice` to identity-layout `memref<?xi32>` values. The descriptor covers
one word for a cell and the entire allocation for a slice. Unit uses a
zero `i1` internally and is erased on entry-point return. Callers must
respect the source contract and supply representable descriptors.
[The ABI bound](MLIR/Sys/ABI.lean) is `4 * size < 2^(indexBits - 1)`
for a slice. Lean proves every `UInt32` size fits a 64-bit target.
[Access proofs](MLIR/Sys/Memory.lean) cover exact unsigned casts on both
targets. [Slice.Models](MLIR/Sys/Slice.lean) relates the allocation to a
list of initialized words. See [exchangeSpec](MLIR/Sys/Examples.lean)
for a guard, an in-place update and preservation of unrelated allocations.

### Borrowed windows

The [source type](MLIR/Sys/Program.lean) tracks a backing slice, start
offset, length and proof that the entire range fits. Window indices start
at zero. `borrow` creates a shared window, and `borrowMut` creates a
writable one. `narrow` preserves the parent's access mode. `reborrow`
always produces a shared child. A shared window cannot be written through
and neither kind supports `release`. Empty windows at the end are legal.

```lean
import MLIR
open MLIR

def right := sys% (s : Slice, i : UInt32) do
  let pair ← borrowMut s i 2
  narrow pair 1 1

def update := sys% (s : Slice, i : UInt32, delta : UInt32) do
  let word ← call right s i
  let shared ← reborrow word 0 1
  let x ← peek shared 0
  poke word 0 (x + delta)
  get s (i + 1)
```

Here the shared child ends after `peek`. The write uses the parent and
ends its loan. The final load can use the original slice. Moving the write
before the last shared read produces a conflict. The [proofs](MLIR/Sys/WindowExample.lean)
cover all initialized slices with two words available at `i`. A separate
example sums a range using its dynamic width and a loop invariant.

[Loan inference](MLIR/Sys/Audit.lean) tracks the origin of each reference
through assignments, selected branches, calls, returns and loop-carried
values. It uses the actual allocation identity and absolute word range.
[Lifetime inference](MLIR/Sys/Lifetime.lean) includes each descendant's
uses and proves the endpoint is minimal for that trace. A reference
returned to the caller stays live through the exit. Even an empty live
window blocks release. [The permission rules](MLIR/Sys/Loan.lean) retain
access outside the borrowed range and restore the lender's permissions
when the loan ends.

A proof of `Sys.Loan.Checked` covers every permitted handler and input
in the precondition. It proves successful execution, a conflict-free
trace, liveness of returned handles and the supplied postcondition.
Use `.certify` to compile it. The following example needs no manual
reasoning about a heap or an MLIR operation.

```lean
import MLIR
open MLIR

def temporary := sys% (x : UInt32) do
  let s ← allocSlice 2
  set s 1 x
  let w ← borrowMut s 0 1
  poke w 0 3
  let y ← get s 1
  let z ← peek w 0
  release s
  return z + y

theorem checked : Sys.Loan.Checked temporary Policy.reliable
    (fun _ _ => True) (fun ρ h x after _ => x = 3 + ρ .here ∧ after = h.push none) := by
  unfold temporary
  sys_check

def compiled := Sys.compile .p64 checked.certify
```

For symbolic memory, `sys_trace` exposes source executions. Supply
memory facts, then run `sys_loans` on the inferred trace. Unsolved
`Loan.At` goals carry the opening and conflicting event numbers, claim
and operation. For a concrete run, inspect `Program.analyze` and
`State.conflict`. Sites count memory events along the executed path
from zero, including incoming windows. They are independent of source
line numbers. [Tests](MLIR/Sys/LoanTests.lean) illustrate both modes.

The checker deliberately keeps a parent loan alive while any descendant
is in use. Symbolic loops may need explicit invariants. Programmers can
still prove a source contract directly via `sys_wp` and separation rules.
That route has the same compiler safety and refinement guarantees. It
does not assert conformance to the optional loan discipline.

[Window lowering](MLIR/Sys/Window.lean) uses `memref.subview` with a
dynamic offset and unit stride. The backing allocation stays in place.
For native conversion, run `--expand-strided-metadata --lower-affine`
before LLVM conversion as in [check.py](check.py).

### Lean data and pattern matching

Use `deriving Representation` on a Lean structure or finite, nonrecursive
inductive. The [derivation handler](MLIR/Sys/Derive.lean) reads constructor
signatures and generates an isomorphism to products and sums. Lean checks
both inverse laws, a packing theorem per constructor, an evaluation theorem
per structure field and a branch-selection theorem per constructor.

```lean
import MLIR
open MLIR.Sys

structure Point where
  x : UInt32
  y : UInt32
  deriving Representation

inductive Message where
  | missing
  | point (p : Point)
  deriving Representation

def unpack := sys% (m : Message) do
  match m with
  | Message.missing => return none UInt32
  | Message.point p => return some (field Point.x p)

def run := sys% (x : UInt32, y : UInt32) do
  let p := make Point.mk x y
  let msg := make Message.point p
  let result ← call unpack msg
  match result with
  | none => return 0
  | some value => return value
```

The [span example](MLIR/Sys/Span.lean) carries a record through a loop,
returns an inductive through a call and proves the result against a list fold.
Use `(x, y)`, `fst p` and `snd p` for products. Use `inl RightType x` or
`inr LeftType y` for a binary sum and match with `inl x` then `inr y`.
Named patterns use the qualified constructor and one variable per field.
They can occur in any order and must cover every constructor exactly once.

[Representations](MLIR/Sys/Representation.lean) are structural. Equal Sys
shapes can share a runtime value. A domain contract can require that
`Representation.decode` succeeds or that the input equals the packing of
a model. Products flatten into multiple SSA operands, including in calls
and `scf.for`. A binary sum uses a word tag and both payload slots. Larger
inductives nest sums on the right. An option uses a word tag and one payload.
Decoding rejects unknown tags and nonzero inactive padding. A [match](MLIR/Sys/Data.lean)
checks each tag it inspects. Its safety proof rules out invalid tags before
lowering to `scf.if`. It does not check unused bytes at runtime.

Derivation currently requires a monomorphic type in `Type` with explicit,
independent data fields. Recursive data needs a separate storage invariant.
Padding is available for scalar data and products of paddable data. There
is no dummy address for an inactive slice, cell or window. The loan checker
tracks both fields of a product independently.

### Owning boxes and stack allocation

[A box](MLIR/Sys/Box.lean) owns an initialized word. `Box.create` initializes
it, `Box.get` reads it, `Box.replace` returns the previous word and
`Box.destroy` releases it. The [box example](MLIR/Sys/BoxExample.lean)
proves that one allocation is added and released while the caller's heap
entries stay unchanged. Its policy assumes allocation succeeds.

[The arena](MLIR/Sys/Arena.lean) allocates variable-sized regions in a
writable slice supplied by the caller. The first word holds the next free
offset. `Arena.format` starts an empty arena in at least one word.
`Arena.reserve` returns `none` without changing memory for a zero-size
request or insufficient capacity. Successful requests return a region
with a start offset and length. `Arena.release` accepts the newest live
region. The backing allocation stays with the caller.

The [model](MLIR/Sys/ArenaModel.lean) proves that live regions are
disjoint. A proof-only ticket identifies an allocation lifetime.
Reusing a range gives it a new ticket and clears the logical initialization
facts. Bytes are not physically scrubbed. `Arena.get` requires the current
ticket, a bound and an initialization proof. `Arena.set` establishes that
the written word is initialized. These are contracts for the arena API.
Dropping to raw slice operations bypasses the arena's lifetime discipline.
The [scratch example](MLIR/Sys/ArenaExample.lean) keeps one allocation live
across two nested scratch calls and releases everything in stack order.

### Fixed-capacity hash map

[The map](MLIR/Sys/HashMap.lean) stores any 32-bit key and value, including
zero and `0xffffffff`. The caller provides a live slice of at least `5 * n`
words and a positive bucket count `n`. Initialization accepts uninitialized
storage. The map keeps the caller's ownership bit and leaves other allocations
unchanged. The handle is a Lean structure containing the slice and count.

```lean
import MLIR
open MLIR.Sys.Hash

def tryInsert := sys% (s : Slice, n : UInt32, key : UInt32, value : UInt32) do
  let table ← call initTable s n
  let ok ← call put table key value
  let found ← call get? table key
  call erase table key
  return (ok, found)
```

Each bucket holds up to two distinct keys. Hashing multiplies by 2654435761
with word wraparound, then takes the remainder modulo `n`. A third colliding
key returns `false` and leaves the heap unchanged. An update of an existing
key always succeeds. Erasing a missing key preserves the logical map.
Lookup returns an `Option UInt32`. There is no automatic resizing.

The [model](MLIR/Sys/HashModel.lean) describes the map as a function from
keys to optional values. The [storage proofs](MLIR/Sys/HashMemory.lean)
connect each five-word row to a [bucket](MLIR/Sys/HashBucket.lean).
The [table invariant](MLIR/Sys/HashTable.lean) ensures that keys are
distinct within a row and hash to that row. `Models.unique` proves that
a concrete table determines one logical map. The [native example](MLIR/Sys/HashExample.lean)
exposes reset, insert, erase and lookup with a caller-supplied fallback.

### Growable vectors

[Vec.Handle](MLIR/Sys/Handle.lean) bundles storage and logical length.
Use `create`, `append`, `get?` and `destroy` with a single handle.
[The example](MLIR/Sys/HandleExample.lean) builds a vector from two words,
looks up an arbitrary index and frees the buffer before matching on the
result. The proof relates lookup to Lean's optional list indexing.


[Vec](MLIR/Sys/Vector.lean) provides `make`, `push`, `resize`, `atIndex` and
`dispose`. These lower-level operations pass a slice and a separate logical length.
Use the slice returned by each push. A push may retire the previous allocation.
Here the loop index provides the length before the next push.

```lean
import MLIR
open MLIR.Sys.Vec

def buildVector := sys% (src : Slice) do
  let n ← length src
  let empty ← allocSlice 0
  fold n empty fun i v => do
    let x ← get src i
    call push v i x
```

[The vector predicate](MLIR/Sys/VectorMemory.lean) relates a live, owned
buffer to a list. The list covers exactly the initialized prefix. The
[ownership rules](MLIR/Sys/Ownership.lean) separate the exclusive right to
release an allocation from permission to access individual words. A token
can coexist with a borrowed word. The release rule requires the whole
buffer, so every outstanding word loan must end first.

`allocSlice` requests a word count and faults on refusal. The source policy
`Sys.allocator t` grants exactly the requests whose byte extent fits the
target. The compiler discharges the policy check automatically for that
policy, for any policy on a 64-bit target, and for programs without dynamic
allocation. A custom policy for dynamic allocation on a 32-bit target
requires a proof that grants fit. The generated code assumes successful
allocation on certified paths. Native out-of-memory recovery is still open.

[The full example](MLIR/Sys/VectorExample.lean) builds a vector, computes
an order-sensitive checksum and disposes of the vector. The proof covers
every permitted input length for which growth fits. A sufficient bound
for either target is 2²⁸ input words. To emit the example, use
`Sys.compile .p32 (Sys.Vec.exampleSpec .p32).certify` or substitute `.p64`
in both positions.

### Arena-linked lists

[The list representation](MLIR/Sys/Linked.lean) uses one owned slice.
Word zero stores the root link. Zero as a link means the end of the list.
Every nonzero link is an odd word offset into that same slice. It points
at a payload word followed by a next link. The [constructor](MLIR/Sys/LinkedBuild.lean)
allocates `2 * n + 1` words and prepends each input element. The resulting
list is in reverse input order.

[The operations](MLIR/Sys/LinkedOps.lean) take the arena and the list
length. They follow links, so a caller can supply nodes in any physical
order. Each node owns both words exclusively. The recursive separation
proof excludes repeated nodes and cycles. A root and heap determine a
unique sequence of addresses and values. Reversal rewrites links and the
root while preserving every live word outside the list. Traversal uses
the root as a cursor and restores it on return.

[The example](MLIR/Sys/LinkedExample.lean) constructs the list, reverses
it, computes the checksum in input order, then frees the whole arena.
Its postcondition accounts for exactly one allocation and one retired
slot. This representation uses relative links. Individually allocated
nodes and links between allocations remain a separate representation
problem.

### Choosing a storage policy

The [pool](MLIR/Sys/Pool.lean) reuses the linked arena's two-word slots.
The second word is the free-list link while a slot is idle and the
reference count while it is checked out. These operations are sequential.

| Policy | Release point | Caller obligation | Cost in the examples |
| --- | --- | --- | --- |
| Arena | All nodes finish together | Keep the arena live for all relative links | One allocation and one release for the list |
| Free list | Each slot returns independently | Prove the list nonempty when taking its head and separate checked-out slots from it | Two metadata stores for acquire and two for final return |
| Counted slot | Last handle is dropped | Account for handles, prove a positive count and rule out increment overflow | One additional load and store per retain or nonfinal drop |

Use the arena when the caller knows a common lifetime. The pool permits
reuse while other slots remain live. Counting helps when the final client
depends on control flow. The proofs cover the count transitions, list
separation and preservation of other live words. The caller still has to
account for every handle. Cycles of shared ownership and concurrent
reference counting require additional machinery.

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

[Functions](MLIR/SSA/Func.lean) use acyclic calls and forward `cf` branches.
A call carries its definition, which is emitted as a fresh private function.
[Structured loops](MLIR/SSA/SCF.lean) carry multiple values and support
nonnegative bounds and positive steps. [Memrefs](MLIR/SSA/MemRef.lean) hold
`i32` elements. The layout check admits contiguous storage and a conservative
subset of positive strides, including padding and axis permutations.

`SSA.Verified` requires a successful evaluation for every input satisfying
the entry contract, including all reachable calls. These programs terminate
by construction. Blocks and their callees share one heap representation.
Folds and pair updates use the word heap. Transfers use the byte heap.
Sys byte access bridges initialized word storage to the byte encoding.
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
to free an allocation. [Borrow checking](#borrowed-windows) is available
in Sys. The original fragment does not cover raw pointers, overlapping
subviews, concurrency or leaks.
The original `mlir%` syntax has no loop instructions.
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
The request type also supports external calls. Phase 2 handles internal
calls directly. The heap-carrying external request remains a model-only feature.
Sys uses a separate word-only request for [foreign calls](MLIR/Sys/Link.lean).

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
original `MLIR.Block`, input and word heap, running on the encoded bytes gives the
same first fault or the same return value and the encoding of the entire
final heap. This holds for both byte orders. `Verified.eval_bytes` transfers
the safety guarantee to those encoded heaps under the caller's precondition.
The allocation policy proof and the byte encoding proof are separate.

[Transfer.lean](MLIR/Transfer.lean) proves that on encoded heaps, `memmove`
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

### Who proves what

1. **Programmer.** Write source code and contracts. Tactics, including the
   borrow checker, try to discharge source safety obligations. Any remaining
   goals refer to source values and operations. A manual Lean proof can
   establish facts such as disjointness of two slices.
2. **Compiler developers.** Prove each lowering rule once. Relate source
   values and memory to their target representations and account for every
   extra operation introduced by lowering, including index conversions,
   address calculations and temporary allocations.
3. **Compiler.** Compose those proofs automatically. For each supported,
   certified source program, return typed MLIR, a safety proof under the
   translated caller contract and a proof that target behavior refines
   source behavior. The compiler must establish the translated preconditions
   from the source contract and representation assumptions. It cannot
   silently demand a stronger contract.

**Acceptance criterion.** A source example must compile and emit with zero
manual proofs about its generated MLIR. If a lowering rule cannot establish
a target obligation, that is a compiler issue. The standalone MLIR library
remains useful for proving these rules and testing the backend directly.
We trust emission and downstream compilation for now.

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

### Phase 2 — MLIR coverage and extensibility (complete for the sequential fragment)

- [x] Generalize [integer widths, target indices, signatures and multiple results](MLIR/SSA/Core.lean). Support [dynamic, multidimensional and strided memrefs](MLIR/SSA/MemRef.lean).
- [x] Expand [arithmetic](MLIR/SSA/Arith.lean), [structured control flow](MLIR/SSA/SCF.lean) and memory operations. Support loop-carried values and conditional results used by later operations.
- [x] Add [modules, internal calls, typed blocks and branches](MLIR/SSA/Func.lean). Exercise them together in [weighted](MLIR/SSA/Examples.lean).
- [x] Make operation signatures, region types, semantics, safety lemmas and printing extensible by dialect. Add [math.ctpop](MLIR/SSA/Math.lean) through the public interface.

M3 adds allocation-relative byte pointers and a small LLVM dialect fragment.
Add further pointer operations, aggregates, floating point and vectors as
programs need them. Extend into `vector` and `gpu` as their semantics become available.

### Phase 3 — Compositional verification (complete for finite Sys programs)

- [x] [Compile array summation](MLIR/Source/Compile.lean) from a source contract and loop invariant. Derive target safety and refinement without invoking the example-specific `Sum.correct` proof.
- [x] Prove [verification conditions for scalar expressions and folds](MLIR/Source/Fold.lean) sound. Separate initialization, preservation and exit. Use the remaining slice length as the termination measure.
- [x] Add mutable slice updates, prove a [store rule](MLIR/SSA/Store.lean) that preserves unaffected cells and compile [M2 in-place reversal](MLIR/Source/Reverse.lean) with source-level proofs.
- [x] Verify [composition of single-slice calls](MLIR/Source/MutCompile.lean) and prove that calling reversal twice restores the input using only the source contracts.
- [x] Check pair updates with `pair_safety` and [test unsafe division](MLIR/Source/MutTests.lean). Prove soundness of initialization, preservation and exit obligations for the pair loop.
- [x] Compile [M3 byte copies and moves](MLIR/Source/ByteCompile.lean). Check disjointness with `transfer_safety` and prove snapshot semantics, preservation outside the destination and exact index conversion.
- [x] Prove [verification conditions for sequencing, cell operations and checked division](MLIR/Sys/Safety.lean) sound under every permitted handler.
- [x] Extend the [rules and soundness theorem](MLIR/Sys/Safety.lean) to branches and typed calls.
- [x] Specify function preconditions, postconditions and which memory stays unchanged. Verify callers using those contracts without unfolding callees.
- [x] Prove [initialization, preservation and exit](MLIR/Sys/Safety.lean) sufficient for finite folds and [termination](MLIR/Sys/Eval.lean) by the remaining count.
- [x] Extend [automation](MLIR/Sys/Automation.lean) for symbolic execution, bounds, overflow, initialization and invariants. Report unresolved programmer obligations as source-level Lean goals.
- [x] Verify [binary search](MLIR/Sys/Search.lean) on arbitrary supported lengths, including absence of a match.

### General source language

Bring the core of Phase 5 forward. M1–M3 established useful lowering and
memory lemmas in separate source fragments. M4 uses the shared typed source
language and compiler. Keep the earlier examples as regression
tests and migrate them as the shared language covers their operations.

1. **Explicit source language.** A program is a typed syntax tree. Build it
   with constructors or `sys% (...) do ...`. Reuse Lean's parser for the
   familiar notation and translate only a defined grammar into constructors.
   Names resolve against the source context. There is no fallback to Lean
   name resolution, unfolding or compilation of `Lean.Expr`. An ordinary
   `def square (x : UInt32) := x * x` cannot be called in a source program.
   Lean functions can generate typed syntax at compile time.
2. **Semantics.** Interpret each source construct in a Lean monad `Sys α`.
   Use ordinary Lean `do` for the interpreter, and Lean definitions, structures,
   inductives and proofs for models and specifications. A computation can
   fault or run forever. State safety and functional contracts separately.
   A semantic computation alone cannot enter the compiler.
3. **Representations.** Give a Lean type an explicit `Representation α`
   describing runtime values, layout for a target, valid encodings and the
   relation to Lean values. Allow defaults via type classes and deriving,
   plus explicit alternatives. Start with scalars, products and tagged sums.
   Prove field access and case analysis correct, reject invalid tags, and
   erase proofs only where execution is independent of them. Relate stored
   data to heap resources separately, including ownership of recursive data.
4. **Certification and lowering.** Generate source verification conditions
   from the typed syntax and prove them sound against its denotation. Compile
   certified code to `SSA.Verified` with behavior refinement. Account for
   intermediate faults, observable interactions and divergence. Permit
   different counts of silent steps when relating source and target.
   Preserve Lean arithmetic semantics, including total operations. A faulting
   target division needs a nonzero proof, a guard or explicit faulting
   source semantics.
5. **Extensions.** Add explicit source constructs for branches, mutation,
   loops, early returns, function calls and pattern matching. Support Lean
   data declarations via representations and registered operations.
   Keep contracts, invariants, termination measures and ghost assertions
   available for verification. Every runtime feature needs typing rules,
   semantics and verified lowering before the compiler accepts it.

#### Shared language progress

- [x] Implement [`Sys`](MLIR/Sys/Core.lean) with coherent finite observations, lawful sequencing, visible requests and explicit faults. Prove agreement with the small-step machine, including infinite executions.
- [x] Define a [typed core](MLIR/Sys/Program.lean) and [`sys%` syntax](MLIR/Sys/Syntax.lean). Check a read/modify/write program and reject ordinary Lean calls.
- [x] Define [source certificates and `sys_wp`](MLIR/Sys/Safety.lean). [Test](MLIR/Sys/Tests.lean) memory updates, allocation policies, arithmetic and faults.
- [x] [Compile certified straight-line programs](MLIR/Sys/Compile.lean) through SSA. Prove result and heap agreement for both index widths. Compare native `increment` results with Lean.
- [x] Lower typed comparisons, branching with results and calls. Verify [bounded division and two updates](MLIR/Sys/Examples.lean).
- [x] Compile dynamic [slice accesses](MLIR/Sys/Memory.lean) and prove the checked update against a list model.
- [x] Add [loop-carried state and source invariants](MLIR/Sys/Safety.lean). Compile the [M1 sum](MLIR/Sys/Examples.lean) through the shared language.
- [x] Connect the word and byte memory models in Sys for general stored values and byte operations.
- [x] Provide explicit representations and verified derivation for Lean data types.
- [x] Express [M4](MLIR/Sys/Search.lean) with a source loop invariant and decreasing interval. Check empty inputs, endpoint matches and absent keys.

### Phase 4 — Ownership and borrowing (complete)

Separation logic provides rules for reasoning about disjoint resources.
Borrow checking is optional proof automation over those rules. A manual
source proof can discharge the same obligation and receives the same
compilation guarantees.

- [x] Define [permissions, separation and the frame rule](MLIR/Sys/Separation.lean) and [read and write rules](MLIR/Sys/PointsTo.lean). Prove shared reads duplicable, exclusive writes disjoint, and splitting and recombination sound.
- [x] Verify a [strided update](MLIR/Sys/Strided.lean) with a footprint that permits another view of the same allocation to be framed around the call.
- [x] [Track transfer](MLIR/Sys/Ownership.lean) of the right to deallocate an entire buffer, including empty allocations, independently of per-word writes.
- [x] Support [lifetimes, reborrowing, partial borrows, slices and returned references](#borrowed-windows).
- [x] Add [`sys_borrow`](MLIR/Sys/Borrow.lean) for interval disjointness and demonstrate that a [manual parity proof](MLIR/Sys/Parity.lean) compiles without further proof input.
- [x] [Infer loans](MLIR/Sys/Audit.lean) and their endpoints from programs. Extend [the tactic](MLIR/Sys/LoanAutomation.lean) to discharge those obligations and report remaining goals at the corresponding source operation.
- [x] Test the rules on a [growable vector](MLIR/Sys/Vector.lean) and an [arena-linked list](MLIR/Sys/Linked.lean).
- [x] [Compare arena allocation with memory pools and reference counting](#choosing-a-storage-policy).

### Phase 5 — Systems programming eDSL

- [x] Support source assertions, decreasing `while` loops and [Euclid's algorithm](Example/Gcd.lean) with a source-level termination argument.
- [x] Define source semantics and ergonomic syntax for mutation, control flow, functions, structs, enums, arrays, slices and references.
- [x] Add methods, generics, pattern matching, iterators and contracts for foreign calls. Use Lean for compile-time computation.
- [x] Provide a [proof-guided builder](MLIR/Sys/Builder.lean) alongside the separate program and proof interface.
- [x] Build a small standard library around slices, `Option`, `Box`, `Vec`, a hash map and an allocator.

### Phase 6 — Verified compilation and optimization

- [x] Generalize the initial compiler proof to every supported source construct. Automatically derive target safety and behavior refinement from the source certificate and preserve both through optimization.
- [x] Generalize [Program and Pass](../MetaCompilation/Program.lean) where the effectful model requires it.
- [x] Verify constant folding, dead-code elimination and common subexpression elimination. Account for faults and observable effects.
- [x] Prove bounds-check and allocation elimination, loop fusion, vectorization and layout changes under explicit side conditions.
- [x] Explore translation validation so an independent checker can certify individual outputs from an untrusted optimizer.

### Phase 7 — From MLIR to machine code (deferred)

- [ ] Check that printed MLIR represents the certified block. Track the parser, serializer and compiler components that remain trusted.
- [ ] Verify selected lowering passes and relate their results to a formal LLVM or target ISA model. Evaluate a verified native backend for a useful subset.
- [ ] Benchmark execution time, compilation, proof checking, code size, memory usage and proof automation coverage against comparable implementations.

### Phase 8 — Further research

- [x] **Concurrency, first protocol.** Model acquire-release flag handoff and prove bounded single-producer/single-consumer attempts. General weak memory and multi-producer queues remain future work.
- [x] **GPU programming, tiled transpose.** Verify indexing, shared memory, barrier placement, tiling and equivalence to the scalar result.
- [x] **Operating systems, executable model.** Check page-table lookup, privilege checks, a one-word input device and finite prefixes of an interrupt service.
- [x] **External proposals, first experiment.** Accept candidate tile schedules as data, check their proofs against the scalar specification and benchmark certified variants. The proposal language only selects lane orders. General compiler synthesis remains open.

[Page-table translation](MLIR/Sys/VM.lean) takes an initialized table
and a 32-bit virtual address. Each page is 4096 bytes. The two low
entry bits grant present and user access. Physical frame zero is reserved.
An absent, out-of-range or denied mapping returns zero. Successful lookups
preserve the page offset. The table and request history stay unchanged.

The [interrupt model](MLIR/Sys/Interrupt.lean) restricts table installation,
device reads and interrupt return to handler mode. User-mode attempts
are denied without changing state. The device reports busy when its
single pending slot is occupied. At every finite prefix the accepted
sequence equals the delivered sequence followed by the pending word,
if any. The paging operation compiles to native code. The device and
privilege transitions run in Lean and make no host hardware changes.
The model assumes a trusted handler and gives no scheduler fairness guarantee.

[Schedule validation](MLIR/Sys/Schedule.lean) gives an external optimizer
or agent a small proposal interface. Propose a load order and a store order
for a tiled transpose. The first letter selects the row lane and the second
the column lane. Each must be a permutation of x and y. The checker constructs
a `Kernel` with a proof for both passes. The proof covers the whole input
domain, independently of benchmark shapes. Invalid submissions produce
no MLIR. An agent supplies no executable Lean code.

```sh
lake build mlirExample
.lake/build/bin/mlirExample schedule device yx xy | mlir-opt
python3 MLIR/bench_transpose.py --proposal yx xy --proposal yx yx
```

Omit `--proposal` to measure all four CPU schedules against scalar Sys.
The benchmark checks a separate reference result and the source buffer
before timing. It excludes compilation, checking, allocation and GPU launch.

## Program milestones

Each milestone should include an executable example, a Lean safety proof and
an independent check of behavior. Record performance once there is a meaningful
baseline. A milestone can draw on more than one phase.

| ID | Status | Program | What it demonstrates |
| --- | --- | --- | --- |
| M0 | Complete | [Guarded array access](MLIR/Examples.lean) | Typed SSA, explicit faults, safety and a result proof |
| M1 | Complete | [Array summation](MLIR/SSA/Sum.lean) | Dynamic lengths, loop-carried values and an invariant |
| M2 | Complete | [In-place reversal](MLIR/Source/Reverse.lean) | Mutation, disjoint accesses and functional correctness |
| M3 | Complete | [`memcpy` and `memmove`](MLIR/Source/Bytes.lean) | Memory regions, overlap and separation |
| M4 | Complete | [Binary search](MLIR/Sys/Search.lean) | Arithmetic safety, invariants and termination |
| M5 | Complete | [Even and odd mutable slices](MLIR/Sys/Parity.lean) | Borrow automation with an explicit disjointness proof |
| M6 | Complete | [Growable vector](MLIR/Sys/VectorExample.lean) | Reallocation, ownership transfer and initialized prefixes |
| M7 | Complete | [Linked list](MLIR/Sys/LinkedExample.lean) | Recursive ownership and arena-relative pointers |
| M8 | Complete | [Hash map](MLIR/Sys/HashMap.lean) | Modular proofs of representation invariants |
| M9 | Complete | [Stack allocator](MLIR/Sys/Arena.lean) | Raw storage and abstraction boundaries |
| M10 | Complete | [Matrix multiplication](MLIR/Sys/Matrix.lean) | Specialization, optimization and vectorization |
| M11 | Complete | [Concurrent queue](MLIR/Sys/QueueNative.lean) | Atomics and concurrent ownership |
| M12 | Complete | [GPU matrix transpose](MLIR/Sys/Transpose.lean) | Parallel indexing, race freedom and synchronization |

### M1 acceptance criteria

Sum an initialized, contiguous array of 32-bit words for any supported length,
including zero. At the start of iteration `i`, the accumulator should equal
the sum of the first `i` elements modulo 2³².

- [x] Express the dynamic length and loop in the eDSL and emit MLIR.
- [x] Prove each read is in bounds and initialized.
- [x] Prove the entire input heap is unchanged.
- [x] Prove termination and representability of the final induction variable.
- [x] Prove the result equals the mathematical sum modulo 2³².
- [x] Run the lowered program against an independent reference on empty, singleton, wrapping and multi-element inputs.

### M4 acceptance criteria

[Binary search](MLIR/Sys/Search.lean) accepts a sorted, initialized slice
and a key. It returns the **first matching index**, or the slice length
when the key is absent. The 32 iterations determine one bit of the lower
bound each. After iteration `i`, the interval starting at `lo` has width
`2^(32-i)` and contains the rank of the key. A subtraction guard prevents
overflow before computing the next candidate. The search makes at most
32 probes plus a final equality check, including for short slices.

- [x] Prove all loads in bounds, all shifts defined and the heap unchanged.
- [x] Prove the rank invariant for all supported lengths and discharge the exit condition when the interval has width one.
- [x] Use the lower-bound contract to prove first occurrence and absence.
- [x] Compile for both index widths and compare with an independent native reference.

### M5 acceptance criteria

[addParity](MLIR/Sys/Parity.lean) applies separate wrapping increments to
even and odd words. Both calls use the same `sys%` loop. The proof splits
the original array, frames the complementary view around each call and
recombines the results into a list specified by `mapIdx`. The split is
logical and requires no runtime copying.

- [x] Discharge simple interval cases with `sys_borrow` and demonstrate that
  overlapping intervals alone cannot establish the even/odd split.
- [x] Prove the stronger disjointness property manually and reuse it in
  the same separation rules. Prove the strided index arithmetic exact.
- [x] Compile for both targets with only the source certificate. Check the
  complete array, including empty, singleton and odd-length cases.

### M6 acceptance criteria

- [x] Add dynamic allocation, growth, release and transfer of the backing
  allocation. Keep allocation refusal explicit in the contract.
- [x] Distinguish capacity from initialized length. Preserve old contents
  when growing and initialize each new element before exposing it.
- [x] Prove that growth arithmetic fits the target, that stale references
  cannot authorize access, and that the old storage is released exactly once.
- [x] Provide a reusable source API and native tests for repeated pushes,
  capacity boundaries and cleanup.

### M7 acceptance criteria

- [x] Define a node representation and a nullable link. Specify how a
  non-null link identifies a live node and which resource owns that node.
- [x] Give the list a recursive ownership predicate. Prove distinctness,
  acyclicity and preservation of unrelated nodes under updates.
- [x] Verify construction, traversal, in-place reversal and cleanup through
  the shared Sys compiler. Exercise empty, singleton and longer lists.
- [x] Test malformed links and repeated nodes in Lean. Compare native
  traversal order and releases with an independent reference at both widths.

### Phase 4 loan acceptance criteria

- [x] Express a loan as a temporary transfer of permissions. Specify
  reborrowing, ending a loan, and returning a reference to the caller.
- [x] Prove that a live loan prevents conflicting access and deallocation.
  Show that the original permissions become available again at the end.
- [x] Infer use intervals from the typed source program and generate
  source-level goals for conflicting paths and arithmetic the tactic cannot
  discharge. Retain the manual separation proof as an alternative.
- [x] Exercise nested, partial and escaping loans in the shared compiler
  and compare the result with a source reference.

### Phase 5 data representation

- [x] Define explicit runtime representations for Lean scalar types, products
  and tagged sums. Prove encoding and decoding round trips, including
  rejection of malformed input.
- [x] Use verified representations for structure fields, constructors and
  pattern matching. Keep runtime operations in the typed Sys grammar.
- [x] Add source-level derivation from declared Lean structures and
  inductives, with tests for unsupported representations.
- [x] Use a compound handle and optional lookup result in the vector API.
- [x] Use compound values in the hash map API, including a
  lookup result that distinguishes absence from every valid value.

### M8 acceptance criteria

- [x] Prove initialization, lookup, insertion, overwriting, failed insertion
  and deletion correct against a functional map.
- [x] Preserve unrelated keys, allocation ownership and other heap entries.
  Prove that a failed insert identifies two distinct colliding bindings.
- [x] Reject invalid input in Lean and compare both native builds with an
  independent reference across collisions, deletions and slot reuse.

### M9 and Phase 5 language features

- [x] Provide an owning box with creation, read, update and destruction contracts.
- [x] Allocate variable-sized regions within caller-supplied raw storage.
  Distinguish exhaustion from successful allocation. Prove live regions
  disjoint, track initialization and specify when storage can be reused.
- [x] Exercise allocation, mutation, exhaustion and reuse against an
  independent implementation on both targets.
- [x] Extend the source interface with arrays, methods, generics, iterators,
  local mutation, early exits and contracts for external calls.

### Phase 6 and M10 acceptance criteria

- [x] Compose verified passes over typed source programs. Reuse the original
  certificate and target assumptions without any per-program MLIR proof.
- [x] Check preservation of faults, heap updates, requests and replies.
  Compare generated operations before and after optimization.
- [x] Establish a scalar matrix multiplication reference with explicit
  dimensions, arithmetic and memory conditions. Compare both index widths
  against an independent implementation including edge cases.
- [x] Prove the conditions for optimized matrix kernels, including tails.
  Measure the differences against the scalar baseline.

[Matrix.multiply](MLIR/Sys/Matrix.lean) takes slices A, B and C followed
by word dimensions m, k and n. A is m by k, B is k by n and C is m by n.
A and C are row-major. Choose `.rows` or `.columns` at construction time
for B. [The representation](MLIR/Sys/MatrixModel.lean) requires exact
extents, initialized inputs and a separate output allocation. Inputs may
alias. C may start uninitialized. The product wraps modulo 2^32. The proof
tracks the completed prefix, unchanged heap entries and output ownership.

[The SIMD kernel](MLIR/Sys/MatrixSIMD.lean) uses column-major B.
It proves the scalar kernel's dot-product contract for any inner dimension,
including the remaining zero to three terms. `dot4 a i b j` reads four
contiguous initialized words from each slice, multiplies corresponding
lanes and sums them. [SSA](MLIR/SSA/SIMD.lean) uses `vector<4xi32>`.
With 64-bit indices it emits two vector loads. The 32-bit path constructs
vectors from scalar loads because MLIR 21's vector load conversion uses
host-width indices on this machine. The optimizer does not select a matrix
layout or convert buffers automatically.

Run `python3 MLIR/bench_matrix.py` in the same environment as the native
tests. It checks each kernel first, then rotates timing order over nine
batches. The table reports median microseconds per call on arm64 Darwin
with clang -O2, including the Python call and excluding layout conversion.
Columns denotes the scalar kernel with column-major B. It was fastest at
all four measured sizes. The vector version remains opt-in.

| Index bits | Square size | Rows | Columns | Vector |
| --- | --- | --- | --- | --- |
| 64 | 32 | 18.56 | 6.72 | 8.47 |
| 64 | 63 | 101.43 | 27.45 | 35.18 |
| 64 | 128 | 796.46 | 117.90 | 255.31 |
| 64 | 257 | 6068.38 | 1318.83 | 2305.33 |
| 32 | 32 | 15.66 | 5.44 | 14.76 |
| 32 | 63 | 90.27 | 27.44 | 91.48 |
| 32 | 128 | 797.90 | 120.56 | 776.33 |
| 32 | 257 | 6318.88 | 1326.12 | 6411.46 |

### M11 acceptance criteria

- [x] Define a bounded queue with one producer and one consumer. Specify
  publication, reclamation and the synchronization needed for slot reuse.
- [x] Prove FIFO behavior, bounded indices and freedom from conflicting
  payload accesses under interleaving. Document progress assumptions.
- [x] Compile and exercise actual atomic operations. Check emitted memory
  order and run independent threaded producer and consumer tests.

[Queue](MLIR/Sys/Queue.lean) models a fixed positive capacity with one
producer and one consumer. Initialize both word arrays and both cursors
to zero. Each endpoint probes its flag with atomic OR of zero. A free
slot belongs to the producer and a full slot belongs to the consumer.
An exchange publishes a new value or returns a slot for reuse. Each flag's
RMWs are ordered and acquire the preceding release. A single try has
bounded work assuming bounded atomic operations. Repeated retries need
the peer to make progress.

`Runs.fifo` proves that every finite interleaving returns a prefix of the
input stream. `Runs.access` proves bounded indices and excludes overlapping
payload access. [Source contracts](MLIR/Sys/QueueNative.lean) specify exact
changes to the arrays and the consumer's private output. [Refinement](MLIR/Sys/QueueRefinement.lean)
maps each uninterrupted completed call to its protocol transitions. Advance
only on success. The compiler theorem still relates sequential executions.
The model assumes the stated per-slot synchronization and distinct buffers.
A general concurrent compiler refinement and LLVM weak-memory proof are open.

### M12 acceptance criteria

- [x] Specify a rectangular transpose and a tiled implementation with edge tiles.
- [x] Prove input and output bounds, unique writers, shared-memory initialization,
  uniform barrier participation and agreement with the sequential result.
- [x] Emit and check a GPU kernel and independently execute the tiled algorithm.

[Transpose](MLIR/Sys/Transpose.lean) specifies the scalar Sys program and
proves agreement of any certified tile with its output matrix. The [tile
model](MLIR/Sys/GPU.lean) fixes two passes separated by one unconditional
barrier. Each active writer reads a location initialized by the corresponding
lane in the first pass. Both the input and output may have partial edge
tiles. The [emitter](MLIR/Sys/GPUEmit.lean) renders the same axis selections
to GPU workgroups or a serial schedule. Rendering is trusted.

For an m by n matrix, provide two separate contiguous buffers of m*n words
and 64-bit indices. Require m, n and m*n to fit in 32 bits. Skip an empty
launch. Otherwise dispatch 16 by 16 threads per block with grid dimensions
ceil(n/16) by ceil(m/16), subject to device limits. The caller manages
device memory and launching. Generate the kernel with

```sh
lake build mlirExample
.lake/build/bin/mlirExample gpuTranspose | mlir-opt
```

## Verification log

### Early exit in the interpreter and loan checker

- The [flow tests](MLIR/Sys/FlowTests.lean) halve UINT32_MAX to zero in
  32 iterations and return at index 6 from a UINT32_MAX range.
  A [loan test](MLIR/Sys/LoanTests.lean) detects a conflicting write
  on the first iteration even when a break skips all further iterations.

### Decreasing while loops

- [Interpreter tests](MLIR/Sys/FlowTests.lean) cover shadowed measures,
  nested jumps, empty loops, stalled progress, exhaustion and failed assertions.
  [Proof tests](MLIR/Sys/Tests.lean) reject a missing assertion precondition
  and a constant progress measure.
- [Gcd](Example/Gcd.lean) proves agreement with `Nat.gcd` and preservation
  of the heap and history. The native checks compare 36 input pairs with
  Python's `math.gcd`, including consecutive Fibonacci numbers and UINT32_MAX.

### First match and early return

- [Flow tests](MLIR/Sys/FlowTests.lean) exercise nested returns, shadowing,
  mixed jumps, tagged results, empty loops and mismatched result types.
  [Proof tests](MLIR/Sys/Tests.lean) check that an incorrect predicate fails.
- [FirstLine](Example/FirstLine.lean) compiles to a native `scf.while`.
  Tests include empty input, UTF-8, embedded NUL and a long suffix after a match.

### Verified early loop termination

- The Decimal native test checks for `scf.while`. The [flow tests](MLIR/Sys/FlowTests.lean)
  check that a different condition or a different returned value prevents
  early termination. They also exercise a stopped loop with a UINT32_MAX
  bound and a body that would fault if reached.

### 2026-12-24 — Read-only scan proofs

- The four examples now use Lean's VC generator. A separate regression
  checks that a subtraction model fails for an addition loop, then proves
  the correct model with `sys_scan` and `grind`. All four example contracts
  used only `propext`, `Classical.choice` and `Quot.sound` when checked
  with `#print axioms spec`. The Nix fallback also built and ran Decimal.

### 2026-12-24 — Loop control

- [Flow tests](MLIR/Sys/FlowTests.lean) cover nested loops, multiple mutable
  variables, skipping division by zero and breaking before an uninitialized
  load. The parser rejects jumps outside loops and code after an unconditional
  jump.
- `python3 MLIR/Example/check.py` ran all four standalone programs. Decimal
  covered ignored separators, invalid initial bytes, embedded NUL, trailing
  data, empty input and unsigned wraparound.

### 2026-12-24 — Schedule validation

- The [benchmark](bench_transpose.py) checked all four proposals. CPU median
  microseconds per call in one Apple Silicon run over ten batches were

  | Shape | Scalar | xy/xy | xy/yx | yx/xy | yx/yx |
  | --- | ---: | ---: | ---: | ---: | ---: |
  | 31×49 | 2.49 | 3.53 | 3.55 | 3.21 | 3.28 |
  | 256×256 | 45.58 | 56.23 | 56.81 | 44.26 | 44.85 |
  | 1024×1024 | 902.12 | 1099.71 | 1022.73 | 918.42 | 809.00 |

  The fastest schedule differed across sizes. These CPU measurements do
  not predict device performance.

### 2026-12-24 — Virtual memory and interrupts

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and
  `python3 MLIR/check.py` passed. Both index widths checked 80 translations
  each against an independent bit-mask calculation, including empty tables,
  each permission combination and UINT32_MAX.
- Lean checked the user privilege restrictions, page translation and
  preservation of accepted device input through arbitrary service prefixes.

### 2026-12-24 — Tiled transpose

- `python3 MLIR/check.py` generated PTX for sm_80 and checked its global
  load, shared store, barrier, shared load and global store. It ran both
  the scalar Sys function and the serial tile schedule against independent
  expected results for 72 rectangular shapes. Input preservation and output
  guards passed. No NVIDIA hardware was used.

### 2026-12-24 — SPSC queue

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and
  `python3 MLIR/check.py` passed. The native tests check acquire-release OR
  and exchange around the payload access for both index widths. Separate
  threads delivered 1024 words at each capacity of 1, 3 and 64, including
  zero and UINT32_MAX. Deterministic checks cover full and empty attempts.
- `lake build MLIR.Sys.QueueRefinement` checked the mapping from the Sys
  postconditions to the queue model.

### 2026-12-24 — Source proof automation and native entry points

- The [VCGen adapter](MLIR/Sys/VCGen.lean) and `grind` prove `Pages`.
  Regression tests cover a missing nonzero premise, unequal heaps, policy
  replies, the loop rule and successful atomic operations.
- `python3 MLIR/Example/check.py` confirmed `@main` in each MLIR and LLVM
  module and ran the binaries without a C driver. Cases include invalid
  numbers and arities, byte lengths around 4096, embedded NUL, high bytes,
  a stream over 1 MiB, empty slices and wrapping arithmetic.

### 2026-12-24 — Standalone native examples

- `python3 MLIR/Example/check.py` built and executed three independent
  Lean sources. Pages covered 30 number pairs and four invalid invocations.
  WordCount handled UTF-8 bytes, empty input, embedded NUL and streamed
  input larger than its first buffer. PrefixSum covered empty, singleton,
  wrapping and longer inputs. The runner also found MLIR through Nix.
- [Atomic operations](MLIR/Atomic.lean) and their [lowering](MLIR/Sys/Compile.lean)
  are in progress for M11. A lowering probe for each index width produced
  acquire-release LLVM atomic OR and exchange. The current compiler theorem
  covers sequential execution. The concurrent queue proof remains open.

### 2026-12-24 — Stored values and byte access

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and
  84 native entries passed. Each byte-order and index-width combination
  performed 2,064 byte exchanges. Each index width also checked 441 record
  stores and reloads, including nonzero offsets, both tags and sentinels.
- [Byte tests](MLIR/Sys/ByteTests.lean) check out-of-bounds access,
  uninitialized partial writes and shift wrapping. [Storage tests](MLIR/Sys/StoredTests.lean)
  exclude handles and reject malformed booleans and overflowing ranges.
  The compiler, byte and storage proofs use only `propext`,
  `Classical.choice` and `Quot.sound`.

### 2026-12-24 — M10 vectorization

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and
  78 native entries passed. Both vector builds matched Python on all
  214 shapes. [Lean tests](MLIR/Sys/MatrixTests.lean) cover short,
  uninitialized and wrapping accesses and both four-word loan events.
- The compiler, optimizer, validator and matrix proofs depend only on
  `propext`, `Classical.choice` and `Quot.sound`. The benchmark ran twice
  with the same ranking for the fastest kernel.

### 2026-12-24 — Specialization, loop fusion and scalar matrices

- The Lean build, tests and all 76 native entries passed. Each index width
  checked 169 scratch writes and 70 inputs for each reduction kernel.
  The specialized IR has one store, one load and no length query, branch
  or allocation. The fused IR has one loop in place of two.
- Each B layout passed 214 shapes at each index width, including zero
  dimensions. Python checked every output word, both inputs and sentinels.
  Lean rejects output aliasing, overflowing extents and uninitialized input.

### 2026-12-24 — Verified optimization

- The Lean build, tests and 66 native entries passed. At each index width
  both versions of the [example](MLIR/Sys/OptimizeExample.lean) matched the
  independent formula on 81 pairs. Before downstream optimization, emitted
  multiplication sites decreased from four to one. The conditional and
  unreachable division disappeared.
- [Lean tests](MLIR/Sys/OptimizeTests.lean) cover a repeated expression
  inside a loop, alias propagation into a call, invalid tags, wrapping,
  preservation of unused effects and repeated application of the pass.

### 2026-12-24 — Iteration, arrays and foreign contracts

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all 62
  native entries passed. Each index width ran 335 filtered means, four
  257-word table fills with a sentinel, and 49 linked remainder cases.
  The C test aborts on a zero divisor. The IR check counts two call sites
  and a single declaration.
- Lean checks shadowing, invalid assignments, mismatched extents, invalid
  static indices, rejected Lean callbacks, incorrect replies, excluded
  arguments and reserved names. The compiler and the new specifications
  depend only on `propext`, `Classical.choice` and `Quot.sound`.

### 2026-12-24 — Owning boxes and M9

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and 56 native
  entries passed. Each target ran 1,820 arena scenarios over nine capacities,
  comparing every word and the result against Python. Each box build
  checked 25 pairs of inputs and exactly one four-byte allocation and free.
- [Lean tests](MLIR/Sys/ArenaTests.lean) exercise exhaustion, exact fits,
  overflow, stale tickets, reads before initialization after reuse,
  out-of-order release, borrowed storage and deallocated boxes.
- The allocator, box and compiler proofs inspected used only `propext`,
  `Classical.choice` and `Quot.sound`. The logical reset of initialization
  facts used no axioms.


### 2026-12-24 — Proof-guided construction and M8

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and 52 native
  entries passed. Each hash map build ran 16,313 calls on eight capacities
  from one to 257 buckets. The tests checked return values, the affected
  words, reset contents and trailing guards against Python dictionaries.
- [Lean tests](MLIR/Sys/HashTests.lean) cover zero buckets, insufficient
  storage, size overflow, duplicate keys, misplaced keys, malformed occupancy,
  full buckets and slot reuse. An interpreter run starts with uninitialized
  storage, fills a bucket and looks up a stored zero after a failed insert.
- Inspected map proofs used only `propext`, `Classical.choice` and
  `Quot.sound`. The builder rules used only `propext` and `Quot.sound`.


### 2026-12-24 — Data representations and pattern matching

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and 50 native
  entries passed. On each index width, 399 span runs matched Python and
  240 vector lookups matched optional list indexing. The allocation shim
  verified growth and release on every lookup.
- [Data tests](MLIR/Sys/DataTests.lean) check nested tags, reordered arms,
  incorrect arity, missing constructors, bad padding, invalid input and
  rejection of recursive derivation. The loan tests distinguish accessing
  two fields of the same pair after an intervening write.
- The inspected compiler and audit proofs used only `propext` and
  `Quot.sound`. The generated data laws and the example contracts also
  used `Classical.choice`.

### 2026-12-24 — Borrowed windows, loan inference and pool reuse

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all 46
  native entries passed. For each index width, 1,192 updates matched
  [the Sys interpreter](EmitExample.lean) and Python. Range sums matched
  Python on 34,071 ranges including empty windows. Each pool build
  restored all words after three consecutive uses of each of 873 layouts.
- [Loan tests](MLIR/Sys/LoanTests.lean) exercise aliases, shared readers,
  parent and child writes, last use, control flow, returned windows, loop
  accumulators, invalid extents and release with a live empty loan.
  [Pool tests](MLIR/Sys/Tests.lean) cover empty lists, overflow and underflow.
- The checked compiler, erasure, window example and diagnostic equivalence
  proofs used only `propext` and `Quot.sound`. The inspected handler
  completeness, lifetime and pool proofs also used `Classical.choice`.

### 2026-12-24 — Arena ownership and M7

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all
  40 native entries passed. Each index width covered 48 construction
  sizes through 65,537 nodes. The [allocation checks](check_alloc.c)
  measured one arena of the expected byte extent and one matching release.
- [Standalone reversal](check.py) covered all 874 permutations of zero
  through six scattered nodes at each width. Every word matched the
  reference after reversal and again after reversing back.
- [Lean tests](MLIR/Sys/Tests.lean) reject duplicate links, a null node,
  an even offset, an out-of-arena traversal and an overflowing extent.
  The inspected list proofs used only `propext`, `Quot.sound` and
  `Classical.choice`.

### 2026-12-24 — Dynamic allocation and M6

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all 36
  entries in [check.py](check.py) passed. Each native vector build matched
  48 input sizes through 65,537 words. A [test allocator](check_alloc.c)
  checked the byte size of each allocation, release order and cleanup.
  The checksum, original input and trailing canary matched on every case.
- [Lean tests](MLIR/Sys/Tests.lean) cover refusal, byte and doubling limits,
  borrowed buffers, empty allocations, double release, stale references
  after growth, uninitialized spare space and incompatible permissions.
- The compiler and verification-condition proofs used only `propext` and
  `Quot.sound`. The inspected vector and ownership proofs also used
  `Classical.choice`.

### 2026-12-24 — Phase 4 separation rules and M5

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all
  34 entries in [check.py](check.py) passed. Each native parity build
  matched 156 independent updates covering lengths 0 through 33 and
  additional cases through 4,096 words. A neighboring word was unchanged.
- [Lean tests](MLIR/Sys/Tests.lean) cover interval automation, an explicit
  parity proof, rejected overlap, shared reads and writing an uninitialized
  slot. The inspected frame, strided update and parity proofs used only
  `propext`, `Classical.choice` and `Quot.sound` across the checks.

### 2026-12-24 — Sys loops and M4

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all
  32 native entries passed. [Tests](MLIR/Sys/Tests.lean) include zero
  iterations, a fault in the second iteration, large shifts, duplicates,
  missing keys and the largest unsigned word.
- [Native search](check.py) matched Python's `bisect_left` with an exact
  match check on 8,433 probes per index width. Cases included every sorted
  list of length zero through six over six representative words, plus
  lengths around 32, 256 and 65,536. Every input buffer remained unchanged.
  The shared-language sum matched Python's wrapping sum at both widths.
- `#print axioms` reported only `propext` and `Quot.sound` for fold
  verification, evaluation, lowering, compilation, summation and exchange.
  The binary search proofs also used `Classical.choice`.

### 2026-12-24 — Sys slices

- `lake build MLIR.Tests mlirExample` and all 28 native entries passed.
  Lean tests cover the maximum signed byte extent on the 32-bit target,
  the first oversized slice, the maximum word count on the 64-bit target,
  a mismatched descriptor and an out-of-bounds load.
- [Native checks](check.py) exercised both widths on 282 index and size
  combinations each, including empty slices and indices through 2³² − 1.
  Each comparison checked the old value, entire allocation and a canary.


### 2026-12-24 — Sys branches and function calls

- `lake build MLIR.Tests mlirExample`, `lake build` and `lake test` passed.
  [Source tests](MLIR/Sys/Tests.lean) include an unreachable invalid read,
  a reference selected by a branch, mismatched branch types, calls with
  incorrect arguments and rejection of a plain Lean function.
- All 26 native entries passed. `sysBounded` matched Python on 216 triples
  including zero divisors. `sysTwice` matched the expected intermediate
  and final words on 81 pairs and preserved the adjacent word.
- `#print axioms` on evaluation, verification-condition generation,
  lowering and compilation reported only `propext` and `Quot.sound`.
  The two example proofs also used `Classical.choice`.

### 2026-12-24 — Verified Sys lowering

- `lake build MLIR.Tests mlirExample` passed. The proofs cover every
  straight-line constructor, including allocation and deallocation, for
  arbitrary well-typed inputs satisfying the supplied source contract.
- All 24 entries in [check.py](check.py) passed. The two native versions
  of `sysIncrement` matched the original Lean denotation and independent
  arithmetic on 81 input pairs each, preserving a neighboring word.
  `sysSquare` exercised allocation, initialization, loading and release.
  `sysDivide` exercised a nonzero divisor contract.

### 2026-12-24 — Phase 3 shared source language

- `lake build MLIR MLIR.Tests mlirExample`, `lake build` and `lake test` passed.
  [Source checks](MLIR/Sys/Tests.lean) include the infinite counter, invalid
  syntax and operands, uninitialized and stale reads, a refused allocation,
  zero division, and proofs for arbitrary word inputs.
- `#print axioms` on the monad laws, machine safety agreement, fuel
  monotonicity, `Program.wp_sound`, triple safety and postcondition rules,
  and the update, round-trip and division proofs reported only `propext`
  and `Quot.sound` across the checks.
- `python3 MLIR/check.py` passed all twenty existing native examples.
  The new language has Lean tests only at this stage.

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
