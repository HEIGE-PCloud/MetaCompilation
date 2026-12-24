# Sys

Sys is a systems programming language embedded in Lean. A programmer writes
a `sys%` program and proves a source contract. The compiler derives a safety
certificate and a behavior refinement proof for the target program. It never
asks the programmer to prove anything about generated code.

## Pipeline

```text
sys%  →  Sys.Program  →  Sys.Certified  →  optional verified passes
                                                   ↓
                                        Sys.Target.MLIR.compile
                                                   ↓
                                          MLIR.SSA.Verified
                                                   ↓
                                    trusted emission and native tools
```

| Import | Responsibility |
| --- | --- |
| [`Sys`](Sys.lean) | Syntax, semantics, contracts, proof automation, ownership, data structures and source transformations |
| [`Sys.Target.MLIR`](Sys/Target/MLIR.lean) | First compilation target. Translates typed source programs to MLIR, proves refinement and supplies CLI adapters |
| [`MLIR`](../MLIR/MLIR.lean) | Standalone typed IR, dialect semantics, safety and emission |
| [`MetaCompilation.Runtime`](../MetaCompilation/Runtime.lean) | Shared model of memory, effects, index widths and typed variable references |

The source library and MLIR build independently. For a source-only file,
use `import Sys`. For compilation add `import Sys.Target.MLIR`. For shared
types such as `Heap` and `Policy`, use `open MetaCompilation.Runtime`.
Each target consumes
source certificates and supplies its own translation and simulation theorem.
The [MLIR implementation](Sys/Target/MLIR/Compile.lean) exposes the verified
function as `compiled.target` and the proof as `compiled.refines`.
The target evaluator takes `World.ofHandler handler heap []`. The proof
relates its result, final heap and complete request history to the source
for every handler permitted by the policy. The history and handler exist
only in the model and add no parameters to the native function.

```sh
lake build Sys Sys.Tests
lake build SysMLIR Sys.Target.MLIR.Tests sysExample
lake exe sysExample sysSearch
python3 Sys/check.py
python3 Sys/Example/check.py
```

The [roadmap](#roadmap) tracks [program milestones](#program-milestones)
and the [verification log](#verification-log). The early, standalone IR
milestones live in [the MLIR roadmap](../MLIR/README.md#roadmap).

**M0–M12 implemented.** See [practical language work](#practical-language-work)
for the application tests and remaining work. The four Phase 8 experiments cover specific programs.
Phase 7 remains deferred. The current Sys compiler supports finite programs
with bounded loops, decreasing tail calls and bounded self-recursion. See [the language](#the-sys-language) for its scope.

Try [standalone Sys programs](Example/README.md) with one command.
Each file includes the program, its source proof and the verified compiler
invocation. The [typed CLI](Sys/Target/MLIR/CLI.lean) adds a trusted native MLIR
`@main` that uses platform routines for I/O. The runner leaves a native binary, MLIR and LLVM IR under
`.lake/build/Example/`.

```sh
./Sys/Example/run Pages 4097 4096
./Sys/Example/run Gcd 1071 462
./Sys/Example/run FloorDiv 4294967289 3
./Sys/Example/run Binomial 20 10
./Sys/Example/run WordCount "one  two three"
./Sys/Example/run PrefixSum 3 1 4 1 5
./Sys/Example/run Decimal "1_024KiB"
printf 'hello\nthere' | ./Sys/Example/run FirstLine
printf 'Hi, Sys!\n' | ./Sys/Example/run Upper
printf 'aaabbccca' | ./Sys/Example/run Squeeze
printf '\144\001\376' | ./Sys/Example/run Undelta
```

## The Sys language

The [source syntax](Sys/Syntax.lean) uses Lean's `do` parser. Each
accepted form builds a [typed source program](Sys/Program.lean).

```lean
import Sys
open MetaCompilation.Runtime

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
| Types | `Cell` (one word), `Slice` (contiguous words), `Window`, `WindowMut`, signed and unsigned [machine integers](#machine-integers), `Bool`, `Unit`, products, `Sum`, `Option` and types with `Representation` |
| Data | `make T.ctor args`, `field T.name x`, pairs, `fst`, `snd`, `some x`, `none T`, `inl`, `inr`, exhaustive `match` |
| Expressions | Variables, `()`, parentheses, Boolean and integer literals, `intCast T x`, wrapping `+`, `-`, `*`, unary `-`, bitwise `&&&`, `\|\|\|`, `^^^`, `~~~`, shifts `<<<` and `>>>` with counts modulo the operand width |
| Conditions | Integer `<`, `<=`, `>`, `>=`, integer and Boolean `==`, `!=`, Boolean `!`, `&&`, `\|\|`, `^^` |
| Statements | `let x := e`, `let x ← action`, sequenced actions, `assert test`, `if ... then ... else ...`, final action or `return e` |
| Locals and iteration | `let mut x := e`, `x := e`, `x ← action`, `for i in [:n]`, `for x in s`, `while test decreasing measure do`, `break`, `continue`, one-sided `if` and early returns |
| Calls | `call f x y`, `x.f y`, `foreign decl x y`, `return recur x y` with `decreasing`, `let z ← recur x y` with `recursion_depth` |
| Actions | `alloc`, `read p`, `write p x`, `free p`, `allocSlice n`, `release s`, `length s`, `get s i`, `set s i x`, `checkedDiv x y`, `checkedRem x y`, `atomicOr s i x`, `atomicSwap s i x`, `dot4 a i b j`, `call f x y`, `fold n init fun i acc => do ...` |
| Borrows | `borrow s start count`, `borrowMut s start count`, `narrow w start count`, `reborrow w start count`, `width w`, `peek w i`, `poke w i x` |

For example, `return x * x` builds a multiplication node. Writing
`return square x` fails even if Lean has a definition of `square` in scope.
That definition can still appear in a postcondition. There is no constructor
that embeds an arbitrary Lean function or semantic action in a program.

Conditions combine pure, total expressions. Both operands are evaluated.
Use an `if` statement to guard an action such as `checkedDiv` or a memory
access. The [division test](Sys/IntegerTests.lean) discharges both safety
conditions with `sys_vcgen <;> sys_int` after unfolding the definition.

```lean
def safeQuotient := sys% (x : Int16, y : Int16) do
  if y == (0 : Int16) || (x == (-32768 : Int16) && y == (-1 : Int16)) then
    return (0 : Int16)
  checkedDiv x y
```

[AsciiPreview](Example/AsciiPreview.lean) combines ranges and exclusions
to filter binary input while preserving offsets. [Upper](Example/Upper.lean)
and [NormalizeLines](Example/NormalizeLines.lean) use the same operators.

An `if` can return a value to a surrounding binding. The branches must
agree on their result type. Only the selected branch executes. For example,
the following function can divide safely for every input.

```lean
def bounded := sys% (a : UInt32, b : UInt32, limit : UInt32) do
  let q ← if b == 0 then return 0 else checkedDiv a b
  if q < limit then return q else return limit
```

Use `call` with a typed Sys program. Arguments can be local variables,
literals or pure Sys expressions. For example, `call increment p (n + 1)`
and `p.increment (n + 1)` generate the same typed program. The elaborator
binds each computed argument once in source order. Bind an effectful
argument explicitly with `let x ← ...` before the call. This rule also
applies to `recur` and `dot4`.

A [contract](Sys/Safety.lean) takes the
incoming history, environment and heap. Its postcondition can say which
memory is unchanged. [The caller proof for twice](Sys/Examples.lean)
uses `incrementSpec.use` twice without unfolding the callee. Ordinary calls
form an acyclic graph. A [recursive function](#bounded-self-recursion) can
also invoke itself.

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

[Loop lowering](../MLIR/MLIR/SSA/Range.lean) widens the unsigned bound to
`i64` before the signed `scf.for` comparison. The [simulation proof](Sys/Target/MLIR/Compile.lean)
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

[The proof](Sys/Iteration.lean) uses a wrapping sum and only divides
when the count is positive. A slice loop captures the descriptor on entry
and reads each element from live storage. Range loops accept `[:n]` and
`[0:n]`. An early return can leave through an `if` or `match` in the
enclosing block. Inside either kind of `for`, use `continue` to skip the
rest of the current iteration or `break` to leave the innermost loop.
[Decimal](Example/Decimal.lean) demonstrates both. Assignments before a
jump survive. A loop containing `break` carries a stop flag and bypasses
the entire body, including the implicit slice load, on subsequent iterations.
The source denotation still advances its counter. The [evaluator](Sys/Eval.lean)
recognizes the branch that returns the unchanged loop state when the stop
flag is set. It proves that the remaining iterations preserve the state,
heap and history. The [loan checker](Sys/Audit.lean) uses the same
test. A [simulation proof](Sys/Target/MLIR/Compile.lean) connects it to the
[native loop](../MLIR/MLIR/SSA/Range.lean), which uses `scf.while` to exit
immediately. Ordinary counted loops keep `scf.for`.

A `return` leaves the enclosing program even from nested loops. A separate
flag distinguishes a function return from an inner `break` when both appear.
The loop needs an initial value for its inactive return slot.
`LoopSlot` uses `Representation.Padding` when available. For handles it
requires a binding of the same type in the incoming scope. It also builds
products of these values. It never invents a null handle.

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
[lowering proof](Sys/Target/MLIR/Compile.lean) permits erasing the checks.
Use ordinary branching to handle invalid runtime input.

The [`sys_while` tactic](Sys/VCGen.lean) accepts a value invariant
and a natural-number measure for loops preserving the heap and history.
Its invariant takes a stop flag followed by the carried state. Mutable
locals are bundled newest first. Use `while_rule` directly for an invariant
that tracks memory or events. The executable interpreter and native loops both stop early.

### Machine integers

Sys accepts `Int8`, `Int16`, `Int32`, `Int64` and their unsigned counterparts.
A bare numeral has type `UInt32`. Write `(-1 : Int8)` or `(32 : UInt64)` to
select another type. The syntax checks the range before encoding the literal.
Operands must have the same type, including shift counts.

```lean
def mulHigh := sys% (x : UInt32, y : UInt32) do
  let a := intCast UInt64 x
  let b := intCast UInt64 y
  return intCast UInt32 ((a * b) >>> (32 : UInt64))
```

[MulHigh](Example/MulHigh.lean) proves a result about unbounded natural numbers.
[Q15](Example/Q15.lean) uses signed samples and an arithmetic right shift.
Arithmetic wraps at the operand width. Signedness selects the ordering for
integer comparisons, the fill bit for `>>>` and the extension rule when
widening. Narrowing keeps the low bits. Changing only signedness preserves the bit pattern.
For shifts, Sys reduces the count's bit pattern modulo the width before
[lowering](Sys/Target/MLIR/Lower.lean) the shift, even for a negative count.

The [source model](Sys/Integer.lean) uses bit vectors for the added widths.
The [representations](Sys/Representation.lean) connect them to Lean integers.
[Record and array storage](#record-and-array-storage) handles casts to and
from the underlying words. Direct slice and cell access, loop bounds and
numeric CLI arguments still use `UInt32`.

### Checked integer division

`checkedDiv` and `checkedRem` work on all eight integer types. Signed
division truncates toward zero. A nonzero signed remainder takes the
dividend's sign. For example, −7 divided by 3 gives quotient −2 and
remainder −1. Both operations require a nonzero divisor. For signed
operands the source proof must also rule out the minimum value divided
by −1, including for remainder. These are proof obligations. A certified
caller can use a guard to handle either case without executing the operation.

```lean
def divideOrZero := sys% (x : Int16, y : Int16) do
  if y == (0 : Int16) then return (0 : Int16)
  if y == (-1 : Int16) then return (0 : Int16) - x
  checkedDiv x y
```

After unfolding the program, `sys_vcgen <;> sys_int` or `sys_wp <;> sys_int`
can discharge the arithmetic safety conditions for these guards.
[FloorDiv](Example/FloorDiv.lean) proves a stronger postcondition. It adjusts
the quotient for opposite signs and a nonzero remainder, then proves the
returned bit pattern equals Lean's `Int.fdiv` reduced to 32 bits.

### Tail recursion

A function can declare a `decreasing` word expression over its parameters.
Use parentheses for a compound expression. Each path must return an answer
or transfer control to the next call with `return recur`. The new arguments
are evaluated together in the caller's scope. The measure compares the
new parameters with the original parameters, even under local shadowing.

```lean
def raiseAcc := sys% (base : UInt32, n : UInt32, acc : UInt32) decreasing n do
  if n == 0 then return acc
  if (n &&& 1) == 1 then
    return recur (base * base) (n >>> 1) (acc * base)
  return recur (base * base) (n >>> 1) acc
```

[Power](Example/Power.lean) proves the result for every base and exponent
using `sys_tailrec`. Its invariant is that the accumulator times the current
power equals the original power in wrapping word arithmetic. The tactic
takes an invariant over the parameters in declaration order and a natural
rank. Open `Sys.WordBounds` for `grind` rules about decrements and halving.
For a changing heap or event history, apply `Program.tailRec_rule` directly.

The [source proof](Sys/TailRec.lean) relates recursive execution to a first
call followed by a bounded loop. An initial measure of zero still runs the
base case. Even the maximum word needs no extra bit for the loop count.
Failure to decrease or to finish within the bound causes an assertion fault,
so a certified program must rule out both. The MLIR target uses the existing
early-exit loop with constant call depth. The result needs a `LoopSlot`
for the inactive answer.

### Bounded self-recursion

Use `recursion_depth` with a natural number literal and the result type when
a caller needs to do work after a recursive call. For example, the two
recursive results in [Binomial](Example/Binomial.lean) are added together.

```lean
def choose := sys% (n : UInt32, k : UInt32) recursion_depth 21 : UInt32 do
  if k == 0 then return 1
  if n == 0 then return 0
  let left ← recur (n - 1) (k - 1)
  let right ← recur (n - 1) k
  return left + right
```

The depth counts simultaneously active invocations of this function, including
the entry. Both children get the same remaining depth. They execute in order
and the second sees the heap and request history left by the first. Exhaustion
is an assertion fault, so certification must rule it out. The example checks
`n ≤ 20` before calling `choose`. A path from row 20 down to row 0 fits
exactly 21 frames.

The [source rule](Sys/Recursion.lean) `Program.recFun_correct` takes a natural
rank over arguments, heap and history. Show that the precondition bounds
the rank strictly below the declared depth, then prove one invocation with
the contract available on smaller inputs. After `sys_wp`, `sys_recur ih`
uses this hypothesis, tries `grind` on the decrease and precondition, and
leaves the continuation and any remaining conditions as Lean goals.
The typed scope checks the arguments and result of each `recur`. Ordinary
functions cannot capture the caller's recursive reference. Mutual recursion
is still unsupported.

The [compiler proof](Sys/Target/MLIR/Compile.lean) relates recursive calls by
induction on available depth. Each recursive definition emits one private
MLIR function per ordinary call site. Calls inside the definition refer to
that same symbol. The native program carries no depth counter. The model
bounds frames, and the platform must provide sufficient native stack space.
Use [tail recursion](#tail-recursion) when a constant stack is important.

### In-place mapping and binary filters

[Slice.mapInPlace](Sys/Map.lean) specializes a loop to a verified
`PureFn UInt32 UInt32`. Its contract proves that the resulting contents
are `xs.map fn.model`. The loop invariant separates the mapped prefix from
the untouched suffix. It preserves the allocation's ownership bit, all
other heap entries and the complete request history.

[Upper](Example/Upper.lean) supplies a word function and a proof for the
ASCII lowercase range. Its `main` is just `IO.println (CLI.map upper)`.
The compiler derives the traversal and target proofs automatically.
Its traversal uses the stateless case of the streaming loop below.

### Stateful streaming filters

`CLI.map` streams a verified word function over bytes.
For a stateful filter, supply an initial state and a [`Stream.Step σ`](Sys/Stream.lean)
to `CLI.stream`. Each step consumes a state and one zero-extended byte,
then returns a new state and either `none` or `some word`. The driver
writes the low byte of each emitted word without adding a newline.

[Squeeze](Example/Squeeze.lean) uses `Option UInt32` to remember the
previous byte. Initially `none` means even a leading NUL is retained.
This is its complete runtime step.

```lean
sys% (input : Option UInt32 × UInt32) do
  let x := snd input
  match fst input with
  | none => return (some x, some x)
  | some prev =>
    if prev == x then return (some x, none UInt32)
    return (some x, some x)
```

The programmer proves this step against a Lean model. The library proves
the loop and its composition. `Stream.spec` tracks a compacted output
prefix and an untouched unread suffix. Since each step emits at most one
word, writing a result cannot overwrite unread input. `Stream.run_chunks`
proves equality of the final state and output with one uninterrupted run
for every partition. `Stream.run_map` specializes this result to `List.map`.
The [target theorem](Sys/Target/MLIR/CLI/Stream.lean) connects one compiled
invocation to the next state, output length and initialized prefix.

The trusted POSIX adapter reuses a 4 KiB byte buffer and a 16 KiB word
buffer. It drains each chunk before reading again, including on a short
write. No total input length is stored for stdin. The state must have a
`WordLayout`, so it cannot retain a handle into the scratch buffer.
This interface has no end-of-stream callback. Use `CLI.filter` for
length-preserving programs that need random access to the entire input.
That adapter buffers the full input and its byte count must fit in a
`UInt32`. Both interfaces operate on bytes.

### File input and output

Use `CLI.file initial step` to turn a certified `Stream.Step` into a native
command taking two paths. [NormalizeLines](Example/NormalizeLines.lean)
translates CRLF or CR to LF and preserves other bytes. A single boolean
tracks whether the last byte was CR, even across a read boundary.

```sh
work=$(mktemp -d)
printf 'first\r\nsecond\rthird\n' > "$work/input.txt"
./Sys/Example/run NormalizeLines "$work/input.txt" "$work/output.txt"
cat "$work/output.txt"
```

The [file adapter](Sys/Target/MLIR/CLI/File.lean) opens the input first and
uses exclusive creation (`wbx`) for the output. An existing destination,
including an alias of the input, causes failure. The exit code is 2 for
invalid arguments, 1 for open, transfer or close failure and 0 after a
successful transfer and both closes. A partial file may remain on error.
The adapter calls `fclose` once per successful open, in reverse order.

In the [file protocol](Sys/File.lean), each read contributes at most 4096 bytes.
The program drains the output before reading again. A zero-progress write with
bytes pending counts as failure. `Transfer.correct` proves that acknowledged
bytes are a prefix of the full transformation, with equality on success.
`Session.balanced` proves that all modeled exits discharge the open handles.
[The compiler theorem](Sys/Target/MLIR/CLI/Stream.lean) `file_chunk_refines`
relates each initialized byte chunk to the output prefix and next state of
the typed MLIR function. The native loop and host I/O remain trusted. These
claims assume a stable input and do not cover crash durability, concurrent
writers or atomic replacement.

### Binary records and EOF validation

[Gray16](Example/Gray16.lean) converts a headerless little-endian grayscale
raster to bytes. Its [parser](Sys/Binary.lean) buffers one low byte across
reads. A [separate function](Sys/Gray.lean) maps each unsigned 16-bit value
`x` to `(x + 128) / 257` with a widened intermediate. For every input the
reconstructed intensity is within 128 of the original. No file dimensions
or image headers are inferred.

```sh
work=$(mktemp -d)
printf '\000\000\000\200\377\377' > "$work/input.gray16le"
./Sys/Example/run Gray16 "$work/input.gray16le" "$work/output.gray8"
od -An -tu1 "$work/output.gray8"
# 0 128 255
```

`CLI.checkedFile initial step finish` compiles a `Stream.Step σ` and a
`PureFn σ Bool` in one module. `finish_refines` covers the validator applied
to the final state, including the initial state for an empty file. When
the transfer and both closes succeed, an invalid final state gives status
3. I/O failure takes precedence. `Gray.file_result` proves that all complete
pixels are returned, even when the file ends with a dangling byte.

[Proof automation](Sys/Function.lean) handles two common steps in the parser.
`sys_option prev using input` selects a match arm from the input representation
and discharges trivial returns. `sys_pure_call convert using (lo, x.toUInt8)`
applies a callee's source contract and substitutes its mathematical result.
Both leave outstanding caller obligations as source goals.

For proofs across records, [`File.invariant`](Sys/File.lean) reduces the
whole input to a base case and one more byte. The parser's invariant counts
twice the output length plus the pending byte, allowing for a byte already
present at entry. `Binary.chunk_bound` proves a read of up to 4096 bytes
emits at most 2048 complete samples. [A negative test](Sys/FileTests.lean)
shows why output length alone cannot justify the next step.

### Methods and foreign calls

Methods put the receiver first. For example, `x.f y` calls a typed Sys
program with arguments `x` and `y`. Primitives such as `s.set i v` use
the same spelling. [PureFn](Sys/Function.lean) packages a typed
program with its Lean specification and a proof for every input.
Specialization picks the program at construction time. [WordArray n](Sys/Array.lean)
checks a slice's extent, erases the size proof and supports static indices
of type `Fin n.toNat`. [The table example](Sys/ArrayExample.lean)
specializes a generator composed of two such programs.

[Foreign declarations](Sys/Foreign.lean) give a symbol and a partial
model for a terminating, memory-free function of two words returning a word.
`none` excludes an input. A wrong reply or excluded input faults in Sys.
[The caller](Sys/LinkExample.lean) proves the divisor guard and the
history of both requests. The compiler emits one declaration per imported
symbol under the reserved `sys_import_` prefix. The linker must supply a
deterministic implementation satisfying all reachable contracts for that
symbol. The model generates no runtime check. The compiler theorem relates
the result and final heap. It does not certify C code or the native call trace.

[Byte access](Sys/ByteAccess.lean) exposes `load order`, `store order`
and `exchange order` on slices. Bind the specialized program to a name
and call it with a byte offset. Reads zero-extend and writes take the low
eight bits. A partial write needs an initialized containing word. The proof
relates the entire final heap to a one-byte store on the encoding in the
selected byte order, independent of host byte order.

### Record and array storage

[WordLayout](Sys/WordLayout.lean) computes a fixed word layout from
a Lean type with `Representation`. Integers up to 32 bits and booleans
take one slot each. The [integer encoding](Sys/IntCodec.lean) sign-extends
narrow signed values and zero-extends narrow unsigned values. Both 64-bit
types use two slots, low word first. Unit takes none. A product concatenates
its components, including tags and canonical padding. The [typed storage proof](Sys/Stored.lean)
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

[The executable example](Sys/StoredExample.lean) uses `layout.store`
and `layout.load` at a dynamic word offset. Its contract preserves other
slots, the ownership flag and other allocations.

For [arrays](Sys/StoredArray.lean), use `layout.getAt` and `layout.setAt`
with an element index. For example, this stores a whole record at index
`i`, given the declaration of `Entry` above.

```lean
def replaceEntry :=
  let put := layout.setAt
  sys% (s : Slice, i : UInt32, x : Entry) do
    call put s i x
```

`layout.FitsAt s i` requires the entire element to fit, with arithmetic
over natural numbers. It rules out wraparound when multiplying by the
record width. `setAtSpec` supports writes to uninitialized space.
For an initialized array, `layout.Elements s h xs` relates a slice to a
Lean list. `arrayGetSpec` reads the corresponding element. `arraySetSpec`
proves the new list is `xs.set i.toNat v` and frames other allocations.
`Elements.set` uses disjoint word ranges to preserve each other record.
The [timestamp example](Sys/StoredExample.lean) stores six words per sample
and reads a channel's corrected 64-bit time.

Stream state uses the scalar register types directly. [Undelta](Example/Undelta.lean)
keeps a single `UInt8` across reads and reconstructs byte values modulo 256.

The [interpreter](Sys/Program.lean) maps `increment` and an environment
to a [`Sys UInt32` computation](Sys/Core.lean). Each observation budget
counts requests, silent transitions and the terminal outcome. Straight-line
atomic operations compose without extra transitions. The computation uses
the word heap and records the history of replies, including on exhaustion.
Division by zero and refusal of `alloc` or `allocSlice` are explicit faults.
`tryAlloc` exposes a refusal as a branch.

The [`sys_wp` tactic](Sys/Safety.lean) reduces a source triple to
conditions on the inputs, heap and permitted replies. A proof guarantees
that no finite execution faults and that every return satisfies the
postcondition. Termination is a separate property. The [examples](Sys/Examples.lean)
prove that `increment` returns the old word and updates only the specified
cell, and that an allocation, write, read and free returns the square under
a reliable allocator. They also show a source certificate for division.

[Source tactics](Sys/Automation.lean) can share work with manual
proofs. `sys_auto` runs symbolic execution and tries simple path conditions.
`sys_bounds` handles unsigned arithmetic, including wrapping addition.
`sys_slice rep` uses a `Slice.Models` hypothesis to discharge a length or load,
or produce the updated list model for an indexed store. `sys_loop inv`
produces initialization, preservation and exit goals.

The [slice library](Sys/Slice.lean) registers the length of a live
slice with `@[grind →]`. A multi-pattern equates two lists only when both
describe the same slice in the same heap. A prefix fold advances when its
successor occurs and the index is in bounds. For arithmetic proofs,
`open scoped Sys.WordBounds` enables rules for guarded subtraction,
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
See [the tests](Sys/CoreTests.lean) for examples and counterexamples.

The optional [VCGen adapter](Sys/VCGen.lean) interprets Lean's
`Std.WP` directly through `Sys.Triple`. `sys_vcgen` expands the program's
denotation, runs Lean's experimental `vcgen` and simplifies the obligations.
The `@[spec]` rules cover atomic steps, policy requests, fresh allocations,
slice release, checked division and folds starting at zero. They preserve
the existing fault and history semantics. Use `sys_wp` for structured
programs where the continuation needs to stay visible under a heap witness.
Both tactics produce proofs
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

To start from a specification, use [`Builder.Task`](Sys/Builder.lean).
Each refinement builds typed syntax and leaves local safety goals.
`Builder.branch` provides the relevant condition in each arm. `Builder.step`
and `Builder.call` carry the callee's result and contract into the next
step. `Builder.fold` exposes initialization, preservation and exit.
Finish with `Builder.ret` or a `sys%` fragment via `Builder.finish`.
The [builder examples](Sys/BuilderTests.lean) compile a guarded
division, a call to sum and a loop via `builder.contract.certify`.
The initial environment, heap and history stay available to proofs only.

The [compiler](Sys/Target/MLIR/Compile.lean) accepts a `Sys.Certified` program.
It generates typed SSA, a safety proof and a refinement proof. The following
uses the source certificate for the example above.

```lean
import Sys.Examples
import Sys.Target.MLIR

def compiled := Sys.Target.MLIR.compile .p64 Sys.Examples.checkedIncrement
#eval compiled.target.emit "increment"
#check compiled.refines
```

For optimization, use `Sys.Target.MLIR.compileOptimized .p64 certificate Sys.optimize`.
[IndexedPass](../MetaCompilation/Program.lean) generalizes passes to typed
contexts, effectful results and execution configurations. The [Sys instance](Sys/Pass.lean)
requires equality of the entire computation for all inputs, preserving
every observation budget, heap, fault and possible reply. It also requires
preservation of target support under each allocation policy. Passes compose
with `thenP`. The compiler still proves refinement of the original program.
A [Replacement](Sys/Pass.lean) can specialize a particular program
using its source precondition.

[The optimizer](Sys/Optimize.lean) folds literal operations at word
width, prunes known branches and zero-trip folds, and reuses previously
bound pure expressions in nested scopes. [Partial renaming](Sys/Rename.lean)
removes unused pure bindings and propagates aliases, including in call
arguments. It leaves reads and potentially faulting or interactive operations
intact even when their results are unused. A malformed sum tag still faults.

[Translation validation](Sys/Validate.lean) can certify an independently
proposed replacement of a straight-line word return. The checker collects
coefficients across additions and right multiplication by constants. It
treats other subexpressions and terms beyond its depth budget as opaque.
Equal term lists suffice for equivalence. A failed comparison is inconclusive.
[Examples](Sys/OptimizeTests.lean) accept `x * 7 + 4` in place of
`x * 3 + (x + 1) * 4` and reject incorrect coefficients.

[Specialization](Sys/Specialize.lean) can eliminate a length query
and a bounds check when the contract proves the descriptor is live and
the index in range. [Scratch](Sys/SpecializeExample.lean) also removes
the fallback allocation. A reachable allocation request remains observable.
[Loop fusion](Sys/Fusion.lean) combines two independent pure reductions
over the same range. Each update sees its own accumulator, the common
index and the original inputs. [Moments](Sys/FusionExample.lean)
uses a nested `let moments ← do` block and combines sums and sums of squares.

[Evaluation](Sys/Eval.lean) agrees with the denotation under every
permitted handler. Each successful run produces the same encoded result
and final heap in SSA. The [simulation](Sys/Target/MLIR/Compile.lean)
also preserves the history of allocation and foreign replies. Later
requests can depend on those replies, including across calls and loops.

The ABI maps `UInt32` to `i32`, `Bool` to `i1` and both `Cell` and
`Slice` to identity-layout `memref<?xi32>` values. The descriptor covers
one word for a cell and the entire allocation for a slice. Unit uses a
zero `i1` internally and is erased on entry-point return. Callers must
respect the source contract and supply representable descriptors.
[The ABI bound](Sys/ABI.lean) is `4 * size < 2^(indexBits - 1)`
for a slice. Lean proves every `UInt32` size fits a 64-bit target.
[Access proofs](Sys/Target/MLIR/Memory.lean) cover exact unsigned casts on both
targets. [Slice.Models](Sys/Slice.lean) relates the allocation to a
list of initialized words. See [exchangeSpec](Sys/Examples.lean)
for a guard, an in-place update and preservation of unrelated allocations.

### Borrowed windows

The [source type](Sys/Program.lean) tracks a backing slice, start
offset, length and proof that the entire range fits. Window indices start
at zero. `borrow` creates a shared window, and `borrowMut` creates a
writable one. `narrow` preserves the parent's access mode. `reborrow`
always produces a shared child. A shared window cannot be written through
and neither kind supports `release`. Empty windows at the end are legal.

```lean
import Sys
open MetaCompilation.Runtime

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
before the last shared read produces a conflict. The [proofs](Sys/WindowExample.lean)
cover all initialized slices with two words available at `i`. A separate
example sums a range using its dynamic width and a loop invariant.

[Loan inference](Sys/Audit.lean) tracks the origin of each reference
through assignments, selected branches, calls, returns and loop-carried
values. It uses the actual allocation identity and absolute word range.
[Lifetime inference](Sys/Lifetime.lean) includes each descendant's
uses and proves the endpoint is minimal for that trace. A reference
returned to the caller stays live through the exit. Even an empty live
window blocks release. [The permission rules](Sys/Loan.lean) retain
access outside the borrowed range and restore the lender's permissions
when the loan ends.

A proof of `Sys.Loan.Checked` covers every permitted handler and input
in the precondition. It proves successful execution, a conflict-free
trace, liveness of returned handles and the supplied postcondition.
Use `.certify` to compile it. The following example needs no manual
reasoning about a heap or an MLIR operation.

```lean
import Sys
import Sys.Target.MLIR
open MetaCompilation.Runtime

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

def compiled := Sys.Target.MLIR.compile .p64 checked.certify
```

For symbolic memory, `sys_trace` exposes source executions. Supply
memory facts, then run `sys_loans` on the inferred trace. Unsolved
`Loan.At` goals carry the opening and conflicting event numbers, claim
and operation. For a concrete run, inspect `Program.analyze` and
`State.conflict`. Sites count memory events along the executed path
from zero, including incoming windows. They are independent of source
line numbers. [Tests](Sys/LoanTests.lean) illustrate both modes.

The checker deliberately keeps a parent loan alive while any descendant
is in use. Symbolic loops may need explicit invariants. Programmers can
still prove a source contract directly via `sys_wp` and separation rules.
That route has the same compiler safety and refinement guarantees. It
does not assert conformance to the optional loan discipline.

[Window lowering](Sys/Target/MLIR/Window.lean) uses `memref.subview` with a
dynamic offset and unit stride. The backing allocation stays in place.
For native conversion, run `--expand-strided-metadata --lower-affine`
before LLVM conversion as in [check.py](check.py).

### Lean data and pattern matching

Use `deriving Representation` on a Lean structure or finite, nonrecursive
inductive. The [derivation handler](Sys/Derive.lean) reads constructor
signatures and generates an isomorphism to products and sums. Lean checks
both inverse laws, a packing theorem per constructor, an evaluation theorem
per structure field and a branch-selection theorem per constructor.

```lean
import Sys
open Sys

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

The [span example](Sys/Span.lean) carries a record through a loop,
returns an inductive through a call and proves the result against a list fold.
Use `(x, y)`, `fst p` and `snd p` for products. Use `inl RightType x` or
`inr LeftType y` for a binary sum and match with `inl x` then `inr y`.
Named patterns use the qualified constructor and one variable per field.
They can occur in any order and must cover every constructor exactly once.

[Representations](Sys/Representation.lean) are structural. Equal Sys
shapes can share a runtime value. A domain contract can require that
`Representation.decode` succeeds or that the input equals the packing of
a model. Products flatten into multiple SSA operands, including in calls
and `scf.for`. A binary sum uses a word tag and both payload slots. Larger
inductives nest sums on the right. An option uses a word tag and one payload.
Decoding rejects unknown tags and nonzero inactive padding. A [match](Sys/Data.lean)
checks each tag it inspects. Its safety proof rules out invalid tags before
lowering to `scf.if`. It does not check unused bytes at runtime.

Derivation currently requires a monomorphic type in `Type` with explicit,
independent data fields. Recursive data needs a separate storage invariant.
Padding is available for scalar data and products of paddable data. There
is no dummy address for an inactive slice, cell or window. The loan checker
tracks both fields of a product independently.

### Owning boxes and stack allocation

[A box](Sys/Box.lean) owns an initialized word. `Box.create` initializes
it, `Box.get` reads it, `Box.replace` returns the previous word and
`Box.destroy` releases it. The [box example](Sys/BoxExample.lean)
proves that one allocation is added and released while the caller's heap
entries stay unchanged. Its policy assumes allocation succeeds.

[The arena](Sys/Arena.lean) allocates variable-sized regions in a
writable slice supplied by the caller. The first word holds the next free
offset. `Arena.format` starts an empty arena in at least one word.
`Arena.reserve` returns `none` without changing memory for a zero-size
request or insufficient capacity. Successful requests return a region
with a start offset and length. `Arena.release` accepts the newest live
region. The backing allocation stays with the caller.

The [model](Sys/ArenaModel.lean) proves that live regions are
disjoint. A proof-only ticket identifies an allocation lifetime.
Reusing a range gives it a new ticket and clears the logical initialization
facts. Bytes are not physically scrubbed. `Arena.get` requires the current
ticket, a bound and an initialization proof. `Arena.set` establishes that
the written word is initialized. These are contracts for the arena API.
Dropping to raw slice operations bypasses the arena's lifetime discipline.
The [scratch example](Sys/ArenaExample.lean) keeps one allocation live
across two nested scratch calls and releases everything in stack order.

### Fixed-capacity hash map

[The map](Sys/HashMap.lean) stores any 32-bit key and value, including
zero and `0xffffffff`. The caller provides a live slice of at least `5 * n`
words and a positive bucket count `n`. Initialization accepts uninitialized
storage. The map keeps the caller's ownership bit and leaves other allocations
unchanged. The handle is a Lean structure containing the slice and count.

```lean
import Sys
open Sys.Hash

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

The [model](Sys/HashModel.lean) describes the map as a function from
keys to optional values. The [storage proofs](Sys/HashMemory.lean)
connect each five-word row to a [bucket](Sys/HashBucket.lean).
The [table invariant](Sys/HashTable.lean) ensures that keys are
distinct within a row and hash to that row. `Models.unique` proves that
a concrete table determines one logical map. The [native example](Sys/HashExample.lean)
exposes reset, insert, erase and lookup with a caller-supplied fallback.

### Growable vectors

[Vec.Handle](Sys/Handle.lean) bundles storage and logical length.
Use `create`, `append`, `get?` and `destroy` with a single handle.
[The example](Sys/HandleExample.lean) builds a vector from two words,
looks up an arbitrary index and frees the buffer before matching on the
result. The proof relates lookup to Lean's optional list indexing.


[Vec](Sys/Vector.lean) provides `make`, `push`, `resize`, `atIndex` and
`dispose`. These lower-level operations pass a slice and a separate logical length.
Use the slice returned by each push. A push may retire the previous allocation.
Here the loop index provides the length before the next push.

```lean
import Sys
open Sys.Vec

def buildVector := sys% (src : Slice) do
  let n ← length src
  let empty ← allocSlice 0
  fold n empty fun i v => do
    let x ← get src i
    call push v i x
```

[The vector predicate](Sys/VectorMemory.lean) relates a live, owned
buffer to a list. The list covers exactly the initialized prefix. The
[ownership rules](Sys/Ownership.lean) separate the exclusive right to
release an allocation from permission to access individual words. A token
can coexist with a borrowed word. The release rule requires the whole
buffer, so every outstanding word loan must end first.

`allocSlice` requests a word count and faults on refusal. The source policy
`Sys.allocator t` grants exactly the requests whose byte extent fits the
target. The compiler discharges the policy check automatically for that
policy, for any policy on a 64-bit target, and for programs without dynamic
allocation. A custom policy for dynamic allocation on a 32-bit target
requires a proof that grants fit. The generated code assumes successful
allocation on certified paths using these operations.

[The full example](Sys/VectorExample.lean) builds a vector, computes
an order-sensitive checksum and disposes of the vector. The proof covers
every permitted input length for which growth fits. A sufficient bound
for either target is 2²⁸ input words. To emit the example, use
`Sys.Target.MLIR.compile .p32 (Sys.Vec.exampleSpec .p32).certify` or substitute `.p64`
in both positions.

### Recovering from allocation failure

`alloc` and `allocSlice` fault on refusal and require a reliable allocator
on every reachable request. Existing vector growth uses that interface.
To handle a refusal in the program, match on `tryAlloc` with a word count.

```lean
def capacity := sys% (n : UInt32) do
  match tryAlloc n with
  | none => return 0
  | some buf =>
    let size ← length buf
    release buf
    return size
```

The `none` arm receives no handle and the heap stays unchanged. The `some`
arm gets a fresh, uninitialized slice of exactly `n` words. It can use
ordinary ownership and borrowing rules. A zero-length request may produce
either result. A granted empty slice still needs to be released.
`open scoped Sys.Allocation` lets `grind` discharge immediate release of
fresh storage. The [releaseProbe proof](Sys/FallibleTests.lean) combines
this rule with `sys_vcgen` to cover all word counts and both replies.
[Reserve](Example/Reserve.lean) retries with a second capacity after a
refusal. Its contract covers the choices, order of requests, returned
capacity and final heap for every possible sequence of replies.

Use `fallibleAllocator t` for either index width or `Policy.unrestricted`
on a 64-bit target. The [compiler check](Sys/ABI.lean) requires that the
policy allow refusal at every request and allow success for every
representable size. It rejects proofs that assume success for `tryAlloc`.
This check also applies to calls inside the program and to optimized code.

The [native helper](Sys/Target/MLIR/Allocation.lean) computes the byte
extent in 64 bits and refuses unrepresentable sizes before calling
`malloc`. It tests for null before granting the slice. The `nobuiltin`
attribute keeps LLVM from eliminating allocation attempts whose result is
observable only through a null check. The host allocator, printed descriptor
layout and downstream lowering are trusted. A host that terminates a process
under memory pressure cannot return a refusal to the program.

### Arena-linked lists

[The list representation](Sys/Linked.lean) uses one owned slice.
Word zero stores the root link. Zero as a link means the end of the list.
Every nonzero link is an odd word offset into that same slice. It points
at a payload word followed by a next link. The [constructor](Sys/LinkedBuild.lean)
allocates `2 * n + 1` words and prepends each input element. The resulting
list is in reverse input order.

[The operations](Sys/LinkedOps.lean) take the arena and the list
length. They follow links, so a caller can supply nodes in any physical
order. Each node owns both words exclusively. The recursive separation
proof excludes repeated nodes and cycles. A root and heap determine a
unique sequence of addresses and values. Reversal rewrites links and the
root while preserving every live word outside the list. Traversal uses
the root as a cursor and restores it on return.

[The example](Sys/LinkedExample.lean) constructs the list, reverses
it, computes the checksum in input order, then frees the whole arena.
Its postcondition accounts for exactly one allocation and one retired
slot. This representation uses relative links. Individually allocated
nodes and links between allocations remain a separate representation
problem.

### Choosing a storage policy

The [pool](Sys/Pool.lean) reuses the linked arena's two-word slots.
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

## Roadmap

### Practical language work

The numbered examples exercise individual capabilities. To track how well
they work together in an application, use these follow-up checks. Each one
needs source proofs, verified lowering for any new operations and native
tests against an independent model.

- [x] Compute with signed and unsigned integers through 64 bits. Exercise widening, narrowing and signed shifts in [MulHigh](Example/MulHigh.lean) and [Q15](Example/Q15.lean).
- [x] Store these integers in [derived records and arrays](#record-and-array-storage). Check round trips, boundaries and preservation of neighboring fields.
- [x] Generalize [checked quotient and remainder](#checked-integer-division) beyond `UInt32`. Account for zero divisors and the minimum signed value divided by −1.
- [x] Extend the stream interface to [file input and output](#file-input-and-output) with explicit failure and resource cleanup contracts. Test partial transfers, empty files and errors.
- [x] Build a [multi-module file processing tool](#binary-records-and-eof-validation) with a binary record format. Compose separately verified parsing, transformation and output functions. Check malformed input and verify that memory use stays bounded as the file grows.
- [x] Use that tool to identify recurring proof obligations. Add reusable source rules and regression tests for both automatic proofs and cases requiring a programmer-supplied invariant.

### Application usability

The next test is whether an application can combine typed local state,
validation and output without adding a new compiler operation for each tool.

- [x] Combine comparisons, Boolean guards and unary arithmetic. Prove guarded signed division safe and run a [binary preview filter](Example/AsciiPreview.lean).
- [ ] Infer integer literals from typed operands and support explicitly typed local bindings. Reject out-of-range literals and implicit conversions between variables.
- [ ] Support output that expands the input, including partial writes and records crossing buffer boundaries. The current stream step produces at most one byte per input byte.
- [ ] Exercise those interfaces in a pair of standalone encoders and decoders. Prove round trips and check malformed input against an independent implementation.

Other limits include [bounded recursion](#bounded-self-recursion),
[representation derivation](#lean-data-and-pattern-matching) and the
[trusted native boundary](#phase-7--from-mlir-to-machine-code-deferred).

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

### Phases 0–2 — Typed MLIR and execution model

The [independent IR library](../MLIR/README.md#roadmap) tracks these phases
and the first three example compilers. Both libraries use the same runtime
definitions. The Sys frontend has no dependency on the IR or its printer.

### Phase 3 — Compositional verification (complete for finite Sys programs)

- [x] Prove [verification conditions for sequencing, cell operations and checked division](Sys/Safety.lean) sound under every permitted handler.
- [x] Extend the [rules and soundness theorem](Sys/Safety.lean) to branches and typed calls.
- [x] Specify function preconditions, postconditions and which memory stays unchanged. Verify callers using those contracts without unfolding callees.
- [x] Prove [initialization, preservation and exit](Sys/Safety.lean) sufficient for finite folds and [termination](Sys/Eval.lean) by the remaining count.
- [x] Extend [automation](Sys/Automation.lean) for symbolic execution, bounds, overflow, initialization and invariants. Report unresolved programmer obligations as source-level Lean goals.
- [x] Verify [binary search](Sys/Search.lean) on arbitrary supported lengths, including absence of a match.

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

- [x] Implement [`Sys`](Sys/Core.lean) with coherent finite observations, lawful sequencing, visible requests and explicit faults. Prove agreement with the small-step machine, including infinite executions.
- [x] Define a [typed core](Sys/Program.lean) and [`sys%` syntax](Sys/Syntax.lean). Check a read/modify/write program and reject ordinary Lean calls.
- [x] Define [source certificates and `sys_wp`](Sys/Safety.lean). [Test](Sys/CoreTests.lean) memory updates, allocation policies, arithmetic and faults.
- [x] [Compile certified straight-line programs](Sys/Target/MLIR/Compile.lean) through SSA. Prove result and heap agreement for both index widths. Compare native `increment` results with Lean.
- [x] Lower typed comparisons, branching with results and calls. Verify [bounded division and two updates](Sys/Examples.lean).
- [x] Compile dynamic [slice accesses](Sys/Target/MLIR/Memory.lean) and prove the checked update against a list model.
- [x] Add [loop-carried state and source invariants](Sys/Safety.lean). Compile the [M1 sum](Sys/Examples.lean) through the shared language.
- [x] Connect the word and byte memory models in Sys for general stored values and byte operations.
- [x] Provide explicit representations and verified derivation for Lean data types.
- [x] Express [M4](Sys/Search.lean) with a source loop invariant and decreasing interval. Check empty inputs, endpoint matches and absent keys.

### Phase 4 — Ownership and borrowing (complete)

Separation logic provides rules for reasoning about disjoint resources.
Borrow checking is optional proof automation over those rules. A manual
source proof can discharge the same obligation and receives the same
compilation guarantees.

- [x] Define [permissions, separation and the frame rule](Sys/Separation.lean) and [read and write rules](Sys/PointsTo.lean). Prove shared reads duplicable, exclusive writes disjoint, and splitting and recombination sound.
- [x] Verify a [strided update](Sys/Strided.lean) with a footprint that permits another view of the same allocation to be framed around the call.
- [x] [Track transfer](Sys/Ownership.lean) of the right to deallocate an entire buffer, including empty allocations, independently of per-word writes.
- [x] Support [lifetimes, reborrowing, partial borrows, slices and returned references](#borrowed-windows).
- [x] Add [`sys_borrow`](Sys/Borrow.lean) for interval disjointness and demonstrate that a [manual parity proof](Sys/Parity.lean) compiles without further proof input.
- [x] [Infer loans](Sys/Audit.lean) and their endpoints from programs. Extend [the tactic](Sys/LoanAutomation.lean) to discharge those obligations and report remaining goals at the corresponding source operation.
- [x] Test the rules on a [growable vector](Sys/Vector.lean) and an [arena-linked list](Sys/Linked.lean).
- [x] [Compare arena allocation with memory pools and reference counting](#choosing-a-storage-policy).

### Phase 5 — Systems programming eDSL

- [x] Verify signed and unsigned [machine integers](#machine-integers) through 64 bits, including wrapping arithmetic, bitwise operations, comparisons, shifts and casts.
- [x] Support [recoverable allocation](#recovering-from-allocation-failure) with `tryAlloc`, including native null checks and target size limits.
- [x] Verify [bounded self-recursion](#bounded-self-recursion), including multiple calls per frame, loan tracking, optimization and recursive MLIR calls.
- [x] Lower [decreasing tail recursion](#tail-recursion) to constant-stack loops and verify one call with `sys_tailrec`.
- [x] Support source assertions, decreasing `while` loops and [Euclid's algorithm](Example/Gcd.lean) with a source-level termination argument.
- [x] Define source semantics and ergonomic syntax for mutation, control flow, functions, structs, enums, arrays, slices and references.
- [x] Verify [mapping over slices](#in-place-mapping-and-binary-filters) and expose binary filters through the standalone runtime.
- [x] Prove [stateful streaming filters](#stateful-streaming-filters) correct across arbitrary chunk partitions, including in-place compaction and dropped bytes.
- [x] Support pure Sys argument expressions in calls, methods, recursive calls and `dot4`.
- [x] Add methods, generics, pattern matching, iterators and contracts for foreign calls. Use Lean for compile-time computation.
- [x] Provide a [proof-guided builder](Sys/Builder.lean) alongside the separate program and proof interface.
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

[Page-table translation](Sys/VM.lean) takes an initialized table
and a 32-bit virtual address. Each page is 4096 bytes. The two low
entry bits grant present and user access. Physical frame zero is reserved.
An absent, out-of-range or denied mapping returns zero. Successful lookups
preserve the page offset. The table and request history stay unchanged.

The [interrupt model](Sys/Interrupt.lean) restricts table installation,
device reads and interrupt return to handler mode. User-mode attempts
are denied without changing state. The device reports busy when its
single pending slot is occupied. At every finite prefix the accepted
sequence equals the delivered sequence followed by the pending word,
if any. The paging operation compiles to native code. The device and
privilege transitions run in Lean and make no host hardware changes.
The model assumes a trusted handler and gives no scheduler fairness guarantee.

[Schedule validation](Sys/Schedule.lean) gives an external optimizer
or agent a small proposal interface. Propose a load order and a store order
for a tiled transpose. The first letter selects the row lane and the second
the column lane. Each must be a permutation of x and y. The checker constructs
a `Kernel` with a proof for both passes. The proof covers the whole input
domain, independently of benchmark shapes. Invalid submissions produce
no MLIR. An agent supplies no executable Lean code.

```sh
lake build sysExample
.lake/build/bin/sysExample schedule device yx xy | mlir-opt
python3 Sys/bench_transpose.py --proposal yx xy --proposal yx yx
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
| M0 | Complete | [Guarded array access](../MLIR/MLIR/Examples.lean) | Typed SSA, explicit faults, safety and a result proof |
| M1 | Complete | [Array summation](../MLIR/MLIR/SSA/Sum.lean) | Dynamic lengths, loop-carried values and an invariant |
| M2 | Complete | [In-place reversal](../MLIR/MLIR/Source/Reverse.lean) | Mutation, disjoint accesses and functional correctness |
| M3 | Complete | [`memcpy` and `memmove`](../MLIR/MLIR/Source/Bytes.lean) | Memory regions, overlap and separation |
| M4 | Complete | [Binary search](Sys/Search.lean) | Arithmetic safety, invariants and termination |
| M5 | Complete | [Even and odd mutable slices](Sys/Parity.lean) | Borrow automation with an explicit disjointness proof |
| M6 | Complete | [Growable vector](Sys/VectorExample.lean) | Reallocation, ownership transfer and initialized prefixes |
| M7 | Complete | [Linked list](Sys/LinkedExample.lean) | Recursive ownership and arena-relative pointers |
| M8 | Complete | [Hash map](Sys/HashMap.lean) | Modular proofs of representation invariants |
| M9 | Complete | [Stack allocator](Sys/Arena.lean) | Raw storage and abstraction boundaries |
| M10 | Complete | [Matrix multiplication](Sys/Matrix.lean) | Specialization, optimization and vectorization |
| M11 | Complete | [Concurrent queue](Sys/QueueNative.lean) | Atomics and concurrent ownership |
| M12 | Complete | [GPU matrix transpose](Sys/Transpose.lean) | Parallel indexing, race freedom and synchronization |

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

[Binary search](Sys/Search.lean) accepts a sorted, initialized slice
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

[addParity](Sys/Parity.lean) applies separate wrapping increments to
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

[Matrix.multiply](Sys/Matrix.lean) takes slices A, B and C followed
by word dimensions m, k and n. A is m by k, B is k by n and C is m by n.
A and C are row-major. Choose `.rows` or `.columns` at construction time
for B. [The representation](Sys/MatrixModel.lean) requires exact
extents, initialized inputs and a separate output allocation. Inputs may
alias. C may start uninitialized. The product wraps modulo 2^32. The proof
tracks the completed prefix, unchanged heap entries and output ownership.

[The SIMD kernel](Sys/MatrixSIMD.lean) uses column-major B.
It proves the scalar kernel's dot-product contract for any inner dimension,
including the remaining zero to three terms. `dot4 a i b j` reads four
contiguous initialized words from each slice, multiplies corresponding
lanes and sums them. [SSA](../MLIR/MLIR/SSA/SIMD.lean) uses `vector<4xi32>`.
With 64-bit indices it emits two vector loads. The 32-bit path constructs
vectors from scalar loads because MLIR 21's vector load conversion uses
host-width indices on this machine. The optimizer does not select a matrix
layout or convert buffers automatically.

Run `python3 Sys/bench_matrix.py` in the same environment as the native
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

[Queue](Sys/Queue.lean) models a fixed positive capacity with one
producer and one consumer. Initialize both word arrays and both cursors
to zero. Each endpoint probes its flag with atomic OR of zero. A free
slot belongs to the producer and a full slot belongs to the consumer.
An exchange publishes a new value or returns a slot for reuse. Each flag's
RMWs are ordered and acquire the preceding release. A single try has
bounded work assuming bounded atomic operations. Repeated retries need
the peer to make progress.

`Runs.fifo` proves that every finite interleaving returns a prefix of the
input stream. `Runs.access` proves bounded indices and excludes overlapping
payload access. [Source contracts](Sys/QueueNative.lean) specify exact
changes to the arrays and the consumer's private output. [Refinement](Sys/QueueRefinement.lean)
maps each uninterrupted completed call to its protocol transitions. Advance
only on success. The compiler theorem still relates sequential executions.
The model assumes the stated per-slot synchronization and distinct buffers.
A general concurrent compiler refinement and LLVM weak-memory proof are open.

### M12 acceptance criteria

- [x] Specify a rectangular transpose and a tiled implementation with edge tiles.
- [x] Prove input and output bounds, unique writers, shared-memory initialization,
  uniform barrier participation and agreement with the sequential result.
- [x] Emit and check a GPU kernel and independently execute the tiled algorithm.

[Transpose](Sys/Transpose.lean) specifies the scalar Sys program and
proves agreement of any certified tile with its output matrix. The [tile
model](Sys/GPU.lean) fixes two passes separated by one unconditional
barrier. Each active writer reads a location initialized by the corresponding
lane in the first pass. Both the input and output may have partial edge
tiles. The [emitter](Sys/Target/MLIR/GPUEmit.lean) renders the same axis selections
to GPU workgroups or a serial schedule. Rendering is trusted.

For an m by n matrix, provide two separate contiguous buffers of m*n words
and 64-bit indices. Require m, n and m*n to fit in 32 bits. Skip an empty
launch. Otherwise dispatch 16 by 16 threads per block with grid dimensions
ceil(n/16) by ceil(m/16), subject to device limits. The caller manages
device memory and launching. Generate the kernel with

```sh
lake build sysExample
.lake/build/bin/sysExample gpuTranspose | mlir-opt
```

## Verification log

### Boolean guards and unary operations

- `lake build`, `lake test`, 18 standalone programs, 80 native Sys groups
  and 20 MLIR groups passed.
- [Source tests](Sys/IntegerTests.lean) exercise signed and unsigned comparisons,
  Boolean equality, complement and negation at the signed minimum. They also
  reject mixed widths, mixed signs and arithmetic on booleans.
- Both `sys_vcgen <;> sys_int` and `sys_wp <;> sys_int` prove the guarded
  quotient safe. `Expr.lower_correct`, `BoolOp.lower_eval` and `Expr.eval_simplify`
  use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.
- [Native checks](Example/check.py) compare AsciiPreview to Python's ASCII
  and printable character predicates over all 256 bytes, multiple chunks
  and a live pipe. Upper and NormalizeLines also use compound guards.

### Binary processing

- `lake build`, `lake test`, 17 standalone programs, 80 native Sys groups
  and 20 MLIR groups passed. `Gray.file_result`, `Gray.nearest`,
  `Binary.chunk_bound` and `finish_refines` use only `propext`,
  `Classical.choice` and `Quot.sound`.
- [Native checks](Example/check.py) compare Gray16 against an independent
  rounding calculation for every one of the 65,536 possible samples. Reads
  limited to 17 bytes force records to straddle chunks. Empty, one-byte and
  truncated inputs check EOF status and the exact bytes left in the file.
- The emitted LLVM IR has two fixed buffers of 4096 elements each, one byte
  buffer and one word buffer. The test rejects dynamic heap allocation.
  On this Mac, `/usr/bin/time -l` reported the same peak resident size of
  1,687,552 bytes for 1 MiB and 32 MiB inputs. Both outputs matched byte
  for byte. This measures one native build on this host.

### File processing and cleanup

- `lake build`, `lake test`, 16 standalone programs, 80 native Sys groups
  and 20 MLIR groups passed.
- [Protocol tests](Sys/FileTests.lean) exercise short writes, impossible
  successful partial transfers, out-of-order and duplicate closes and
  failure after data transfer. `Transfer.complete` proves every finite
  input has a successful execution when the host cooperates.
- [Native tests](Example/check.py) check empty files, binary data, Unicode
  paths, CRLF spanning reads, existing output paths and a hard link to the
  input. Instrumented executables limit reads to seven bytes and writes to
  three, force failures and record both the number and order of closes.
- On the development Mac, `/usr/bin/time -l` reported a maximum resident
  set of 1,687,552 bytes for NormalizeLines on both 1 MiB and 32 MiB inputs.
  A byte comparison checked the complete 768 KiB and 24 MiB outputs.
- The source step, `Transfer.session`, `Transfer.complete` and
  `file_chunk_refines` use only `propext`, `Classical.choice` and `Quot.sound`.

### Machine division and remainder

- `lake build`, `lake test`, 15 standalone programs, 80 native Sys groups
  and 20 MLIR groups passed. FloorDiv and `Program.lower_correct` use only
  `propext`, `Classical.choice` and `Quot.sound`.
- [Lean tests](Sys/IntegerTests.lean) check zero divisors, signed overflow,
  mixed operand rejection, signed rounding and the guard proofs with both
  verification condition generators. [Target tests](Sys/Target/MLIR/Tests.lean)
  exercise the faulting and guarded paths without executing native UB.
- [Native tests](check.py) check both results for every valid 8-bit pair
  (65,280 unsigned and 65,279 signed), plus boundaries through 64 bits.
  The native caller supplies the proved [preconditions](Sys/Examples.lean).
- [Standalone checks](Example/check.py) compare FloorDiv with Python floor
  division on 144 input pairs, including zero, signed overflow and
  opposite signs. Gcd uses the direct unsigned remainder operation.

### Integer storage and indexed arrays

- `lake build`, `lake test`, 14 standalone programs, 73 native Sys groups
  and 20 MLIR groups passed. The array contracts, `load_after_store` and
  the sample reader use only `propext`, `Classical.choice` and `Quot.sound`.
- [Source tests](Sys/StoredTests.lean) check signed padding, mixed-width
  and optional records, zero-sized values, the last complete element and
  an index whose unchecked word offset would wrap to zero.
- [Native checks](check.py) compile separate sample readers and writers for
  both index widths. The tests compare every word after nonsequential writes,
  including sentinels around the array, then check channel filtering and
  signed corrections against Python arithmetic.
- [Undelta tests](Example/check.py) exercise wraparound, empty input, a
  stream larger than the scratch buffer and separate writes to an open pipe.

### Machine integer checks

- `lake build`, `lake test`, all 13 standalone programs, 71 native Sys
  groups and 20 MLIR groups passed.
- [Source tests](Sys/IntegerTests.lean) exercise wraparound, negative
  counts, sign changes, range checks and rejection of mixed operand types.
  [MLIR tests](../MLIR/MLIR/SSA/Tests.lean) check raw shift faults and
  division by zero. [Compiler tests](Sys/Target/MLIR/Tests.lean) run the
  lowered operations with both target index widths.
- [Native checks](Example/check.py) compare MulHigh on 36 pairs and Q15
  on 72 pairs against Python integer arithmetic. The Q15 cases include
  negative values, discarded high bits and both signed endpoints.
- `#print axioms` for both source contracts and `Program.lower_correct`
  reported only `propext`, `Classical.choice` and `Quot.sound`.

### Bounded-space streaming

- [Source tests](Sys/StreamTests.lean) compare alternating emissions on
  empty, even and odd chunks, with both possible initial states. [Target
  tests](Sys/Target/MLIR/Tests.lean) compile the callback for both index
  widths and show why a slice cannot serve as persistent state.
- [Native tests](Example/check.py) demand output from Upper and Squeeze
  with the input pipe still open. They check input and output errors,
  empty output chunks, NULs and runs spanning multiple reads. Test-only
  wrappers limit reads to 17 bytes and writes to 7 bytes. A separate
  zero-progress write must fail instead of spinning.
- On the development Mac, piping 1 MiB and 64 MiB of zeros through Squeeze
  produced one byte each. `/usr/bin/time -l` reported a maximum resident
  set of 1,687,552 bytes in both runs. This measures the native example,
  including its runtime, on one host.
- `lake build`, `lake test`, all eleven standalone programs, 71 native Sys
  groups and 20 MLIR groups passed.
- `#print axioms` for Squeeze, `Stream.spec`, `Stream.run_chunks` and
  `CLI.stream_refines` reported only `propext`, `Classical.choice` and
  `Quot.sound`.

### In-place mapping and binary output

- [Source tests](Sys/ArrayTests.lean) check both ownership modes, preservation
  of an unrelated allocation and rejection of uninitialized input. [Target
  tests](Sys/Target/MLIR/Tests.lean) compile a composed callback for both
  index widths, reject a plain Lean function as a filter and prove that a
  trivial postcondition cannot justify reading the output buffer.
- [Upper tests](Example/check.py) compare native output with Python's
  `bytes.upper()` across all 256 bytes, empty input, buffer boundaries and
  1,048,577 bytes. The original buffered version also checked immediate
  and final flush errors before Upper moved to streaming.
- `lake build`, `lake test`, all ten standalone programs, 71 native Sys
  groups and 20 MLIR groups passed.
- `#print axioms` for `upper`, `Slice.mapSpec` and `CLI.map` reported only
  `propext`, `Classical.choice` and `Quot.sound`.

### Computed arguments

- [Call tests](Sys/ArrayTests.lean) check that direct calls, method calls
  and explicit temporary bindings elaborate to the same program. They reject
  arbitrary Lean functions, effectful arguments and wrong parameter types.
  [SIMD tests](Sys/MatrixTests.lean) run `dot4` with literal and computed
  offsets. [Power](Example/Power.lean) passes its initial accumulator directly.
- `lake build`, `lake test`, nine standalone examples and 71 native Sys groups passed.

### Bounded self-recursion

- [Source tests](Sys/RecursionTests.lean) check sibling calls, exhaustion,
  optimized execution, writes during unwinding and ill-typed calls. A Lean
  proof refutes safety for a recursive call with no progress. The [loan
  tests](Sys/LoanTests.lean) catch a descendant writing through the owner
  while an ancestor holds a live shared window.
- [Target tests](Sys/Target/MLIR/Tests.lean) compile an optimized certificate
  for both index widths and check identical emitted text at depths 3 and
  1,000,000. [Standalone SSA tests](../MLIR/MLIR/SSA/Tests.lean) also check
  a recursive function with two results.
- The [native example harness](Example/check.py) checks that Binomial has
  one recursive definition and three call sites, then compares 529 input
  pairs against Python's `math.comb` and the guard on rows above 20.
- `lake build`, `lake test`, all nine standalone programs, 71 native Sys
  groups and 20 MLIR groups passed.
- `#print axioms` for the Binomial contract, `Program.recFun_correct`,
  `Program.lower_correct` and `compile` reported only `propext`,
  `Classical.choice` and `Quot.sound`.

### Fallible allocation and event histories

- [Lean tests](Sys/FallibleTests.lean) check repeated requests with different
  replies, stale access, lexical scope on failure and rejection of a policy
  that promises success. [Target tests](Sys/Target/MLIR/Tests.lean) check
  the loop's history and compile optimized programs for both index widths.
- The [native harness](check.py) forces null and successful replies and checks
  request sizes and free counts. A request for 2²⁹ words reaches the allocator
  with 64-bit indices and is rejected before the call with 32-bit indices.
- [Reserve tests](Example/check.py) inject refusals into optimized LLVM IR.
  Before `nobuiltin`, Clang at `-O2` reduced the whole function to returning
  the first argument even when the allocator would have refused it.
  Removing the attribute in a temporary build reproduced the wrong answer
  of 17 when the fallback capacity was 16.
- `lake build`, `lake test`, eight standalone programs, 71 native Sys groups
  and 20 MLIR groups passed. `#print axioms` on Reserve, `Program.lower_correct`
  and `compile` reported only `propext`, `Classical.choice` and `Quot.sound`.

### Decreasing tail calls

- [Source tests](Sys/TailRecTests.lean) exercise the countdown proof, zero
  and maximal measures, simultaneous argument updates, shadowing, nested
  loop exits, mutation across calls, invalid recursion and wraparound.
- [Power](Example/Power.lean) proves agreement with `UInt32` exponentiation.
  The native test checks for `scf.while` and compares 54 base/exponent pairs
  against Python's `pow(base, n, 2**32)`.
- `lake build`, `lake test`, all seven standalone programs, 69 native Sys
  groups and 20 MLIR groups passed. `#print axioms` for `Program.tailRec_rule`
  and the Power contract reported only `propext`, `Classical.choice` and `Quot.sound`.

### Independent frontend and first target

- Split the frontend, target and runtime into distinct Lean modules.
  The [test driver](../Tests.lean) checks module dependency directions.
  [Source tests](Sys/Tests.lean) can run without the compiler.
  [Target tests](Sys/Target/MLIR/Tests.lean) check both index widths.
- Clean builds passed for `Sys Sys.Tests` without MLIR or the backend,
  and for `MLIR MLIR.Tests mlirExample` without the frontend. Reclassifying
  the lowering module as frontend code in a negative test triggered the
  expected dependency error.
- `lake build`, `lake test`, 69 Sys native groups, 20 standalone MLIR
  groups and all six [standalone programs](Example/README.md) passed.
  Earlier entries below record the combined suite and the commands used
  before the split.

### Early exit in the interpreter and loan checker

- The [flow tests](Sys/FlowTests.lean) halve UINT32_MAX to zero in
  32 iterations and return at index 6 from a UINT32_MAX range.
  A [loan test](Sys/LoanTests.lean) detects a conflicting write
  on the first iteration even when a break skips all further iterations.

### Decreasing while loops

- [Interpreter tests](Sys/FlowTests.lean) cover shadowed measures,
  nested jumps, empty loops, stalled progress, exhaustion and failed assertions.
  [Proof tests](Sys/CoreTests.lean) reject a missing assertion precondition
  and a constant progress measure.
- [Gcd](Example/Gcd.lean) proves agreement with `Nat.gcd` and preservation
  of the heap and history. The native checks compare 36 input pairs with
  Python's `math.gcd`, including consecutive Fibonacci numbers and UINT32_MAX.

### First match and early return

- [Flow tests](Sys/FlowTests.lean) exercise nested returns, shadowing,
  mixed jumps, tagged results, empty loops and mismatched result types.
  [Proof tests](Sys/CoreTests.lean) check that an incorrect predicate fails.
- [FirstLine](Example/FirstLine.lean) compiles to a native `scf.while`.
  Tests include empty input, UTF-8, embedded NUL and a long suffix after a match.

### Verified early loop termination

- The Decimal native test checks for `scf.while`. The [flow tests](Sys/FlowTests.lean)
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

- [Flow tests](Sys/FlowTests.lean) cover nested loops, multiple mutable
  variables, skipping division by zero and breaking before an uninitialized
  load. The parser rejects jumps outside loops and code after an unconditional
  jump.
- `python3 Sys/Example/check.py` ran all four standalone programs. Decimal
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
- `lake build Sys.QueueRefinement` checked the mapping from the Sys
  postconditions to the queue model.

### 2026-12-24 — Source proof automation and native entry points

- The [VCGen adapter](Sys/VCGen.lean) and `grind` prove `Pages`.
  Regression tests cover a missing nonzero premise, unequal heaps, policy
  replies, the loop rule and successful atomic operations.
- `python3 Sys/Example/check.py` confirmed `@main` in each MLIR and LLVM
  module and ran the binaries without a C driver. Cases include invalid
  numbers and arities, byte lengths around 4096, embedded NUL, high bytes,
  a stream over 1 MiB, empty slices and wrapping arithmetic.

### 2026-12-24 — Standalone native examples

- `python3 Sys/Example/check.py` built and executed three independent
  Lean sources. Pages covered 30 number pairs and four invalid invocations.
  WordCount handled UTF-8 bytes, empty input, embedded NUL and streamed
  input larger than its first buffer. PrefixSum covered empty, singleton,
  wrapping and longer inputs. The runner also found MLIR through Nix.
- [Atomic operations](../MetaCompilation/Runtime/Atomic.lean) and their [lowering](Sys/Target/MLIR/Compile.lean)
  are in progress for M11. A lowering probe for each index width produced
  acquire-release LLVM atomic OR and exchange. The current compiler theorem
  covers sequential execution. The concurrent queue proof remains open.

### 2026-12-24 — Stored values and byte access

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and
  84 native entries passed. Each byte-order and index-width combination
  performed 2,064 byte exchanges. Each index width also checked 441 record
  stores and reloads, including nonzero offsets, both tags and sentinels.
- [Byte tests](Sys/ByteTests.lean) check out-of-bounds access,
  uninitialized partial writes and shift wrapping. [Storage tests](Sys/StoredTests.lean)
  exclude handles and reject malformed booleans and overflowing ranges.
  The compiler, byte and storage proofs use only `propext`,
  `Classical.choice` and `Quot.sound`.

### 2026-12-24 — M10 vectorization

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and
  78 native entries passed. Both vector builds matched Python on all
  214 shapes. [Lean tests](Sys/MatrixTests.lean) cover short,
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
  both versions of the [example](Sys/OptimizeExample.lean) matched the
  independent formula on 81 pairs. Before downstream optimization, emitted
  multiplication sites decreased from four to one. The conditional and
  unreachable division disappeared.
- [Lean tests](Sys/OptimizeTests.lean) cover a repeated expression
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
- [Lean tests](Sys/ArenaTests.lean) exercise exhaustion, exact fits,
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
- [Lean tests](Sys/HashTests.lean) cover zero buckets, insufficient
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
- [Data tests](Sys/DataTests.lean) check nested tags, reordered arms,
  incorrect arity, missing constructors, bad padding, invalid input and
  rejection of recursive derivation. The loan tests distinguish accessing
  two fields of the same pair after an intervening write.
- The inspected compiler and audit proofs used only `propext` and
  `Quot.sound`. The generated data laws and the example contracts also
  used `Classical.choice`.

### 2026-12-24 — Borrowed windows, loan inference and pool reuse

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all 46
  native entries passed. For each index width, 1,192 updates matched
  [the Sys interpreter](EmitSysExample.lean) and Python. Range sums matched
  Python on 34,071 ranges including empty windows. Each pool build
  restored all words after three consecutive uses of each of 873 layouts.
- [Loan tests](Sys/LoanTests.lean) exercise aliases, shared readers,
  parent and child writes, last use, control flow, returned windows, loop
  accumulators, invalid extents and release with a live empty loan.
  [Pool tests](Sys/CoreTests.lean) cover empty lists, overflow and underflow.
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
- [Lean tests](Sys/CoreTests.lean) reject duplicate links, a null node,
  an even offset, an out-of-arena traversal and an overflowing extent.
  The inspected list proofs used only `propext`, `Quot.sound` and
  `Classical.choice`.

### 2026-12-24 — Dynamic allocation and M6

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all 36
  entries in [check.py](check.py) passed. Each native vector build matched
  48 input sizes through 65,537 words. A [test allocator](check_alloc.c)
  checked the byte size of each allocation, release order and cleanup.
  The checksum, original input and trailing canary matched on every case.
- [Lean tests](Sys/CoreTests.lean) cover refusal, byte and doubling limits,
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
- [Lean tests](Sys/CoreTests.lean) cover interval automation, an explicit
  parity proof, rejected overlap, shared reads and writing an uninitialized
  slot. The inspected frame, strided update and parity proofs used only
  `propext`, `Classical.choice` and `Quot.sound` across the checks.

### 2026-12-24 — Sys loops and M4

- `lake build MLIR.Tests mlirExample`, `lake build`, `lake test` and all
  32 native entries passed. [Tests](Sys/CoreTests.lean) include zero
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
  [Source tests](Sys/CoreTests.lean) include an unreachable invalid read,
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
  [Source checks](Sys/CoreTests.lean) include the infinite counter, invalid
  syntax and operands, uninitialized and stale reads, a refused allocation,
  zero division, and proofs for arbitrary word inputs.
- `#print axioms` on the monad laws, machine safety agreement, fuel
  monotonicity, `Program.wp_sound`, triple safety and postcondition rules,
  and the update, round-trip and division proofs reported only `propext`
  and `Quot.sound` across the checks.
- `python3 MLIR/check.py` passed all twenty existing native examples.
  The new language has Lean tests only at this stage.
