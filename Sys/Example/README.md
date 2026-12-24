# Standalone Sys programs

From the repository root, compile and run one file at a time.

```sh
./Sys/Example/run Pages 4097 4096
# 2
./Sys/Example/run Gcd 1071 462
# 21
./Sys/Example/run FloorDiv 4294967289 3
# 4294967293
./Sys/Example/run MulHigh 4294967295 4294967295
# 4294967294
./Sys/Example/run Q15 49152 16384
# 4294959104
./Sys/Example/run Power 3 10
# 59049
./Sys/Example/run Binomial 20 10
# 184756
./Sys/Example/run Reserve 4096 64
# 4096 when the first allocation succeeds
./Sys/Example/run WordCount "one  two three"
# 3
printf 'a\000b\377c\n' | ./Sys/Example/run AsciiPreview
# a.b.c
printf 'Hi, Sys!\n' | ./Sys/Example/run Upper
# HI, SYS!
printf 'aaabbccca' | ./Sys/Example/run Squeeze
# abca
printf '\144\001\376' | ./Sys/Example/run Undelta
# dec
./Sys/Example/run PrefixSum 3 1 4 1 5
# 3 4 8 9 14
printf 'hello\nthere' | ./Sys/Example/run FirstLine
# 5
./Sys/Example/run Decimal "1_024KiB"
# 1024
```

The runner accepts a name, a filename or a path. Each Lean file defines its
own `sys%` program, contract, proof and entry point. You can edit one file
and run it again without registering it anywhere.

## Compile once, run repeatedly

```sh
./Sys/Example/run --build-only Sys/Example/WordCount.lean
printf 'one\ntwo\tthree\n' | .lake/build/Example/WordCount
cat .lake/build/Example/WordCount.mlir
```

The build prints the executable path. The same directory holds the typed
program's emitted MLIR and the translated LLVM IR (`.ll`). Running the
binary directly requires neither Lean nor MLIR.

| File | Input and behavior |
| --- | --- |
| [Pages.lean](Pages.lean) | Takes a byte count and page size. Rounds up without overflowing. Returns zero for a zero page size or empty input. |
| [Gcd.lean](Gcd.lean) | Computes the greatest common divisor of two unsigned words in a verified decreasing while loop. |
| [FloorDiv.lean](FloorDiv.lean) | Rounds signed division down. Inputs and output use unsigned 32-bit bit patterns. The example computes −7 divided by 3 and yields −3. A zero divisor yields zero. The quotient wraps on signed overflow. |
| [MulHigh.lean](MulHigh.lean) | Widens two unsigned inputs to 64 bits, multiplies and returns the high 32 bits. |
| [Q15.lean](Q15.lean) | Interprets each low 16-bit half as a signed fixed-point sample with 15 fractional bits. Returns the product shifted right by 15, as an unsigned 32-bit bit pattern. The example above encodes −8192. |
| [Power.lean](Power.lean) | Raises a base to an exponent by repeated squaring with decreasing tail calls. Wraps modulo 2^32. |
| [Binomial.lean](Binomial.lean) | Computes a binomial coefficient by two recursive calls per step. Returns zero for rows above 20 or columns past the row. |
| [Reserve.lean](Reserve.lean) | Tries a preferred allocation size and a fallback. Returns the successful size or zero if both fail. |
| [FirstLine.lean](FirstLine.lean) | Returns the byte index of the first line feed or the full length. The loop exits on a match. |
| [Decimal.lean](Decimal.lean) | Parses a decimal prefix from an argument or stdin. Skips underscores, stops on other non-digits and wraps modulo 2^32. |
| [WordCount.lean](WordCount.lean) | Takes one quoted text argument or reads stdin to EOF. Counts runs of bytes greater than ASCII space. This is a byte rule, so Unicode whitespace above ASCII space stays inside a word. |
| [AsciiPreview.lean](AsciiPreview.lean) | Preserves printable ASCII, tabs and LF. Replaces every other byte with a dot so byte offsets stay the same. |
| [Upper.lean](Upper.lean) | Converts ASCII lowercase letters to uppercase and copies all other bytes unchanged. Accepts one argument or stdin. Adds no newline. |
| [Squeeze.lean](Squeeze.lean) | Keeps one byte per run of equal bytes. Preserves state across input chunks, including runs of NUL bytes. |
| [Undelta.lean](Undelta.lean) | Decodes successive byte differences by adding each one to the preceding result modulo 256. Starts at zero and retains the result across reads. |
| [Gray16.lean](Gray16.lean) | Converts a raw little-endian 16-bit grayscale raster to 8-bit samples. A dangling byte gives status 3 after writing all complete pixels. |
| [NormalizeLines.lean](NormalizeLines.lean) | Reads an input file and writes a new file. Converts CRLF and lone CR to LF and preserves all other bytes. |
| [PrefixSum.lean](PrefixSum.lean) | Replaces a sequence of unsigned words in place with its running totals modulo 2^32. No arguments produce an empty line. |

Try the file filter with a fresh destination.

```sh
work=$(mktemp -d)
printf 'first\r\nsecond\rthird\n' > "$work/input.txt"
./Sys/Example/run NormalizeLines "$work/input.txt" "$work/output.txt"
cat "$work/output.txt"
```

The file must be new. The program exits with status 1 if a path cannot be
opened or a transfer or close fails. A failure after creation can leave
a partial output file. Missing or extra arguments give status 2.

To convert three pixels with values 0, 32768 and 65535, use a new output path.

```sh
work=$(mktemp -d)
printf '\000\000\000\200\377\377' > "$work/input.gray16le"
./Sys/Example/run Gray16 "$work/input.gray16le" "$work/output.gray8"
od -An -tu1 "$work/output.gray8"
# 0 128 255
```

Gray16 uses headerless samples. Dimensions and color profiles are external.
It rounds to the nearest output level. The command loads the [binary record
library](../Sys/Binary.lean) and [grayscale conversion](../Sys/Gray.lean)
through ordinary Lean imports. The runner asks Lake to build the source
file's imports automatically.

Numeric inputs are decimal integers from 0 through 4294967295. For an
overflow check try `./Sys/Example/run PrefixSum 4294967295 1 42`.

## What runs

The [launcher](run) uses Lake to build the Sys dependencies. It asks Lean
to check the selected file with warnings treated as errors. Its `main`
emits one module containing the certified function and a native `@main`.
The launcher lowers MLIR with `mlir-opt`,
translates to LLVM IR with `mlir-translate`, and links a native executable
using Clang. The [MLIR entry points](../Sys/Target/MLIR/CLI/Runtime.lean) handle
argument parsing, buffers and printing. No C driver or Lean runtime is linked.
They call platform routines for I/O, allocation, string length and exit.
Invalid input exits with status 2. A failed stdin read exits with status 1.

The source contract covers the algorithm under its input assumptions.
The native adapter, platform routines, printer and downstream toolchain
remain trusted. These examples use a 64-bit POSIX host and 64-bit indices.
You need Python 3, Lake and Clang.
Install MLIR 21 on PATH, set `MLIR_BIN` to its bin directory, or let the
launcher use `nix shell nixpkgs#llvmPackages.mlir` when Nix is available.

For a standalone file, import `Sys.Syntax`, `Sys.VCGen` and
`Sys.Target.MLIR.CLI`. Use `open MetaCompilation.Runtime Sys Sys.Target.MLIR`
to bring the shared types, source contracts and compiler into scope.

To add an example, choose a [typed entry point](../Sys/Target/MLIR/CLI.lean).
`CLI.pair` accepts two words and returns a word. `CLI.text` takes a slice of
zero-extended bytes and returns a word. `CLI.inplace` takes a slice of
words and returns unit. Lean checks the signature and precondition at the
call site. Pair functions must accept every input and slice functions must
accept every initialized slice. Each program supplies its own postcondition.

[Upper](Upper.lean) uses `CLI.map` with a verified `PureFn UInt32 UInt32`.
[Squeeze](Squeeze.lean) uses `CLI.stream` with a verified state transition
that emits zero or one word for each input byte. Both use the [streaming
loop](../Sys/Stream.lean), accept an optional argument or stdin, and write
the low byte of each emitted word. On stdin they handle embedded NULs and
produce output before EOF. I/O errors return status 1. For a transformation
that needs the whole input, `CLI.filter` accepts a compiled slice program
and a proof that its source postcondition leaves the slice initialized.

[Gray16](Gray16.lean) uses `CLI.checkedFile` to run an additional certified
function at EOF. It accepts exactly complete two-byte records. The output
file remains present on a format error, including when the error occurs on
the very first sample.

[NormalizeLines](NormalizeLines.lean) uses `CLI.file` with a verified
boolean state that records whether the previous byte was CR. It shares the
bounded read and write loop with `CLI.stream`. The [file model](../Sys/File.lean)
specifies short transfers, failures and cleanup. The native adapter uses
the platform's exclusive-create `fopen` mode, `fileno` and `fclose`.

[Pages](Pages.lean) uses `sys_vcgen` to generate verification conditions and
`grind [needed]` to solve them. [Power](Power.lean) uses `sys_tailrec`
to prove exponentiation by squaring with wrapping `UInt32` arithmetic.
[Binomial](Binomial.lean) uses `sys_recur` at both child calls and proves
the result follows Pascal's recurrence up to row 20.
[Reserve](Reserve.lean) matches on `tryAlloc`, retries after refusal and
proves cleanup for every allocator response.
For read-only loops, `sys_scan`
builds the invariant from the prefix function. See [WordCount](WordCount.lean)
and [Decimal](Decimal.lean). [PrefixSum](PrefixSum.lean) updates its input,
so its proof gives a heap invariant to `sys_loop`.
Run `python3 Sys/Example/check.py` to rebuild and test all examples.
