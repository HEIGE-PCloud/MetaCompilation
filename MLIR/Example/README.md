# Standalone Sys programs

From the repository root, compile and run one file at a time.

```sh
./MLIR/Example/run Pages 4097 4096
# 2
./MLIR/Example/run WordCount "one  two three"
# 3
./MLIR/Example/run PrefixSum 3 1 4 1 5
# 3 4 8 9 14
```

The runner accepts a name, a filename or a path. Each Lean file defines its
own `sys%` program, contract, proof and entry point. You can edit one file
and run it again without registering it anywhere.

## Compile once, run repeatedly

```sh
./MLIR/Example/run --build-only MLIR/Example/WordCount.lean
printf 'one\ntwo\tthree\n' | .lake/build/Example/WordCount
cat .lake/build/Example/WordCount.mlir
```

The build prints the executable path. The same directory holds the typed
program's emitted MLIR and the translated LLVM IR (`.ll`). Running the
binary directly requires neither Lean nor MLIR.

| File | Input and behavior |
| --- | --- |
| [Pages.lean](Pages.lean) | Takes a byte count and page size. Rounds up without overflowing. Returns zero for a zero page size or empty input. |
| [WordCount.lean](WordCount.lean) | Takes one quoted text argument or reads stdin to EOF. Counts runs of bytes greater than ASCII space. This is a byte rule, so Unicode whitespace above ASCII space stays inside a word. |
| [PrefixSum.lean](PrefixSum.lean) | Replaces a sequence of unsigned words in place with its running totals modulo 2^32. No arguments produce an empty line. |

Numeric inputs are decimal integers from 0 through 4294967295. For an
overflow check try `./MLIR/Example/run PrefixSum 4294967295 1 42`.

## What runs

The [launcher](run) uses Lake to build the Sys dependencies. It asks Lean
to check the selected file with warnings treated as errors. Its `main`
emits a certified entry point. The launcher lowers MLIR with `mlir-opt`,
translates to LLVM IR with `mlir-translate`, and links a native executable
using Clang. The [C driver](driver.c) handles argument parsing, buffer
allocation and printing. The algorithm runs in the compiled Sys function.

The source contract covers the algorithm under its input assumptions.
The driver, printer and downstream toolchain remain trusted. These examples
use a 64-bit host and 64-bit indices. You need Python 3, Lake and Clang.
Install MLIR 21 on PATH, set `MLIR_BIN` to its bin directory, or let the
launcher use `nix shell nixpkgs#llvmPackages.mlir` when Nix is available.

To add another example, copy a Lean file, keep the same argument and
result types for its exported symbol, and replace the program and its proof.
The launcher checks the exported signature against the driver before linking.
Run `python3 MLIR/Example/check.py` to rebuild and test all three examples.
