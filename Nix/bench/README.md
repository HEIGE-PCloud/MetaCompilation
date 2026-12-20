# Read-only Darwin bootstrap benchmark

For controlled experiments on graph shape, laziness, serialization and incremental
evaluation, see the [synthetic suite](synthetic.md).

How long does it take a fresh process to compute a Darwin derivation path?
The default workload selects `bootstrap-stage1-stdenv-darwin.drv`, the first
Darwin environment with a compiler. Its closure includes all 27 derivations
from the [bootstrap](../README.md#bootstrap-darwin-from-lean).

On Apple Silicon with Nix (flakes enabled), Lake and the Apple command line tools, run from the repository root.

```sh
Nix/bench/run.sh --runs 15 --warmups 2 --json .lake/bootstrap-results.json
```

[run.sh](run.sh) builds the Lean executable, prefetches the pinned Nixpkgs tree
and asks Nix to build [the tool set](tools.nix) before timing starts. The first
run can take several minutes to compile evaluators. The command reads the
Nixpkgs revision and source hash from the same [Lean module](../Nixpkgs/Darwin/Sources.lean)
as the bootstrap. No previously registered bootstrap derivations are required.

## Generated package set

Add `--specialized` to include the [generated evaluator](../README.md#target-architecture).
All root selections use the same binary. Generation and native compilation
happen before timing. These commands run the comparison and check local reference
files when they are available.

```sh
Nix/bench/run.sh --specialized --packages libpng --runs 10 --warmups 2
Nix/bench/run.sh --specialized --stdenv --runs 10 --warmups 2
python3 -B Nix/bench/check.py --specialized --bytes
python3 -B Nix/bench/stdenv.py --specialized
```

On an Apple M1 Pro, the [libpng run](results/apple-m1-pro-generated-libpng.json)
reached 32 producers and the [stdenv run](results/apple-m1-pro-generated-stdenv.json)
reached 503. The table shows median wall time in milliseconds. The generated
evaluator matched the bytes of all 113 stage-1 and 503 final derivations in
the separate checks.

| Evaluator | libpng | stdenv |
| --- | ---: | ---: |
| Lean generated | 29.76 | 92.52 |
| Lean general | 31.87 | 114.58 |
| Nix | 197.40 | 344.35 |
| Lix | 201.97 | 333.16 |
| Brix | 107.67 | 212.26 |
| iets, 1 worker | 74.37 | 124.69 |
| iets, 4 workers | 53.14 | 74.54 |
| fix, 1 worker | 188.81 | 323.28 |
| fix, 4 workers | 138.34 | 226.49 |

The generated evaluator reduced median stdenv wall time by 19% relative
to the general evaluator. The comparison includes lazy source reads as well
as graph specialization. The [synthetic suite](synthetic.md) separates
graph shapes, payloads and cache experiments.

## Final Darwin stdenv

```sh
Nix/bench/run.sh --stdenv --runs 15 --warmups 2 --json .lake/stdenv-results.json
```

The [final environment](stdenv.nix) forces `pkgs.stdenv.drvPath` on
`aarch64-darwin`. On an Apple M1 Pro with macOS 27.2.1 and Nixpkgs
`478c8314`, all [120 measured runs at `2d8b5a3`](results/apple-m1-pro-stdenv-verified-paths.json) returned
`lsa5sl7w9m7f4525psk05a82brq95zz1-stdenv-darwin.drv`. A separate run of
`python3 -B Nix/bench/stdenv.py` confirmed that all 503 derivations generated
by Lean matched the local reference files byte for byte.

| Implementation | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Nix wall / wall |
| --- | ---: | ---: | ---: | ---: |
| iets 0.4.1, 4 workers | 102.57 | 261.65 | 112.9 | 4.64× |
| Lean 4.36.0 | 158.57 | 155.04 | 45.9 | 3.00× |
| iets 0.4.1, 1 worker | 176.47 | 175.00 | 88.0 | 2.70× |
| fix 0.3.0, 4 workers | 293.04 | 1004.66 | 186.8 | 1.62× |
| Brix 0.1.0 | 293.80 | 289.24 | 132.0 | 1.62× |
| fix 0.3.0, 1 worker | 460.93 | 457.02 | 150.2 | 1.03× |
| Lix 2.95.4 | 465.35 | 456.25 | 151.3 | 1.02× |
| Nix 2.35.6 | 475.61 | 471.88 | 123.5 | 1.00× |

Lean used the least CPU time and peak memory in this run. It finished ahead
of single-worker iets in all 15 rounds, taking 10.1% less median wall time.
Four-worker iets finished first in every round, taking 35.3% less wall time
than Lean. The compiled Lean definitions and the Nix language evaluators
compute the same final path using different programming models. The Lean
timer includes producing, serializing and hashing all 503 derivations.

### Cost of the unified graph

Lean took 168.13 ms in the [earlier benchmark](results/apple-m1-pro-stdenv.json)
and 180.70 ms [after graph unification at `3b9ddf5`](results/apple-m1-pro-stdenv-unified.json).
To compare the implementations under the same conditions, we also ran [20 pairs](results/apple-m1-pro-stdenv-pairs.json) of
the Lean executables built from `e7026f2` and `3b9ddf5`. Each pair used fresh
processes with the same pinned tree and `--stdenv`. The first executable
alternated between pairs. Two warmup pairs were discarded.

The median wall times were 170.27 ms before and 181.25 ms after. The new
executable took longer in all 20 pairs, with a median within-pair increase
of 11.31 ms (6.5%). Median peak RSS rose from 40.8 to 46.2 MiB. These figures
compare the complete executables. They do not isolate the scheduler.

At `3b9ddf5`, selecting `stage1.libpng` from `Darwin.finalGraph` constructed
all 503 templates and scheduled 32. The current implementation constructs
and links templates on demand. `--packages libpng` uses the same initial
113 declarations as the full graph and schedules all 32 producers together.
The paired graph measurements predate this change.

### Generating store paths with proofs

The [paired measurements](results/apple-m1-pro-stdenv-paths.json) compare the
lazy graph at `1f59982` with the proof-based path constructors at `5a3a4e5`.
Each run used a fresh Lean process with the same pinned source, empty
`PATH`, dummy store and `--stdenv`. The order alternated each pair. After
three warmup pairs we measured 24 pairs on an Apple M1 Pro. Every run
returned the same root. A separate comparison verified all 503 derivation
files byte for byte.

| Revision | Median wall (ms) | Median CPU (ms) | Median peak RSS (MiB) |
| --- | ---: | ---: | ---: |
| `1f59982` | 182.85 | 180.17 | 45.55 |
| `5a3a4e5` | 159.53 | 156.46 | 45.94 |

The new executable took less wall time in every pair. The median within-pair
reduction was 24.53 ms, with a median relative reduction of 13.3%. This
comparison includes changes to encoding and output handling alongside
removing redundant validation. It measures the full evaluation.

## Stage-1 packages

```sh
Nix/bench/run.sh --stage1 --runs 15 --warmups 2 --json .lake/stage1-results.json
Nix/bench/run.sh --packages openssl file
```

The [stage-1 expression](stage1.nix) selects attributes from the package set that
uses the first compiler-equipped environment. The runner checks every path in
selection order. The full selection covers 26 roots and 113 distinct derivations.
Run `python3 -B Nix/bench/check.py --bytes` separately to compare the entire
closure when the reference files are already available locally.

On the Apple M1 Pro, all 120 measured runs agreed on all 26 paths.
These [stage-1 samples](results/apple-m1-pro-stage1.json) use 15 fresh processes
per configuration after two warmups.

| Implementation | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Nix wall / wall |
| --- | ---: | ---: | ---: | ---: |
| Lean 4.36.0 | 47.12 | 45.19 | 38.3 | 4.68× |
| iets 0.4.1, 4 workers | 62.32 | 140.46 | 84.6 | 3.54× |
| iets 0.4.1, 1 worker | 86.56 | 84.92 | 65.7 | 2.55× |
| Brix 0.1.0 | 125.90 | 123.43 | 94.2 | 1.75× |
| fix 0.3.0, 4 workers | 154.48 | 579.27 | 109.2 | 1.43× |
| fix 0.3.0, 1 worker | 218.76 | 215.56 | 86.4 | 1.01× |
| Nix 2.35.6 | 220.68 | 216.15 | 93.5 | 1.00× |
| Lix 2.95.4 | 229.38 | 223.68 | 110.7 | 0.96× |

## Bootstrap environment on Apple M1 Pro

On macOS 27.2.1 with Nixpkgs `478c8314`, all 120 measured runs returned
`2j1xw7g79nqb1p590g0hzclfn7dn8g3q-bootstrap-stage1-stdenv-darwin.drv`.
These are medians of 15 fresh processes per configuration after two warmups.
The [raw samples](results/apple-m1-pro.json) include version and store path details.

| Implementation | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Nix wall / wall |
| --- | ---: | ---: | ---: | ---: |
| Lean 4.36.0 | 31.91 | 30.09 | 38.2 | 6.32× |
| iets 0.4.1, 4 workers | 57.07 | 126.73 | 82.3 | 3.53× |
| iets 0.4.1, 1 worker | 80.46 | 79.01 | 64.5 | 2.51× |
| Brix 0.1.0 | 111.75 | 109.49 | 92.0 | 1.80× |
| fix 0.3.0, 4 workers | 144.75 | 538.91 | 99.3 | 1.39× |
| Nix 2.35.6 | 201.60 | 196.66 | 92.0 | 1.00× |
| fix 0.3.0, 1 worker | 206.36 | 204.09 | 82.3 | 0.98× |
| Lix 2.95.4 | 211.33 | 205.72 | 108.2 | 0.95× |

Lean took 31.91 ms compared with 57.07 ms for the fastest Nix language
evaluator in this run, four-worker iets. Neither the machine nor the workload
is representative of every Nix evaluation.

## What the clock covers

* Nix, Lix, Brix, iets and fix evaluate the same Nix expression for each workload.
  The runner substitutes the absolute source path so Brix can use pure mode.
  The [default expression](bootstrap.nix) walks Nixpkgs' bootstrap environments and forces the stage-1
  `.drvPath`. Upstream Nix and Lix use `nix-instantiate --eval --strict`.
* The [native Lean executable](../Benchmark.lean) reads the pinned source inputs,
  compiles the Lean package graph and interprets the plan with the
  [read-only backend](../Nix/ReadOnly.lean). It computes regular file NARs, text
  paths, fixed outputs, input-addressed outputs and derivation paths in memory.
  The [native functions](native.c) supply SHA-256 and the file execute bit.
  Lean discards each serialized derivation after computing its path and retains
  producer hashes for downstream recipes.
* The runner sets `NIX_REMOTE=dummy://`. Since fix lacks a dummy store, its
  read-only eval uses an unconnected Unix socket. No bootstrap derivations are
  registered or realized. The runner checks each final path against an untimed
  upstream Nix evaluation. Any mismatch or failed process aborts the run.
* [compare.py](compare.py) starts a fresh process for each sample and shuffles
  the order within each round with a fixed seed. The filesystem cache stays
  warm. The runner disables persistent evaluation and compiled-input caches
  using each tool's flags and measures iets and fix with one and four workers.
  Wall time includes process startup. CPU time is user plus system time.
  Peak RSS comes from Darwin's `wait4`. The table reports separate medians.

Lean runs an ahead-of-time compiled package specification. The Nix evaluators
also parse and interpret the general Nixpkgs implementation. The comparison
measures the time to obtain the same result from those two programming models.
It cannot establish a general speed ratio for arbitrary Nix expressions.

## Inspect the Lean calculation

```sh
lake build bootstrapBench
root=$(.lake/build/bin/bootstrapBench --source)
.lake/build/bin/bootstrapBench "$root"
.lake/build/bin/bootstrapBench "$root" --stdenv
.lake/build/bin/bootstrapBench "$root" --trace
.lake/build/bin/bootstrapBench "$root" --packages openssl file --trace
```

The optional trace prints a JSON pair of path and ATerm per recipe before
the final path. The benchmark never enables it. The backend currently handles
closed static plans with a primary `out`, optional sibling outputs, and flat
SHA-256 or SHA-512 fixed outputs or NAR SHA-256 fixed outputs. Source ingestion
covers regular files and directories.

The implementation follows the [Nix store path specification](https://nix.dev/manual/nix/2.35/protocols/store-path)
and [Nix 2.35.6 derivation serialization and hashing](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc).
