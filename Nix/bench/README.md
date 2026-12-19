# Read-only Darwin bootstrap benchmark

How long does it take a fresh process to compute the path of
`bootstrap-stage1-stdenv-darwin.drv`? This is the first Darwin environment with
a compiler. Its closure includes all 27 derivations from the [bootstrap](../README.md#bootstrap-darwin-from-lean).

On Apple Silicon with Nix (flakes enabled), Lake and the Apple command line tools, run from the repository root.

```sh
Nix/bench/run.sh --runs 15 --warmups 2 --json .lake/bootstrap-results.json
```

[run.sh](run.sh) builds the Lean executable, prefetches the pinned Nixpkgs tree
and asks Nix to build [the tool set](tools.nix) before timing starts. The first
run can take several minutes to compile evaluators. The command reads the
Nixpkgs revision and source hash from the same [Lean module](../Nixpkgs/Darwin/Sources.lean)
as the bootstrap. No previously registered bootstrap derivations are required.

## Final Darwin package set

```sh
Nix/bench/run.sh --core --runs 15 --warmups 2 --json .lake/core-results.json
```

[The core expression](core.nix) selects the final `stdenv`, Git, Python 3, Nix,
Go and Cargo. The six roots share 1,439 derivations. All 120 measured
processes agreed on the six paths. These are the medians from the
[Apple M1 Pro run](results/apple-m1-pro-core.json).

| Implementation | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Nix wall / wall |
| --- | ---: | ---: | ---: | ---: |
| iets 0.4.1, 4 workers | 110.44 | 308.31 | 156.2 | 5.48× |
| iets 0.4.1, 1 worker | 211.15 | 209.19 | 121.4 | 2.87× |
| fix 0.3.0, 4 workers | 286.82 | 956.39 | 260.7 | 2.11× |
| Lean 4.36.0 | 356.88 | 354.92 | 62.9 | 1.70× |
| Brix 0.1.0 | 384.12 | 381.26 | 206.8 | 1.58× |
| fix 0.3.0, 1 worker | 467.15 | 465.52 | 197.4 | 1.30× |
| Lix 2.95.4 | 566.16 | 561.94 | 235.6 | 1.07× |
| Nix 2.35.6 | 605.46 | 600.83 | 185.3 | 1.00× |

Lean starts from the [specialized catalog](../README.md#what-is-specialized).
The clock includes parsing the catalog, hashing the source files, scheduling the
graph and computing every derivation. Preparing the catalog and compiling
Lean happen before timing. A separate regeneration check took about 2 seconds
in one run. The other evaluators run the original Nixpkgs expressions each time.

## Stage-1 packages

```sh
Nix/bench/run.sh --stage1 --runs 15 --warmups 2 --json .lake/stage1-results.json
Nix/bench/run.sh --packages openssl file
```

The [stage-1 expression](stage1.nix) selects attributes from the package set that
uses the first compiler-equipped environment. The runner checks every path in
selection order. The full selection covers 13 roots and 87 distinct derivations.
Run `python3 -B Nix/bench/check.py --bytes` separately to compare the entire
closure when the reference files are already available locally.

On the Apple M1 Pro, all 120 measured runs agreed on all 13 paths.
These [stage-1 samples](results/apple-m1-pro-stage1.json) use 15 fresh processes
per configuration after two warmups.

| Implementation | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Nix wall / wall |
| --- | ---: | ---: | ---: | ---: |
| Lean 4.36.0 | 42.32 | 40.08 | 38.3 | 5.15× |
| iets 0.4.1, 4 workers | 60.58 | 136.24 | 84.0 | 3.60× |
| iets 0.4.1, 1 worker | 84.78 | 82.97 | 65.2 | 2.57× |
| Brix 0.1.0 | 120.67 | 119.60 | 91.3 | 1.81× |
| fix 0.3.0, 4 workers | 147.67 | 549.75 | 104.4 | 1.48× |
| fix 0.3.0, 1 worker | 209.93 | 207.36 | 85.3 | 1.04× |
| Nix 2.35.6 | 217.89 | 213.56 | 93.2 | 1.00× |
| Lix 2.95.4 | 223.38 | 216.50 | 110.2 | 0.98× |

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

* Nix, Lix, Brix, iets and fix evaluate the same [Nix expression](bootstrap.nix).
  The runner substitutes the absolute source path so Brix can use pure mode.
  Each workload forces the requested `.drvPath` values. Upstream Nix and Lix
  use `nix-instantiate --eval --strict`.
* The [native Lean executable](../Benchmark.lean) reads the pinned source inputs,
  compiles the Lean package graph and interprets the plan with the
  [read-only backend](../Nix/ReadOnly.lean). It computes file and directory NARs, text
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
.lake/build/bin/bootstrapBench "$root" --trace
.lake/build/bin/bootstrapBench "$root" --packages openssl file --trace
.lake/build/bin/bootstrapBench "$root" --core --trace
```

The optional trace prints a JSON pair of path and ATerm per recipe before
the final path. The benchmark never enables it. The backend currently handles
closed static plans with a primary `out`, optional sibling outputs, and flat
SHA-256, flat SHA-512 or NAR SHA-256 fixed outputs. Source ingestion handles
regular files and directories. It rejects symlinks.

The implementation follows the [Nix store path specification](https://nix.dev/manual/nix/2.35/protocols/store-path)
and [Nix 2.35.6 derivation serialization and hashing](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc).
