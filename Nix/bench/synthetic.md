# Synthetic evaluator benchmarks

Which costs grow with the package catalog, the reachable graph, and the contents
of each derivation? The [Darwin benchmark](README.md) mixes all three. This
suite changes them independently.

Run from the repository root on Apple Silicon with the same prerequisites as
the Darwin benchmark. Start with the small cases.

```sh
Nix/bench/run.sh --synthetic --suite smoke --batch 2 --runs 1 --warmups 0
Nix/bench/run.sh --synthetic --only catalog parallel --json .lake/selection.json
Nix/bench/run.sh --synthetic --suite standard --timeout 12 --json .lake/standard.json
Nix/bench/run.sh --synthetic --suite stress --runs 1 --warmups 0 --timeout 15 --json .lake/stress.json
```

The standard sweep takes three samples after one warmup. Stress cases can use
substantial memory or exceed an evaluator's stack. The runner keeps going after
a failure and exits nonzero at the end. It writes the JSON report after each
case. A failed configuration has a diagnostic and no timing for that case.

## What runs

[Lean](../Synthetic.lean) declares packages with `Define.recipe`, schedules
the requested roots, and runs the resulting plan through `ReadOnly.compute`.
[The Nix expression](synthetic.nix) constructs a recursive package set and
calls `derivation`. Both generate the graph and recipe contents independently
from scalar parameters. The sources case also shares generated input files.
All evaluators use the [existing tool pins](tools.nix) and read-only settings.
They discard the synthetic derivations without registering or realizing them.

[The runner](synthetic.py) first obtains the final `drvPath` values from upstream
Nix outside the timer. For deep graphs this pass forces producers in index order
so a recursive stack limit does not prevent obtaining the reference. Timed
evaluations always start from the requested roots. Every sample and warmup must
return exactly the same paths in the same order. The report records a single
path or a SHA-256 digest of the already compared result for multiple paths.
This checks final identities only. The suite does no file-by-file byte comparison.

Each round shuffles the evaluator order using a fixed seed. Wall and CPU times
include startup and printing the requested paths. RSS is peak resident memory
per process on Darwin. With `--batch K`, each process evaluates K distinct
seeds starting at 42. The report divides wall and CPU times by K. This amortizes
startup while still constructing fresh package sets. Lean compilation and
tool setup happen outside the timer. Lean runs compiled code and the other
tools parse and evaluate the Nix program, so the results compare end-to-end
implementations of each workload.

## Cases

The [sweep definitions](synthetic.py) give the exact sizes. The two numeric
columns in the console are `n` and `w`.

| Case | Meaning of the parameters |
| --- | --- |
| chain | n nodes, each depending on its predecessor |
| wide | One root depending on n distinct leaves |
| diamond | n rounds of w branches sharing a predecessor and joining again |
| dense | n nodes with an edge to every earlier node |
| catalog | Declare n names and request the first w independent roots |
| parallel | Divide n nodes into w independent chains and request all tips |
| shared, variants | n consumers share a chain of w tools. Variants also generate distinct compiler, optimization, architecture and feature settings |
| override | Replace node w in a chain of n before requesting the tip |
| env, attrs | n ordinary environment variables or n structured string fields |
| script | n ASCII bytes in one field |
| escapes | n structured string bytes with four escapable characters in each block of w |
| interpolate, repeat | n interpolations cycling through w producers or repeating one producer |
| outputs, nested | n named outputs including out, or n nested objects |
| sources | n regular files whose store paths enter one derivation |
| config | Render n key/value pairs |
| features | Enumerate all n = 2^w configurations of w Boolean flags |
| transform | Generate n numbers, filter, map and join |
| merge | Insert n fields into w groups and serialize the resulting object |
| matrix | Render n host/target pairs with w targets per host |
| versions | Select the greatest of n candidate numbers in the interval [w, 900) |
| incremental | One compiler, w libraries and n − w − 1 consumers, plus an unreachable declaration |

## Incremental experiment

Each evaluator computes the post-edit roots from scratch. A separate **Lean
reuse** measurement first evaluates the baseline, then times a second evaluation
inside the same process. It rebuilds the index and schedule, resolves inputs,
and reuses a previous output only when the full concrete recipe still compares
equal. The table of recipes and backend hashes lives for this experiment only.
This is a benchmark-local cache. Each sample checks both sets of paths against
Nix and verifies the number of backend computations. Incremental cases always
use a single seed. Their internal second-pass times exclude startup and printing
and should be compared with each other.

Unchanged inputs, an identical replacement and an unreachable edit should all
give zero computations. Editing one consumer should give one. Editing the first
library should recompute it and all its consumers. Editing the compiler should
recompute all n reachable recipes.

## Apple M1 Pro results

The [smoke test](results/apple-m1-pro-synthetic-smoke.json) passed all 30 cases
with two seeds per process for the non-incremental cases. The
[standard sweep](results/apple-m1-pro-synthetic-standard.json) contains 68
cases. Lean matched the reference in all 68. All eight configurations returned
the same paths in 67. On the 10,000-node chain only Lean, iets with four
workers and fix with four workers completed the timed traversal. Upstream Nix
could still compute the same root in the ordered reference pass.

Median fresh-process wall time in milliseconds, three runs after one warmup.
Each row requests ten independent packages.

| Names declared | Lean | Nix | Lix | Brix | iets w1 | iets w4 | fix w1 | fix w4 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 | 34.4 | 72.7 | 71.7 | 10.7 | 9.3 | 10.4 | 9.2 | 9.2 |
| 10,000 | 37.6 | 76.6 | 76.7 | 15.1 | 12.6 | 12.6 | 14.8 | 12.7 |
| 100,000 | 122.7 | 127.4 | 144.2 | 56.1 | 62.4 | 58.7 | 67.9 | 56.4 |
| 1,000,000 | 1,473.6 | 784.6 | 1,159.6 | 527.0 | 694.2 | 705.1 | 710.0 | 830.7 |

[Definitions.graph](../Nixpkgs/Definitions.lean) indexes every declaration,
even when only ten recipe bodies are needed. At one million names, Lean's peak
RSS was 271 MiB and Nix's was 360 MiB. At a fixed catalog size of 10,000,
requesting one package took Lean 38 ms and requesting all took 221 ms.

The [stress sweep](results/apple-m1-pro-synthetic-stress.json) uses one sample
per configuration. These are leads for profiling. For example, Lean took
1,952 ms for one node with 10,000 inputs and 211 ms for 10,000 independent
roots. [Template linking](../Nixpkgs/Template.lean) deduplicates a list of keys
and looks up each reference by linear search. Measuring those two operations
separately would help explain the gap. Lean also took over a second for each
10,000-field case, even without package dependencies.

In contrast, generating a million numbers, filtering and transforming them
took Lean 102 ms, fix with four workers 308 ms and Nix 904 ms. Differences
include the cost of generating inputs in each language. For example, Lean
builds the script payload from a list of characters and Nix doubles strings.
The Lean synthetic executable was 106,495,744 bytes and took 4.22 s to rebuild
and link with dependencies already compiled.

The 100,000-node incremental experiment had 100 libraries. These are internal
second-pass measurements, one sample each. Lean matched all before and after
paths. Reusing every output still took 454 ms. Changing the compiler required
a full recomputation, which took longer with the cache than a fresh run
(2,380 ms).

| Edit | Recomputed | Second pass (ms) |
| --- | ---: | ---: |
| None | 0 | 454 |
| Identical replacement | 0 | 462 |
| Unreachable package | 0 | 487 |
| One consumer | 1 | 479 |
| One library | 1,000 | 516 |
| Compiler | 100,000 | 2,616 |

Lean matched all 34 stress cases. Across the other tools, 19 configurations
exited unsuccessfully across four deep workloads (chain, diamond, parallel
with one chain, and override). The report preserves these failures.
