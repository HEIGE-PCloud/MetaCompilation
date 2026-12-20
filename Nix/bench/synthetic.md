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

The [package ID rerun](#package-id-rerun) compares the original suite below
with the new slot and input representations.

### Baseline at `3f559a8`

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

## Package ID rerun

Open the [interactive comparison](results/apple-m1-pro-ids.html) locally in
a browser. The file includes all the data and works offline.

The [smoke](results/apple-m1-pro-ids-smoke.json),
[standard](results/apple-m1-pro-ids-standard.json) and
[stress](results/apple-m1-pro-ids-stress.json) sweeps used the same pins, seeds,
sizes, batches and timeouts as the baseline. Every Lean case matched upstream
Nix's ordered final paths. Nix supplied reference paths by forcing producers
in order on deep cases. Five external configurations failed in the standard
sweep and twenty in the stress sweep, all on deep graphs. This includes
iets with four workers hitting its depth limit on the large diamond.

For ten requested packages out of one million, Lean's median fell from 1,474 ms
to 1,170 ms and peak RSS fell from 271 to 255 MiB. Declaring and indexing
the full catalog still takes time. The 10,000-field environment and structured
attribute tests still took over one second each. Those workloads have zero
producer slots.

### Interleaved runs

For the [paired measurements](results/apple-m1-pro-ids-pairs.json), both
executables were built locally, one from `3f559a8` and one with the package ID
changes. Each pair ran the same workload in fresh processes in shuffled
order. The transform case uses the standard size and the others use stress
sizes. We checked the resulting path or ordered multi-root digest against
the Nix reference, discarded one warmup pair and measured five pairs. The
table compares median wall times in milliseconds.

| Workload | Before | After | Before / after |
| --- | ---: | ---: | ---: |
| 10,000 dependencies on one root | 1,969.90 | 269.72 | 7.30× |
| Dense graph with 256 nodes | 257.93 | 176.72 | 1.46× |
| 10,000 nodes in 100 chains | 253.06 | 259.45 | 0.98× |
| 10,000 nodes in 10,000 chains | 213.80 | 214.87 | 1.00× |
| 100,000 uses of 1,000 producers | 1,381.52 | 219.17 | 6.30× |
| 100,000 uses of one producer | 201.50 | 193.88 | 1.04× |
| Filter and transform 10,000 numbers | 33.78 | 34.06 | 0.99× |

The largest gains are in recipes with many distinct producers. The real
[503-derivation Darwin stdenv](results/apple-m1-pro-ids-stdenv.json)
remained close to its [previous median](results/apple-m1-pro-stdenv-verified-paths.json)
at 158.40 ms versus 158.57 ms, with 15 runs after two warmups. In the same
rerun, iets with four workers took 106.23 ms and Nix took 487.52 ms.
All eight configurations returned the same final derivation path.
