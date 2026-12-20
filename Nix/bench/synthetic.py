"""Check and time independent synthetic package sets via run.sh --synthetic."""
import argparse
import hashlib
import json
import os
import platform
import random
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

from compare import HERE, evaluator_commands, measure

LEAN = ".lake/build/bin/syntheticBench"
TEMPLATE = (HERE / "synthetic.nix").read_text()
EDITS = ("none", "noop", "unreachable", "leaf", "library", "compiler")


def workloads(suite):
    # Each row describes a smoke test, a scaling sweep, and a stress test.
    sizes = {
        "chain": (8, [100, 1000, 10000], 100000),
        "wide": (8, [100, 1000], 10000),
        "diamond": ((3, 4), [(10, 8), (100, 8)], (1000, 8)),
        "dense": (8, [32, 128], 256),
        "catalog": ((8, 2), [(n, 10) for n in (100, 1000, 10000, 100000, 1000000)]
                    + [(10000, w) for w in (1, 100, 1000, 10000)], (1000000, 10)),
        "parallel": ((8, 2), [(1000, w) for w in (1, 10, 100, 1000)],
                     [(10000, w) for w in (1, 10, 100, 1000, 10000)]),
        "shared": ((8, 3), [(100, 50), (1000, 50)], (10000, 500)),
        "variants": ((8, 3), [(100, 50), (1000, 50)], (10000, 500)),
        "override": ((8, 4), [(1000, w) for w in (0, 500, 999)], (10000, 5000)),
        "env": (8, [100, 1000], 10000),
        "attrs": (8, [100, 1000], 10000),
        "script": (128, [1024, 65536, 1048576], 16 * 1048576),
        "escapes": ((128, 8), [(65536, w) for w in (128, 16, 4)], (1048576, 4)),
        "interpolate": ((8, 4), [(1000, 10), (1000, 1000), (10000, 100)], (100000, 1000)),
        "repeat": (8, [1000, 10000], 100000),
        "outputs": (4, [10, 100], 1000),
        "nested": (8, [32, 128], 512),
        "sources": (4, [10, 100], 1000),
        "config": (8, [100, 10000], 100000),
        "features": ((8, 3), [(256, 8), (4096, 12)], (65536, 16)),
        "transform": (8, [1000, 10000], 1000000),
        "merge": ((8, 2), [(100, 10), (1000, 10)], (10000, 100)),
        "matrix": ((8, 2), [(100, 10), (10000, 100)], (100000, 100)),
        "versions": ((8, 100), [(1000, 100), (10000, 100)], (1000000, 100)),
        "incremental": ((12, 3), (1000, 10), (100000, 100)),
    }
    for kind, row in sizes.items():
        items = row[("smoke", "standard", "stress").index(suite)]
        for item in items if isinstance(items, list) else [items]:
            n, w = item if isinstance(item, tuple) else (item, 1)
            for edit in EDITS if kind == "incremental" else ("none",):
                yield dict(kind=kind, n=n, w=w, edit=edit)


def expression(c, batch, ordered=False):
    files = c["files"] if c["kind"] == "sources" else "null"
    return (f'({TEMPLATE}) {{ kind="{c["kind"]}"; n={c["n"]}; w={c["w"]}; '
            f'seed={c["seed"]}; edit="{c["edit"]}"; files={files}; '
            f'batch={batch}; ordered={str(ordered).lower()}; }}')


def reference(c, batch, path, tools, env, timeout):
    # Avoid consuming the reference evaluator's native stack on deep chains.
    ordered = c["kind"] in ("chain", "parallel", "override", "diamond", "shared", "variants")
    path.write_text(expression(c, batch, ordered))
    value, _ = measure([tools["nix"], "--eval", "--strict", str(path)], env, timeout)
    n, w = c["n"], c["w"]
    roots = {"parallel": w, "catalog": w, "shared": n, "variants": n,
             "incremental": n - w - 1}.get(c["kind"], 1)
    lines = value.splitlines()
    if len(lines) != batch or any(len(line.split(",")) != roots for line in lines):
        raise ValueError("unexpected number of Nix roots")
    if not all(p.startswith(c["store"] + "/") and p.endswith(".drv")
               for line in lines for p in line.split(",")):
        raise ValueError("invalid reference path")
    return value


def check(value, expected):
    if value != expected:
        a, b = value.replace("\n", ",").split(","), expected.replace("\n", ",").split(",")
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"root {i}: got {a[i:i+1]!r}, expected {b[i:i+1]!r}")


def summarize(samples):
    return {key: round(statistics.median(s[key] for s in samples), 4) for key in samples[0]}


def diagnostic(exc, tmp):
    text = str(exc).replace(str(tmp), "<tmp>")
    return text if len(text) <= 600 else text[:250] + "\n...\n" + text[-340:]


def run(c, args, tools, source, tmp, env, rng):
    path = tmp / "case.nix"
    if c["kind"] == "sources":
        for i in range(c["n"]):
            (tmp / f"p{i}").write_text(f"source {i}\n")
    incremental = c["kind"] == "incremental"
    batch = 1 if incremental else args.batch
    expected = reference(c, batch, tmp / "reference.nix", tools, env, args.timeout)
    result = {"batch": batch}
    if "," in expected or batch > 1:
        result["roots_sha256"] = hashlib.sha256(expected.encode()).hexdigest()
    else:
        result["drvPath"] = expected
    path.write_text(expression(c, batch))
    lean = [LEAN, json.dumps(c), str(batch)]
    commands = evaluator_commands(tools, source, path, lean)
    if incremental:
        baseline = reference(dict(c, edit="none"), 1, tmp / "before.nix", tools, env, args.timeout)
        n, w = c["n"], c["w"]
        affected = {"compiler": n, "library": 1 + (n - 2) // w, "leaf": 1}.get(c["edit"], 0)
        if (baseline != expected) != (affected > 0):
            raise ValueError("edit did not have the intended effect")
        commands["Lean reuse"] = [*lean[:-1], "incremental"]
    samples = {label: [] for label in commands}
    errors = {}
    for i in range(-args.warmups, args.runs):
        order = list(commands)
        rng.shuffle(order)
        for label in order:
            if label in errors:
                continue
            try:
                value, stats = measure(commands[label], env, args.timeout)
                if label == "Lean reuse":
                    counters, before, value = value.splitlines()
                    check(before, baseline)
                    elapsed, computed = map(int, counters.split())
                    if computed != affected:
                        raise ValueError(f"recomputed {computed}, expected {affected}")
                    stats = dict(recompute_ms=elapsed / 1e6, computed=computed)
                else:
                    for key in ("wall_ms", "cpu_ms"):
                        stats[key] /= batch
                check(value, expected)
                if i >= 0:
                    samples[label].append(stats)
            except (RuntimeError, ValueError, OSError) as exc:
                errors[label] = diagnostic(exc, tmp)
    result["medians"] = {k: summarize(v) for k, v in samples.items() if k not in errors}
    if errors:
        result["errors"] = errors
    return result


def main():
    tools, source = json.loads(sys.argv[1]), sys.argv[2]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=("smoke", "standard", "stress"), default="standard")
    parser.add_argument("--only", nargs="+", choices=sorted({c["kind"] for c in workloads("smoke")}))
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--batch", type=int, default=1, help="seeds per process for non-incremental cases")
    parser.add_argument("--timeout", type=float, default=30, help="seconds per process")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args(sys.argv[3:])
    if min(args.runs, args.batch, args.timeout) <= 0 or args.warmups < 0:
        parser.error("need positive runs, batch and timeout, and nonnegative warmups")
    rng = random.Random(42)
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        env = dict(os.environ, NIX_REMOTE="dummy://", NIX_PATH="", XDG_CACHE_HOME=str(tmp),
                   BRIX_DELEGATE_NIX="/usr/bin/false")
        versions = {k: subprocess.check_output([v, "--version"], env=env, text=True).splitlines()[0]
                    for k, v in tools.items()}
        versions["lean"] = subprocess.check_output(["lean", "--version"], text=True).strip()
        store, _ = measure([tools["nix"], "--eval", "--expr", "builtins.storeDir"], env)
        report = dict(suite=args.suite, runs=args.runs, warmups=args.warmups, timeout=args.timeout,
                      platform=platform.platform(), source=source, tools=tools, versions=versions,
                      store=store, seed=42, cases=rows)
        print("kind n w edit   median wall ms per evaluation (Lean reuse is internal ms)")
        for case in workloads(args.suite):
            if args.only and case["kind"] not in args.only:
                continue
            print(*case.values(), end="  ", flush=True)
            try:
                data = run(dict(case, seed=42, store=store, files=str(tmp)),
                           args, tools, source, tmp, env, rng)
            except (RuntimeError, OSError, ValueError) as exc:
                data = {"errors": {"reference": diagnostic(exc, tmp)}}
            rows.append({**case, **data})
            print(" ".join(f"{k} {v.get('wall_ms', v.get('recompute_ms')):.2f}"
                           for k, v in data.get("medians", {}).items()),
                  "failed" if "errors" in data else "", *data.get("errors", {}), flush=True)
            if args.json:
                args.json.write_text(json.dumps(report, indent=2) + "\n")
    failed = sum(len(row.get("errors", {})) for row in rows)
    print(f"{len(rows)} cases, {failed} failures")
    if failed:
        if not args.json:
            for row in rows:
                for label, error in row.get("errors", {}).items():
                    print(row["kind"], label, error, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
