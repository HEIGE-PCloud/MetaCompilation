"""Validate each proposed transpose schedule, then time its native CPU schedule."""

import argparse
import ctypes as c
from itertools import product
from pathlib import Path
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns

from check import build_native, check


def compile_schedules(root, emitter, tmp, proposals):
    scalar = build_native(root, emitter, tmp, "sysTransposeScalar",
                          "sys_transpose_scalar").sys_transpose_scalar
    candidates = {"scalar": scalar}
    # Let the Lean checker decide which proposals are allowed to reach MLIR.
    for i, (load, store) in enumerate(proposals):
        library = build_native(root, emitter, tmp, "schedule", f"candidate_{i}",
                               "serial", load, store)
        candidates[f"{load}/{store}"] = library.sys_transpose
    return candidates


def measure(candidates, rows, cols):
    word, index = c.c_uint32, c.c_uint64
    n = rows * cols
    buf = word * n
    src = buf(*(i * 1664525 + 1013904223 for i in range(n)))
    original = bytes(src)
    reference = bytes(buf(*(src[i * cols + j] for j in range(cols) for i in range(rows))))
    outputs = {key: buf() for key in candidates}
    args = {}
    for key, fn in candidates.items():
        dim = word if key == "scalar" else index
        fn.argtypes = ([c.POINTER(word)] * 2 + [index] * 3) * 2 + [dim, dim]
        fn.restype = None
        dst = outputs[key]
        args[key] = (src, src, 0, n, 1, dst, dst, 0, n, 1, rows, cols)
        fn(*args[key])
        if bytes(dst) != reference or bytes(src) != original:
            raise AssertionError((key, rows, cols))

    batch = max(1, 1_000_000 // n)
    times = {key: [] for key in candidates}
    keys = list(candidates)
    for trial in range(10):
        for i in range(len(keys)):
            key = keys[(i + trial) % len(keys)]
            fn, inputs = candidates[key], args[key]
            start = perf_counter_ns()
            for _ in range(batch):
                fn(*inputs)
            times[key].append((perf_counter_ns() - start) / batch / 1000)
    for key in keys:
        check(bytes(outputs[key]) == reference, True)
    check(bytes(src) == original, True)
    return [median(times[key]) for key in keys]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proposal", action="append", nargs=2, metavar=("LOAD", "STORE"),
                        help="one pair of lane orders, e.g. yx xy. Repeat for more.")
    options = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    subprocess.run(["lake", "build", "mlirExample"], cwd=root, check=True)
    emitter = root / ".lake/build/bin/mlirExample"
    proposals = options.proposal or product(("xy", "yx"), repeat=2)
    with tempfile.TemporaryDirectory() as tmp:
        candidates = compile_schedules(root, emitter, tmp, proposals)
        print("CPU median µs per call (10 batches, preallocated buffers)")
        print("shape", *candidates, sep="\t")
        for m, n in [(31, 49), (256, 256), (1024, 1024)]:
            values = measure(candidates, m, n)
            print(f"{m}x{n}", *(f"{t:.2f}" for t in values), sep="\t")


if __name__ == "__main__":
    main()
