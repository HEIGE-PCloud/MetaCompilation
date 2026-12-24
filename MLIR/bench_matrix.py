"""Benchmark checked matrix kernels on prearranged inputs, without conversion time."""

import ctypes as c
from pathlib import Path
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns

from check import build_native, check_matrix


def time_kernels(kernels, size):
    word = c.c_uint32
    count = size * size
    array = word * count
    left = array(*(i * 2654435761 + 9 for i in range(count)))
    right = array(*(i * 2246822519 + 17 for i in range(count)))
    cols = array(*(right[t * size + j] for j in range(size) for t in range(size)))
    outputs = [array() for _ in kernels]

    def descriptor(a):
        return a, a, 0, count, 1

    calls = []
    for (name, fn), dst in zip(kernels, outputs):
        b = right if name == "rows" else cols
        args = (*descriptor(left), *descriptor(b), *descriptor(dst), size, size, size)
        fn(*args)
        if bytes(dst) != bytes(outputs[0]):
            raise AssertionError(f"{name} disagrees with row-major kernel at {size}")
        calls.append((fn, args))
    samples = [[] for _ in calls]
    batch = max(1, 5_000_000 // size**3)
    for trial in range(9):
        for offset in range(len(calls)):
            i = (trial + offset) % len(calls)
            fn, args = calls[i]
            start = perf_counter_ns()
            for _ in range(batch):
                fn(*args)
            samples[i].append((perf_counter_ns() - start) / batch / 1000)
    return [median(xs) for xs in samples]


def main():
    root = Path(__file__).resolve().parents[1]
    subprocess.run(["lake", "build", "mlirExample"], cwd=root, check=True)
    emitter = root / ".lake/build/bin/mlirExample"
    with tempfile.TemporaryDirectory() as tmp:
        for suffix in ("", "32"):
            kernels = []
            for label, variant, symbol in [
                ("rows", "", ""), ("columns", "Columns", "_columns"), ("vector", "Vector", "_vector")
            ]:
                example = "sysMatrix" + variant + suffix
                name = "sys_matrix" + symbol + suffix
                fn = getattr(build_native(root, emitter, tmp, example, name), name)
                check_matrix(fn, example)
                kernels.append((label, fn))
            print(f"index={suffix or '64'}  median microseconds per call")
            print("    n       rows    columns     vector")
            for size in (32, 63, 128, 257):
                times = time_kernels(kernels, size)
                print(f"{size:5d}" + "".join(f"{us:11.2f}" for us in times))


if __name__ == "__main__":
    main()
