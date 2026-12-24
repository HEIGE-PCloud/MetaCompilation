"""Lower the examples with MLIR and exercise the native 64-bit calling convention."""

import ctypes as c
from pathlib import Path
import subprocess
import tempfile


def main():
    if c.sizeof(c.c_void_p) != 8:
        raise RuntimeError("The MLIR examples assume a 64-bit target")
    descriptor = [c.POINTER(c.c_uint32)] * 2 + [c.c_uint64] * 3
    root = Path(__file__).resolve().parents[1]
    subprocess.run(["lake", "build", "MLIR.Tests", "mlirExample"], cwd=root, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        for example, name in [
            ("guarded", "read_or_zero"),
            ("read", "read"),
            ("release", "release_then_read"),
            ("add", "wrapping_add"),
            ("quotient", "quotient"),
            ("roundTrip", "round_trip"),
        ]:
            ir = subprocess.check_output([root / ".lake/build/bin/mlirExample", example])
            for cmd in [
                ["mlir-opt", "--convert-scf-to-cf", "--convert-to-llvm", "--reconcile-unrealized-casts"],
                ["mlir-translate", "--mlir-to-llvmir"],
            ]:
                ir = subprocess.check_output(cmd, input=ir)
            lib = Path(tmp) / f"{name}.so"
            subprocess.run(
                ["clang", "-shared", "-fPIC", "-O2", "-Wno-override-module", "-x", "ir", "-", "-o", lib],
                input=ir, check=True,
            )
            fn = getattr(c.CDLL(str(lib)), name)
            fn.restype = c.c_uint32
            if example in ("read", "guarded"):
                # Identity-layout memref descriptor followed by the index.
                fn.argtypes = descriptor + [c.c_uint64]
                a = (c.c_uint32 * 16)(*range(1, 17))
                for i in range(16):
                    check(fn(a, a, 0, 16, 1, i), i + 1)
                if example == "guarded":
                    for i in (16, 17, 2**63, 2**64 - 1):
                        check(fn(a, a, 0, 16, 1, i), 0)
            elif example == "release":
                # Ownership of the first buffer passes to memref.dealloc.
                fn.argtypes = descriptor * 2
                malloc = c.CDLL(None).malloc
                malloc.argtypes = [c.c_size_t]
                malloc.restype = c.POINTER(c.c_uint32)
                a = malloc(4)
                if not a:
                    raise MemoryError
                b = (c.c_uint32 * 1)(42)
                check(fn(a, a, 0, 1, 1, b, b, 0, 1, 1), 42)
            elif example == "add":
                fn.argtypes = [c.c_uint32, c.c_uint32]
                for x, y in [(7, 9), (2**32 - 1, 1), (2**31, 2**31 + 5)]:
                    check(fn(x, y), (x + y) % 2**32)
            elif example == "quotient":
                fn.argtypes = [c.c_uint32, c.c_uint32]
                for x, y in [(9, 2), (0, 1), (2**32 - 1, 3)]:
                    check(fn(x, y), x // y)
            elif example == "roundTrip":
                fn.argtypes = [c.c_uint32]
                for x in (0, 1, 42, 2**31, 2**32 - 1):
                    check(fn(x), x)
            else:
                raise AssertionError(f"Missing native checks for {example}")
            print(f"{name} passed")


def check(actual, expected):
    if actual != expected:
        raise AssertionError(f"Expected {expected}, got {actual}")


if __name__ == "__main__":
    main()
