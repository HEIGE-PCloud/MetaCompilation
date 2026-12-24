"""Lower the examples with MLIR and exercise the native 64-bit calling convention."""

import ctypes as c
from pathlib import Path
import subprocess
import tempfile

from native import check, link, translate


def main():
    if c.sizeof(c.c_void_p) != 8:
        raise RuntimeError("The MLIR examples assume a 64-bit target")
    descriptor = [c.POINTER(c.c_uint32)] * 2 + [c.c_uint64] * 3
    root = Path(__file__).resolve().parents[1]
    subprocess.run(["lake", "build", "MLIR.Tests", "mlirExample"], cwd=root, check=True)
    emitter = root / ".lake/build/bin/mlirExample"
    with tempfile.TemporaryDirectory() as tmp:
        for example, name in [
            ("guarded", "read_or_zero"),
            ("read", "read"),
            ("release", "release_then_read"),
            ("add", "wrapping_add"),
            ("quotient", "quotient"),
            ("roundTrip", "round_trip"),
            ("sum", "array_sum"),
            ("sum32", "array_sum32"),
            ("foldGuarded", "guarded_fold"),
            ("foldDivide", "divide_fold"),
            ("reverse", "reverse_in_place"),
            ("reverse32", "reverse_in_place32"),
            ("reverseTwice", "reverse_twice"),
            ("memcpy", "copy_bytes"),
            ("memcpy32", "copy_bytes32"),
            ("memmove", "move_bytes"),
            ("memmove32", "move_bytes32"),
            ("weighted", "weighted"),
            ("read2d", "read2d"),
            ("popcount", "popcount"),
        ]:
            ir = subprocess.check_output([emitter, example])
            library = link(translate(ir, index32=example.endswith("32")), tmp, name)
            fn = getattr(library, name)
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
            elif example in ("sum", "sum32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3
                for xs in ([], [42], [2**32 - 1, 1], [5, 7, 11], [2**31 + 1] * 257):
                    a = (c.c_uint32 * max(1, len(xs)))(*xs)
                    before = bytes(a)
                    check(fn(a, a, 0, len(xs), 1), sum(xs) % 2**32)
                    check(bytes(a), before)
            elif example in ("foldGuarded", "foldDivide"):
                fn.argtypes = descriptor
                cases = [[], [2], [2, 3, 7], [1, 2**32 - 1]]
                if example == "foldGuarded":
                    cases += [[0], [0, 1, 0, 5], [2, 0, 0]]
                for xs in cases:
                    a = (c.c_uint32 * max(1, len(xs)))(*xs)
                    before = bytes(a)
                    if example == "foldGuarded":
                        expected = sum(100 // x for x in xs if x) % 2**32
                    else:
                        expected = 100
                        for x in xs:
                            expected //= x
                    check(fn(a, a, 0, len(xs), 1), expected)
                    check(bytes(a), before)
            elif example in ("reverse", "reverse32", "reverseTwice"):
                index = c.c_uint32 if example == "reverse32" else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3
                fn.restype = None
                tail = [0xDEADBEEF, 0x01234567]
                for xs in ([], [42], [0, 2**32 - 1], [1, 2, 3], [4, 1, 4, 9], list(range(257))):
                    a = (c.c_uint32 * (len(xs) + len(tail)))(*xs, *tail)
                    fn(a, a, 0, len(xs), 1)
                    expected = xs if example == "reverseTwice" else xs[::-1]
                    check(list(a), expected + tail)
            elif example.startswith(("memcpy", "memmove")):
                check_transfer(fn, example)
            elif example == "weighted":
                fn.argtypes = [c.c_uint16, c.c_uint16, c.c_bool]
                fn.restype = c.c_uint16
                for x, y in [(3, 7), (0, 0), (65535, 32768)]:
                    check(fn(x, y, True), (x + 2 * y) % 2**16)
                    check(fn(x, y, False), (y + 3 * x) % 2**16)
            elif example == "read2d":
                # Two pointers, offset, two sizes, two strides and two indices.
                fn.argtypes = [c.POINTER(c.c_uint32)] * 2 + [c.c_uint64] * 7
                a = (c.c_uint32 * 16)(*range(100, 116))
                for row, col in [(5, 1), (1, 4)]:
                    for i in range(2):
                        for j in range(3):
                            check(fn(a, a, 2, 2, 3, row, col, i, j), a[2 + i * row + j * col])
            elif example == "popcount":
                fn.argtypes = [c.c_uint32]
                for x in (0, 1, 42, 2**31, 2**32 - 1):
                    check(fn(x), x.bit_count())
            else:
                raise AssertionError(f"Missing native checks for {example}")
            print(f"{name} passed")


def check_transfer(fn, example):
    """All in-bounds byte ranges in a small allocation, plus two-buffer transfers."""
    index = c.c_uint32 if example.endswith("32") else c.c_uint64
    pointer = c.POINTER(c.c_uint8)
    fn.argtypes = [pointer, index, pointer, index, index]
    fn.restype = None
    size = 9
    array = c.c_uint8 * size
    initial = bytes(range(size))
    other = bytes(range(128, 128 + size))
    for n in range(size + 1):
        for dst in range(size - n + 1):
            for src in range(size - n + 1):
                for shared in (False, True):
                    if shared and example.startswith("memcpy") and abs(dst - src) < n:
                        continue  # Overlap is checked only by Lean for memcpy.
                    a = array(*initial)
                    b = a if shared else array(*other)
                    expected = bytearray(initial)
                    expected[dst:dst + n] = bytes(b)[src:src + n]
                    fn(a, dst, b, src, n)
                    check(bytes(a), bytes(expected))
                    if not shared:
                        check(bytes(b), other)


if __name__ == "__main__":
    main()
