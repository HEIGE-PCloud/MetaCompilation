"""Compile and run the standalone examples, including boundary inputs."""

from math import comb, gcd
from pathlib import Path
import os
import subprocess
import tempfile


def build(name):
    source = Path(__file__).resolve().parent / (name + ".lean")
    path = subprocess.check_output([source.parent / "run", "--build-only", source], text=True)
    binary = Path(path.strip())
    if "func.func @main(" not in binary.with_suffix(".mlir").read_text():
        raise AssertionError(f"{name} did not emit a native entry point")
    if "define i32 @main(" not in binary.with_suffix(".ll").read_text():
        raise AssertionError(f"{name} lost main during lowering")
    return binary


def reject(binary, *args):
    result = subprocess.run([binary, *map(str, args)], capture_output=True)
    if result.returncode != 2 or result.stdout or not result.stderr:
        raise AssertionError((binary.name, args, result))


def check(binary, args, expected, stdin=None):
    result = subprocess.run([binary, *map(str, args)], input=stdin, stdout=subprocess.PIPE, check=True, timeout=10)
    if result.stdout != f"{expected}\n".encode():
        raise AssertionError((binary.name, args, expected, result.stdout))


def check_upper(binary):
    def compare(args, data, expected):
        result = subprocess.run([binary, *args], input=data, capture_output=True, check=True, timeout=10)
        if result.stdout != expected or result.stderr:
            raise AssertionError(("Upper", args, len(expected), result.stdout[:100], result.stderr))

    compare(["aZ café"], b"ignored", "AZ CAFé".encode())
    compare([""], b"ignored", b"")
    for n in (0, 1, 256, 4095, 4096, 4097, 2**20 + 1):
        data = (bytes(range(256)) * (n // 256 + 1))[:n]
        compare([], data, data.upper())
    reject(binary, "one", "two")
    # A read-only descriptor makes writes fail even when stdio buffers
    # the whole result until the final flush.
    with open(os.devnull, "rb") as sink:
        for data in (b"x", b"x" * 65536):
            result = subprocess.run([binary], input=data, stdout=sink, timeout=10)
            if result.returncode != 1:
                raise AssertionError(("Upper output error", len(data), result.returncode))


def check_reserve(binary):
    check(binary, [1024, 32], 1024)
    # Inject refusals *after* optimization. If LLVM elides a malloc/free
    # pair, the fallback tests must still catch the lost failure path.
    ir = subprocess.check_output([
        "clang", "-Wno-override-module", "-O2", "-S", "-emit-llvm",
        binary.with_suffix(".ll"), "-o", "-",
    ], text=True)
    ir = "".join(line.replace("@malloc(", "@limited(") if "call " in line else line
                 for line in ir.splitlines(keepends=True))
    ir += """
define internal ptr @limited(i64 %bytes) {
  %fits = icmp ule i64 %bytes, 64
  br i1 %fits, label %grant, label %deny
grant:
  %buf = call ptr @malloc(i64 %bytes)
  ret ptr %buf
deny:
  ret ptr null
}
"""
    with tempfile.TemporaryDirectory() as tmp:
        limited = Path(tmp) / "Reserve"
        subprocess.run(["clang", "-Wno-override-module", "-x", "ir", "-", "-o", limited],
                       input=ir, text=True, check=True)
        for a, b, expected in [(16, 1, 16), (17, 16, 16), (17, 18, 0), (2**32 - 1, 1, 1)]:
            check(limited, [a, b], expected)


def main():
    pages = build("Pages")
    for n in (0, 1, 4095, 4096, 4097, 2**32 - 1):
        for size in (0, 1, 2, 4096, 2**32 - 1):
            check(pages, [n, size], (n + size - 1) // size if size else 0)
    check(pages, ["0000000000000000000017", "008"], 3)
    for args in ([], [1], [1, 2, 3], ["", 1], ["-1", 4], ["3.5", 4], [" 1", 1],
                 [2**32, 1], [0, 2**32], [1, "9" * 100]):
        reject(pages, *args)
    print("Pages passed")

    euclid = build("Gcd")
    if "scf.while" not in euclid.with_suffix(".mlir").read_text():
        raise AssertionError("Euclid must stop as soon as the divisor reaches zero")
    for x in (0, 1, 2, 1071, 1836311903, 2**32 - 1):
        for y in (0, 1, 2, 462, 2971215073, 2**32 - 1):
            check(euclid, [x, y], gcd(x, y))
    print("Gcd passed")

    power = build("Power")
    if "scf.while" not in power.with_suffix(".mlir").read_text():
        raise AssertionError("Power must lower tail calls to a loop")
    for base in (0, 1, 2, 3, 65535, 2**32 - 1):
        for n in (0, 1, 2, 3, 10, 31, 32, 2**31, 2**32 - 1):
            check(power, [base, n], pow(base, n, 2**32))
    print("Power passed")

    binomial = build("Binomial")
    assembly = binomial.with_suffix(".mlir").read_text()
    if assembly.count("func.func private @recursive$") != 1 or assembly.count("func.call @recursive$") != 3:
        raise AssertionError("Binomial must share one function across both recursive calls")
    for n in (*range(21), 21, 2**32 - 1):
        for k in (*range(22), 2**32 - 1):
            check(binomial, [n, k], comb(n, k) if n <= 20 else 0)
    print("Binomial passed")

    check_reserve(build("Reserve"))
    print("Reserve passed")

    check_upper(build("Upper"))
    print("Upper passed")

    words = build("WordCount")
    check(words, ["one   two\tthree"], 3)
    check(words, [""], 0)
    check(words, [], 0, b"")
    check(words, [], 4, "café\t世界\none\0two".encode())
    check(words, [], 5000, b"  x\n" * 5000)
    for n in (4095, 4096, 4097, 8192, 2**20 + 1):
        check(words, [], 2, b"x" * (n - 2) + b"\0\xff")
    reject(words, "one", "two")
    print("WordCount passed")

    line = build("FirstLine")
    if "scf.while" not in line.with_suffix(".mlir").read_text():
        raise AssertionError("FirstLine must exit on the first match")
    check(line, ["café\nworld"], 5)
    for data in (b"", b"\n", b"x", b"\x00\r\n", b"abc\ndef\n", b"a" * 4096 + b"\n",
                 b"\n" + b"z" * 100000, bytes(range(256))):
        check(line, [], len(data.partition(b"\n")[0]), data)
    print("FirstLine passed")

    decimal = build("Decimal")
    if "scf.while" not in decimal.with_suffix(".mlir").read_text():
        raise AssertionError("Decimal must stop the native loop at the first non-digit")
    for value, expected in [("", 0), ("___", 0), ("1_024KiB", 1024), ("_12__3_4", 1234),
                            ("/123", 0), ("9:87", 9), ("4294967296", 0), ("4294967297", 1)]:
        check(decimal, [value], expected)
    check(decimal, [], 789, b"789\0" + b"9" * 16384)
    print("Decimal passed")

    scan = build("PrefixSum")
    reject(scan, 1, 2, "3x")
    reject(scan, 2**32)
    for xs in ([], [7], [3, 1, 4, 1, 5], [2**32 - 1, 1, 42], list(range(300))):
        total = 0
        expected = []
        for x in xs:
            total = (total + x) % 2**32
            expected.append(str(total))
        check(scan, xs, " ".join(expected))
    print("PrefixSum passed")


if __name__ == "__main__":
    main()
