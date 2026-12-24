"""Compile and run the standalone examples, including boundary inputs."""

from itertools import groupby
from math import comb, gcd
from pathlib import Path
import os
import select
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


def check_preview(binary):
    live_pipe(binary, [(b"\x00A\x1b", b".A."), (b"\t\n\r", b"\t\n.")])
    for source in (b"", bytes(range(256)), bytes(range(256)) * 33 + b"end"):
        expected = bytes(x if x in (9, 10) or chr(x).isascii() and chr(x).isprintable()
                         else 46 for x in source)
        result = subprocess.check_output([binary], input=source, timeout=10)
        if result != expected:
            raise AssertionError(("AsciiPreview", len(source), result[:80]))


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
    live_pipe(binary, [(b"abc", b"ABC"), (b"def", b"DEF")])
    stream_errors(binary)


def live_pipe(binary, exchanges):
    # Do not close stdin between exchanges. Waiting for EOF or buffering
    # output until the next read would deadlock a real interactive caller.
    with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0) as child:
        try:
            for data, expected in exchanges:
                child.stdin.write(data)
                received = bytearray()
                while len(received) < len(expected):
                    if not select.select([child.stdout], [], [], 5)[0]:
                        raise AssertionError((binary.name, "no output before EOF", data, received))
                    part = child.stdout.read(len(expected) - len(received))
                    if not part:
                        break
                    received.extend(part)
                if received != expected:
                    raise AssertionError((binary.name, data, expected, received))
            child.stdin.close()
            if child.wait(timeout=5) or child.stdout.read():
                raise AssertionError((binary.name, "unexpected exit or extra output"))
        finally:
            if child.poll() is None:
                child.kill()


def stream_errors(binary):
    with open(os.devnull, "wb") as source:
        result = subprocess.run([binary], stdin=source, capture_output=True, timeout=5)
        if result.returncode != 1 or result.stdout:
            raise AssertionError((binary.name, "input error", result))
    with open(os.devnull, "rb") as sink:
        result = subprocess.run([binary], input=b"x", stdout=sink, timeout=5)
        if result.returncode != 1:
            raise AssertionError((binary.name, "output error", result.returncode))


def check_undelta(binary):
    live_pipe(binary, [(bytes([255, 2]), bytes([255, 1])), (bytes([254]), bytes([255]))])
    for source in (b"", b"\x00", bytes([100, 1, 254]), bytes(range(256)) * 65 + b"end"):
        total = 0
        expected = bytearray()
        for delta in source:
            total = (total + delta) % 256
            expected.append(total)
        result = subprocess.check_output([binary], input=source, timeout=10)
        if result != expected:
            raise AssertionError(("Undelta", len(source), result[:20]))
    reject(binary, "one", "two")


def check_squeeze(binary):
    def squeezed(data):
        return bytes(k for k, _ in groupby(data))

    live_pipe(binary, [(b"aaa", b"a"), (b"aabbb", b"b"), (b"b\0\0a", b"\0a")])
    stream_errors(binary)
    reject(binary, "one", "two")
    data = bytes(range(256)) * 4 + b"z" * 8192 + b"\x00\xff" * 4096
    for source in (b"", b"\x00", b"a" * 8193, b"ab" * 2048 + b"bcd", data):
        result = subprocess.check_output([binary], input=source, timeout=10)
        if result != squeezed(source):
            raise AssertionError(("Squeeze", len(source), result[:20]))
    argument = ("xyz" * 1365 + "aa") * 3
    if subprocess.check_output([binary, argument]) != squeezed(argument.encode()):
        raise AssertionError("argument partition")

    # Force short reads/writes deterministically, including a zero-progress
    # output device. The native code must drain the full output or fail.
    ir = binary.with_suffix(".ll").read_text()
    if "@realloc(" in ir or "@sys_stream(" not in ir:
        raise AssertionError("Squeeze must use bounded streaming input")
    for name, count in [("read", 17), ("write", 7)]:
        site = f"call i64 @{name}("
        if site not in ir:
            raise AssertionError(f"missing {name} call")
        ir = ir.replace(site, f"call i64 @short_{name}(")
        ir += f"""
define internal i64 @short_{name}(i32 %fd, ptr %buf, i64 %n) {{
  %small = icmp ult i64 %n, {count}
  %size = select i1 %small, i64 %n, i64 {count}
  %result = call i64 @{name}(i32 %fd, ptr %buf, i64 %size)
  ret i64 %result
}}
"""
    with tempfile.TemporaryDirectory() as tmp:
        executable = Path(tmp) / "Squeeze"
        for stuck in (False, True):
            code = ir
            if stuck:
                code = code.replace("call i64 @short_write(", "call i64 @blocked(")
                code += "define internal i64 @blocked(i32, ptr, i64) { ret i64 0 }\n"
            subprocess.run(["clang", "-Wno-override-module", "-x", "ir", "-", "-o", executable],
                           input=code, text=True, check=True)
            result = subprocess.run([executable], input=data, capture_output=True, timeout=10)
            if (result.returncode, result.stdout) != ((1, b"") if stuck else (0, squeezed(data))):
                raise AssertionError(("short I/O", stuck, result.returncode, result.stdout[:20]))


def check_gray(binary):
    # Include every possible little-endian sample. Rounding to the nearest
    # output level has no ties since adjacent levels are 257 units apart.
    llvm = binary.with_suffix(".ll").read_text()
    stack = [line for line in llvm.splitlines() if " = alloca " in line]
    if (len(stack) != 2 or any("i64 4096," not in line for line in stack)
            or any(name in llvm for name in ("@malloc(", "@calloc(", "@realloc("))):
        raise AssertionError(("unexpected Gray16 scratch space", stack))
    pixels = range(65536)
    raw = b"".join(x.to_bytes(2, "little") for x in pixels)
    expected = bytes(round(x / 257) for x in pixels)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "in"
        dst = Path(tmp) / "out"

        def run(exe, data, output, code):
            src.write_bytes(data)
            result = subprocess.run([exe, src, dst], capture_output=True, timeout=10)
            if (result.returncode, result.stdout, result.stderr) != (code, b"", b""):
                raise AssertionError((exe, len(data), result))
            if dst.read_bytes() != output or src.read_bytes() != data:
                raise AssertionError(("Gray16", len(data)))
            dst.unlink()

        run(binary, b"", b"", 0)
        run(binary, b"\xff", b"", 3)
        run(binary, raw, expected, 0)
        run(binary, raw[:-1], expected[:-1], 3)
        run(binary, raw + b"\x80", expected, 3)

        # Split records between successive calls. A one-byte final read
        # may either complete the last pixel or start an incomplete one.
        ir = binary.with_suffix(".ll").read_text()
        ir = ir.replace("call i64 @read(", "call i64 @odd_read(")
        ir += """
define internal i64 @odd_read(i32 %fd, ptr %buffer, i64 %n) {
  %small = icmp ult i64 %n, 17
  %count = select i1 %small, i64 %n, i64 17
  %done = call i64 @read(i32 %fd, ptr %buffer, i64 %count)
  ret i64 %done
}
"""
        exe = Path(tmp) / "odd"
        subprocess.run(["clang", "-Wno-override-module", "-x", "ir", "-", "-o", exe],
                       input=ir, text=True, check=True)
        run(exe, raw, expected, 0)
        run(exe, raw[:-1], expected[:-1], 3)


def check_files(binary):
    def normalize(data):
        return data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")

    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "input α.bin"
        dst = Path(tmp) / "output β.bin"
        reject(binary)
        reject(binary, src)
        reject(binary, src, dst, "extra")

        def run(exe, code, stderr=b""):
            result = subprocess.run([exe, src, dst], capture_output=True, timeout=10)
            if (result.returncode, result.stdout, result.stderr) != (code, b"", stderr):
                raise AssertionError((exe, result))

        run(binary, 1)
        if dst.exists():
            raise AssertionError("created output before opening the input")
        for data in (b"", b"\r", b"\r\n\r\r\n\n", bytes(range(256)) * 33,
                     b"x" * 4095 + b"\r\n" + b"z" * 4094 + b"\r\n" + b"\0"):
            src.write_bytes(data)
            run(binary, 0)
            if dst.read_bytes() != normalize(data):
                raise AssertionError(("NormalizeLines", len(data)))
            run(binary, 1)
            if dst.read_bytes() != normalize(data) or src.read_bytes() != data:
                raise AssertionError("existing file changed")
            dst.unlink()
        dst.hardlink_to(src)
        run(binary, 1)
        if src.read_bytes() != data:
            raise AssertionError("input alias was truncated")
        dst.unlink()

        # Only the test executable interposes host calls. Trace each actual
        # fclose to stderr and force partial transfers and late failures.
        source = b"abcdef\r\n0123456789\r\n" * 3
        src.write_bytes(source)
        ir = binary.with_suffix(".ll").read_text()
        for ty, name in [("ptr", "fopen"), ("i32", "fclose"), ("i64", "read"), ("i64", "write")]:
            ir = ir.replace(f"call {ty} @{name}(", f"call {ty} @test_{name}(")
        ir += """
@src = internal global ptr null
@i = internal constant i8 105
@o = internal constant i8 111
define internal ptr @test_fopen(ptr %name, ptr %mode) {
  %file = call ptr @fopen(ptr %name, ptr %mode)
  %ch = load i8, ptr %mode
  %input = icmp eq i8 %ch, 114
  %prev = load ptr, ptr @src
  %value = select i1 %input, ptr %file, ptr %prev
  store ptr %value, ptr @src
  ret ptr %file
}
define internal i32 @test_fclose(ptr %file) {
  %input = load ptr, ptr @src
  %same = icmp eq ptr %file, %input
  %msg = select i1 %same, ptr @i, ptr @o
  %logged = call i64 @write(i32 2, ptr %msg, i64 1)
  %result = call i32 @fclose(ptr %file)
  %status = select i1 %same, i32 INPUT_STATUS, i32 OUTPUT_STATUS
  ret i32 %status
}
"""
        for op, cap in (("read", 7), ("write", 3)):
            ir += f"""
@{op}_first = internal global i1 true
define internal i64 @test_{op}(i32 %fd, ptr %ptr, i64 %request) {{
  %first = load i1, ptr @{op}_first
  store i1 false, ptr @{op}_first
  %proceed = or i1 %first, {op.upper()}_OK
  br i1 %proceed, label %transfer, label %failure
transfer:
  %short = icmp ult i64 %request, {cap}
  %count = select i1 %short, i64 %request, i64 {cap}
  %sent = call i64 @{op}(i32 %fd, ptr %ptr, i64 %count)
  ret i64 %sent
failure:
  ret i64 FAILURE
}}
"""
        exe = Path(tmp) / "instrumented"
        for failure in ("none", "read", "write", "stall", "close_input", "close_output"):
            code = ir.replace("INPUT_STATUS", "-1" if failure == "close_input" else "%result")
            code = code.replace("OUTPUT_STATUS", "-1" if failure == "close_output" else "%result")
            code = code.replace("READ_OK", "false" if failure == "read" else "true")
            code = code.replace("WRITE_OK", "false" if failure in ("write", "stall") else "true")
            code = code.replace("FAILURE", "0" if failure == "stall" else "-1")
            subprocess.run(["clang", "-Wno-override-module", "-x", "ir", "-", "-o", exe],
                           input=code, text=True, check=True)
            run(exe, int(failure != "none"), b"oi")
            expected = normalize(source)
            end = {"read": 7, "write": 3, "stall": 3}.get(failure)
            if dst.read_bytes() != expected[:end]:
                raise AssertionError((failure, dst.read_bytes()))
            run(exe, 1, b"i")
            dst.unlink()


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

    floor = build("FloorDiv")
    values = (-2**31, -2**31 + 1, -7, -3, -2, -1, 0, 1, 2, 3, 7, 2**31 - 1)
    for x in values:
        for y in values:
            check(floor, [x % 2**32, y % 2**32], (x // y if y else 0) % 2**32)
    print("FloorDiv passed")

    high = build("MulHigh")
    for x in (0, 1, 65535, 65536, 2**31, 2**32 - 1):
        for y in (0, 1, 2, 65536, 2**31 + 1, 2**32 - 1):
            check(high, [x, y], (x * y) >> 32)
    print("MulHigh passed")

    q15 = build("Q15")

    def signed16(x):
        return (x + 32768) % 65536 - 32768

    for x in (0, 1, 16384, 32767, 32768, 49152, 65535, 65536, 2**32 - 1):
        for y in (0, 1, 3, 16384, 32767, 32768, 65535, 0x12348001):
            check(q15, [x, y], ((signed16(x) * signed16(y)) >> 15) % 2**32)
    print("Q15 passed")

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

    check_preview(build("AsciiPreview"))
    print("AsciiPreview passed")

    check_upper(build("Upper"))
    print("Upper passed")

    check_gray(build("Gray16"))
    print("Gray16 passed")
    check_files(build("NormalizeLines"))
    print("NormalizeLines passed")
    check_undelta(build("Undelta"))
    print("Undelta passed")
    check_squeeze(build("Squeeze"))
    print("Squeeze passed")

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
