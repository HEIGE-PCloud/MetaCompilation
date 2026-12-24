"""Lower the examples with MLIR and exercise the native 64-bit calling convention."""

from bisect import bisect_left
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import subprocess
import tempfile
from threading import Barrier
from time import monotonic, sleep


def build_native(root, emitter, tmp, example, name, *args):
    ir = subprocess.check_output([emitter, example, *args])
    if example in ("sysForeign", "sysForeign32"):
        check(ir.count(b"func.func private @sys_import_remainder("), 1)
        check(ir.count(b"func.call @sys_import_remainder("), 2)
    if example.startswith(("sysBaseline", "sysOptimized")):
        optimized = example.startswith("sysOptimized")
        check(ir.count(b"arith.muli"), 1 if optimized else 4)
        check(ir.count(b"scf.if"), 0 if optimized else 1)
        check(ir.count(b"arith.divui"), 0 if optimized else 1)
    if example.startswith("sysScratch"):
        for op in (b"memref.alloc", b"memref.dealloc", b"memref.dim", b"scf.if"):
            check(ir.count(op), 0)
        for op in (b"memref.store", b"memref.load"):
            check(ir.count(op), 1)
    if example.startswith(("sysSeparate", "sysFused")):
        check(ir.count(b"scf.for"), 1 if example.startswith("sysFused") else 2)
    # The generic LLVM conversion defaults to host-sized indices.
    lower = ["--convert-to-llvm"]
    if example.endswith("32"):
        lower = [
            "--convert-arith-to-llvm=index-bitwidth=32",
            "--convert-cf-to-llvm=index-bitwidth=32",
            "--finalize-memref-to-llvm=index-bitwidth=32",
            "--convert-func-to-llvm=index-bitwidth=32",
        ]
    if example.startswith("sysMatrixVector"):
        check(ir.count(b"vector.reduction <add>"), 1)
        check(ir.count(b"vector.load"), 0 if example.endswith("32") else 2)
        check(ir.count(b"vector.from_elements"), 2 if example.endswith("32") else 0)
        if example.endswith("32"):
            lower = ["--convert-vector-to-llvm", *lower]
    if b"memref.subview" in ir:
        lower = ["--expand-strided-metadata", "--lower-affine", *lower]
    for cmd in [
        ["mlir-opt", "--convert-scf-to-cf", *lower, "--reconcile-unrealized-casts"],
        ["mlir-translate", "--mlir-to-llvmir"],
    ]:
        ir = subprocess.check_output(cmd, input=ir)
    if example.startswith(("sysQueuePush", "sysQueuePop")):
        ops = [line for line in ir.splitlines() if b"atomicrmw" in line]
        check(len(ops), 2)
        check(b"atomicrmw or " in ops[0] and b"i32 0 acq_rel" in ops[0], True)
        value = b"1" if "Push" in example else b"0"
        check(b"atomicrmw xchg " in ops[1] and b"i32 " + value + b" acq_rel" in ops[1], True)
        payload = b"store i32" if "Push" in example else b"load i32"
        check(ir.index(ops[0]) < ir.index(payload) < ir.index(ops[1]), True)
    extra = []
    if example in ("sysVec", "sysVec32", "sysList", "sysList32", "sysHandle", "sysHandle32",
                   "sysBox", "sysBox32"):
        # Match the allocation ABI of each index width, including
        # 32-bit indices on a host with 64-bit pointers.
        ir = ir.replace(b"@malloc(", b"@checked_alloc(")
        ir = ir.replace(b"@free(", b"@checked_free(")
        width = 32 if example.endswith("32") else 64
        extra = ["-x", "c", f"-DINDEX_T=uint{width}_t", root / "MLIR/check_alloc.c"]
    if example in ("sysForeign", "sysForeign32"):
        extra = ["-x", "c", root / "MLIR/check_foreign.c"]
    lib = Path(tmp) / f"{name}.so"
    subprocess.run(
        ["clang", "-shared", "-fPIC", "-O2", "-Wno-override-module", "-x", "ir", "-", *extra, "-o", lib],
        input=ir, check=True,
    )
    return c.CDLL(str(lib))


def check_matrix(fn, example):
    word = c.c_uint32
    index = word if example.endswith("32") else c.c_uint64
    fn.argtypes = ([c.POINTER(word)] * 2 + [index] * 3) * 3 + [word] * 3
    fn.restype = None
    mask = 2**32 - 1
    sentinel = 0xDEADBEEF

    def buffer(values):
        return (word * (len(values) + 2))(sentinel, *values, sentinel)

    def descriptor(storage):
        data = c.cast(c.byref(storage, c.sizeof(word)), c.POINTER(word))
        return data, data, 0, len(storage) - 2, 1

    shapes = [(m, k, n) for m in range(5) for k in range(7) for n in range(6)]
    shapes.extend([(7, 8, 9), (11, 17, 13), (1, 257, 3), (32, 32, 32)])
    for m, k, n in shapes:
        left = [(i * 2654435761 + mask) & mask for i in range(m * k)]
        right = [(i * 2246822519 + 17) & mask for i in range(k * n)]
        expected = [sum(left[i*k+t] * right[t*n+j] for t in range(k)) & mask
                    for i in range(m) for j in range(n)]
        if "Columns" in example or "Vector" in example:
            right = [right[t*n+j] for j in range(n) for t in range(k)]
        a, b, dst = buffer(left), buffer(right), buffer([sentinel] * (m * n))
        fn(*descriptor(a), *descriptor(b), *descriptor(dst), m, k, n)
        check(list(a), [sentinel, *left, sentinel])
        check(list(b), [sentinel, *right, sentinel])
        check(list(dst), [sentinel, *expected, sentinel])


def check_transpose(root, emitter, tmp):
    # Device verification and code generation do not need a GPU driver.
    ir = subprocess.check_output([emitter, "gpuTranspose"])
    check(ir.count(b"gpu.barrier"), 1)
    check(ir.count(b"known_block_size = array<i32: 16, 16, 1>"), 1)
    pipeline = ("builtin.module(gpu.module(convert-scf-to-cf,convert-gpu-to-nvvm,"
                "reconcile-unrealized-casts),nvvm-attach-target{chip=sm_80},"
                "gpu-module-to-binary{format=assembly})")
    ptx = subprocess.check_output(["mlir-opt", "--pass-pipeline=" + pipeline], input=ir)
    check(b".entry transpose(" in ptx, True)
    # Check the instruction sequence, independent of PTX register names.
    position = 0
    for op in (b"ld.global.", b"st.shared.", b"bar.sync", b"ld.shared.", b"st.global."):
        position = ptx.index(op, position) + len(op)

    for load, store in (("xx", "yx"), ("xy", "yy"), ("invalid", "xy")):
        bad = subprocess.run([emitter, "schedule", "serial", load, store], capture_output=True)
        if bad.returncode == 0 or bad.stdout or b"permutation" not in bad.stderr:
            raise AssertionError(("should reject schedule", load, store))
    check(subprocess.check_output([emitter, "schedule", "device", "yx", "xy"]), ir)
    fn = build_native(root, emitter, tmp, "sysTranspose", "sys_transpose").sys_transpose
    scalar = build_native(root, emitter, tmp, "sysTransposeScalar",
                          "sys_transpose_scalar").sys_transpose_scalar
    word, index = c.c_uint32, c.c_uint64
    fn.argtypes = ([c.POINTER(word)] * 2 + [index] * 3) * 2 + [index, index]
    fn.restype = None
    scalar.argtypes = fn.argtypes[:-2] + [word, word]
    scalar.restype = None
    for rows in (0, 1, 2, 15, 16, 17, 31, 32, 35):
        for cols in (0, 1, 3, 15, 16, 17, 32, 49):
            n = rows * cols
            raw = [(i * 2654435761 + 7) % 2**32 for i in range(n)]
            src = (word * n)(*raw)
            for transpose in (scalar, fn):
                dst = (word * (n + 2))(*([0xDEADBEEF] * (n + 2)))
                ptr = c.cast(c.byref(dst, c.sizeof(word)), c.POINTER(word))
                transpose(src, src, 0, n, 1, ptr, ptr, 0, n, 1, rows, cols)
                expected = [raw[i * cols + j] for j in range(cols) for i in range(rows)]
                check(list(dst), [0xDEADBEEF, *expected, 0xDEADBEEF])
                check(list(src), raw)
    print("transpose (PTX generation and 72 CPU shapes) passed")


def check_queue(root, emitter, tmp, suffix):
    """Exercise two separate native callers. ctypes.CDLL releases the GIL on each call."""
    word = c.c_uint32
    index = word if suffix else c.c_uint64
    desc = [c.POINTER(word)] * 2 + [index] * 3

    def function(op, argtypes):
        name = "sys_queue_" + op + suffix
        lib = build_native(root, emitter, tmp, "sysQueue" + op.title() + suffix, name)
        fn = getattr(lib, name)
        fn.argtypes = argtypes
        fn.restype = word
        return fn

    push = function("push", desc * 2 + [word, word])
    pop = function("pop", desc * 2 + [word] + desc)
    advance = function("advance", [word, word])
    check(advance(2**32 - 2, 2**32 - 1), 0)
    check(advance(2**32 - 3, 2**32 - 1), 2**32 - 2)

    def ref(array):
        return (array, array, 0, len(array), 1)

    for n in (1, 3, 64):
        flags = (word * n)()
        data = (word * n)()
        result = (word * 1)(42)
        ring = ref(flags) + ref(data)
        dst = ref(result)
        check(pop(*ring, 0, *dst), 0)
        check(result[0], 42)
        for i in range(n):
            check(push(*ring, i, i), 1)
        check(push(*ring, 0, 99), 0)
        for i in range(n):
            check(pop(*ring, i, *dst), 1)
            check(result[0], i)

        values = [0, 2**32 - 1] + [(i * 2654435761) % 2**32 for i in range(1022)]
        start = Barrier(2, timeout=10)
        deadline = monotonic() + 30

        def transfer(write):
            cursor = 0
            received = []
            start.wait()
            for x in values:
                while True:
                    ok = push(*ring, cursor, x) if write else pop(*ring, cursor, *dst)
                    if ok == 1:
                        break
                    check(ok, 0)
                    if monotonic() > deadline:
                        raise TimeoutError(("queue stalled", n, cursor, write))
                    sleep(0.00005)
                if not write:
                    received.append(result[0])
                cursor = advance(cursor, n)
            return received

        with ThreadPoolExecutor(max_workers=2) as pool:
            producer = pool.submit(transfer, True)
            consumer = pool.submit(transfer, False)
            producer.result()
            check(consumer.result(), values)
        check(list(flags), [0] * n)
    print(f"sys_queue{suffix} passed")


def main():
    if c.sizeof(c.c_void_p) != 8:
        raise RuntimeError("The MLIR examples assume a 64-bit target")
    descriptor = [c.POINTER(c.c_uint32)] * 2 + [c.c_uint64] * 3
    root = Path(__file__).resolve().parents[1]
    subprocess.run(["lake", "build", "MLIR.Tests", "mlirExample"], cwd=root, check=True)
    emitter = root / ".lake/build/bin/mlirExample"
    rows = subprocess.check_output([emitter, "sysReference"], text=True).splitlines()
    increments = [tuple(map(int, row.split())) for row in rows]
    check(len(increments), 81)
    rows = subprocess.check_output([emitter, "sysWindowReference"], text=True).splitlines()
    updates = [tuple(map(int, row.split())) for row in rows]
    check(len(updates), 1192)
    with tempfile.TemporaryDirectory() as tmp:
        check_transpose(root, emitter, tmp)
        for suffix in ("", "32"):
            check_queue(root, emitter, tmp, suffix)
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
            ("sysLookup", "sys_lookup"),
            ("sysLookup32", "sys_lookup32"),
            ("sysIncrement", "sys_increment"),
            ("sysIncrement32", "sys_increment32"),
            ("sysSquare", "sys_square"),
            ("sysWindowSum", "sys_window_sum"),
            ("sysWindowSum32", "sys_window_sum32"),
            ("sysWindow", "sys_window"),
            ("sysWindow32", "sys_window32"),
            ("sysPool", "sys_pool"),
            ("sysPool32", "sys_pool32"),
            ("sysList", "sys_list"),
            ("sysList32", "sys_list32"),
            ("sysListReverse", "sys_list_reverse"),
            ("sysListReverse32", "sys_list_reverse32"),
            ("sysMatrixVector", "sys_matrix_vector"),
            ("sysMatrixVector32", "sys_matrix_vector32"),
            ("sysStored", "sys_stored"),
            ("sysStored32", "sys_stored32"),
            ("sysByteLE", "sys_byte_le"),
            ("sysByteLE32", "sys_byte_le32"),
            ("sysByteBE", "sys_byte_be"),
            ("sysByteBE32", "sys_byte_be32"),
            ("sysMatrix", "sys_matrix"),
            ("sysMatrix32", "sys_matrix32"),
            ("sysMatrixColumns", "sys_matrix_columns"),
            ("sysMatrixColumns32", "sys_matrix_columns32"),
            ("sysSeparate", "sys_separate"),
            ("sysSeparate32", "sys_separate32"),
            ("sysFused", "sys_fused"),
            ("sysFused32", "sys_fused32"),
            ("sysScratch", "sys_scratch"),
            ("sysScratch32", "sys_scratch32"),
            ("sysBaseline", "sys_baseline"),
            ("sysBaseline32", "sys_baseline32"),
            ("sysOptimized", "sys_optimized"),
            ("sysOptimized32", "sys_optimized32"),
            ("sysForeign", "sys_foreign"),
            ("sysForeign32", "sys_foreign32"),
            ("sysTable", "sys_table"),
            ("sysTable32", "sys_table32"),
            ("sysMean", "sys_mean"),
            ("sysMean32", "sys_mean32"),
            ("sysArena", "sys_arena"),
            ("sysArena32", "sys_arena32"),
            ("sysBox", "sys_box"),
            ("sysBox32", "sys_box32"),
            ("sysHash", "sys_hash"),
            ("sysHash32", "sys_hash32"),
            ("sysHandle", "sys_handle"),
            ("sysHandle32", "sys_handle32"),
            ("sysSpan", "sys_span"),
            ("sysSpan32", "sys_span32"),
            ("sysVec", "sys_vec"),
            ("sysVec32", "sys_vec32"),
            ("sysParity", "sys_parity"),
            ("sysParity32", "sys_parity32"),
            ("sysSearch", "sys_search"),
            ("sysSearch32", "sys_search32"),
            ("sysSum", "sys_sum"),
            ("sysSum32", "sys_sum32"),
            ("sysExchange", "sys_exchange"),
            ("sysExchange32", "sys_exchange32"),
            ("sysTwice", "sys_twice"),
            ("sysBounded", "sys_bounded"),
            ("sysDivide", "sys_divide"),
            ("weighted", "weighted"),
            ("read2d", "read2d"),
            ("popcount", "popcount"),
        ]:
            library = build_native(root, emitter, tmp, example, name)
            fn = getattr(library, name)
            fn.restype = c.c_uint32
            if example in ("sysLookup", "sysLookup32"):
                word = c.c_uint32
                index = word if example.endswith("32") else c.c_uint64
                fn.argtypes = [c.POINTER(word)] * 2 + [index] * 3 + [word]
                entries = [0, 3, 4096, 4097, 4098, 4099, 0xFFFFF003, 2**32 - 1]
                for values in ([], entries):
                    table = (word * len(values))(*values)
                    for page in [*range(len(entries) + 1), 2**20 - 1]:
                        for offset in (0, 1, 255, 4095):
                            addr = 4096 * page + offset
                            entry = values[page] if page < len(values) else 0
                            frame = entry & 0xFFFFF000
                            expected = frame | offset if entry & 3 == 3 and frame else 0
                            check(fn(table, table, 0, len(values), 1, addr), expected)
                    check(list(table), values)
            elif example in ("read", "guarded"):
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
            elif example in ("sysIncrement", "sysIncrement32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32]
                for old, n, result, updated in increments:
                    a = (c.c_uint32 * 2)(old, 0xDEADBEEF)
                    check((result, updated), (old, (old + n) % 2**32))
                    check(fn(a, a, 0, 1, 1, n), result)
                    check(list(a), [updated, 0xDEADBEEF])
            elif example in ("sysWindow", "sysWindow32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 2
                for size, i, delta, result, stored in updates:
                    initial = [(j * 0x80000001) % 2**32 for j in range(size)] + [0xDEADBEEF]
                    words = (c.c_uint32 * len(initial))(*initial)
                    expected = initial.copy()
                    expected[i + 1] = (expected[i + 1] + delta) % 2**32
                    check((result, stored), (expected[i + 1], expected[i + 1]))
                    check(fn(words, words, 0, size, 1, i, delta), result)
                    check(list(words), expected)
            elif example in ("sysWindowSum", "sysWindowSum32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 2
                for size in (0, 1, 2, 3, 8, 33, 257):
                    initial = [(i * 0x80000001) % 2**32 for i in range(size)] + [0xDEADBEEF]
                    words = (c.c_uint32 * len(initial))(*initial)
                    for start in range(size + 1):
                        for end in range(start, size + 1):
                            check(fn(words, words, 0, size, 1, start, end - start),
                                  sum(initial[start:end]) % 2**32)
                    check(list(words), initial)
            elif example in ("sysVec", "sysVec32", "sysList", "sysList32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3
                cleanup = library.check_arena if example.startswith("sysList") else library.check_allocations
                cleanup.argtypes = [c.c_uint32]
                for size in sorted({0, 1, 2, *(2**k + d for k in range(1, 17) for d in (-1, 0, 1))}):
                    words = [(0xFFFFFFFF - i * 2654435761) % 2**32 for i in range(size)]
                    a = (c.c_uint32 * (size + 1))(*words, 0xDEADBEEF)
                    expected = 0
                    for word in words:
                        expected = (expected * 31 + word) % 2**32
                    check(fn(a, a, 0, size, 1), expected)
                    check(list(a), words + [0xDEADBEEF])
                    check(cleanup(size), 1)
            elif example in ("sysPool", "sysPool32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3
                for n in range(1, 7):
                    for order in permutations(range(1, 4 * n, 4)):
                        initial = list_layout(order)
                        arena = (c.c_uint32 * len(initial))(*initial)
                        for _ in range(3):
                            check(fn(arena, arena, 0, len(initial), 1), initial[order[0]])
                            check(list(arena), initial)
            elif example in ("sysListReverse", "sysListReverse32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32]
                fn.restype = None
                check_list_reverse(fn)
            elif example.startswith("sysStored"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 3
                words = (0, 1, 2, 65536, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF)
                for offset in range(9):
                    for key in words:
                        for value in words:
                            expected = [0xBADF00D] * 13
                            a = (c.c_uint32 * 13)(*expected)
                            expected[offset:offset+4] = [key, int(key < value), int(value != 0), value]
                            check(fn(a, a, 0, 12, 1, offset, key, value), (key + value) % 2**32)
                            check(list(a), expected)
            elif example.startswith("sysByte"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 2
                order = "little" if "LE" in example else "big"
                for size in (1, 3, 17, 65):
                    words = [((i + 1) * 2654435761) % 2**32 for i in range(size)]
                    a = (c.c_uint32 * (size + 1))(*words, 0xDEADBEEF)
                    expected = bytearray().join(x.to_bytes(4, order) for x in words)
                    for value in (0, 1, 255, 256, 0xDEADBEEF, 0xFFFFFFFF):
                        for i in range(4 * size):
                            check(fn(a, a, 0, size, 1, i, value), expected[i])
                            expected[i] = value & 255
                            check(b"".join(x.to_bytes(4, order) for x in a[:-1]), expected)
                            check(a[-1], 0xDEADBEEF)
            elif example.startswith("sysMatrix"):
                check_matrix(fn, example)
            elif example.startswith(("sysSeparate", "sysFused")):
                fn.argtypes = [c.c_uint32]
                for n in [*range(65), 257, 1024, 65535, 65536, 100003]:
                    a = n * (n - 1) // 2
                    b = (n - 1) * n * (2 * n - 1) // 6
                    check(fn(n), (a * 31 + b) % 2**32)
            elif example.startswith("sysScratch"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 2
                for size in (1, 2, 5, 32, 129):
                    expected = [0xDEADBEEF] * (size + 1)
                    a = (c.c_uint32 * (size + 1))(*expected)
                    for i in range(size):
                        x = (i * 2654435761) % 2**32
                        expected[i] = x
                        check(fn(a, a, 0, size, 1, i, x), x)
                        check(list(a), expected)
            elif example.startswith(("sysBaseline", "sysOptimized")):
                fn.argtypes = [c.c_uint32, c.c_uint32]
                words = (0, 1, 2, 33, 65535, 65536, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF)
                for x in words:
                    for y in words:
                        check(fn(x, y), (2 * x * y + 33) % 2**32)
            elif example in ("sysForeign", "sysForeign32"):
                fn.argtypes = [c.c_uint32, c.c_uint32]
                for x in (0, 1, 2, 19, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
                    for y in (0, 1, 2, 13, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
                        expected = 0 if not y else (x % y * 31 + (x + 1) % 2**32 % y) % 2**32
                        check(fn(x, y), expected)
            elif example in ("sysTable", "sysTable32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3
                expected = [((i * 2654435761 << 5) + 7) % 2**32 for i in range(257)]
                for fill in (0, 1, 0xDEADBEEF, 0xFFFFFFFF):
                    a = (c.c_uint32 * 258)(*([fill] * 258))
                    check(fn(a, a, 0, 257, 1), expected[-1])
                    check(list(a), expected + [fill])
            elif example in ("sysMean", "sysMean32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32]
                for size in [*range(65), 257, 4097]:
                    values = [(i * 2654435761) % 2**32 for i in range(size)]
                    a = (c.c_uint32 * (size + 1))(*values, 0xDEADBEEF)
                    for limit in (0, 1, 13, 0x80000000, 0xFFFFFFFF):
                        kept = [x for x in values if x < limit]
                        expected = (sum(kept) % 2**32) // len(kept) if kept else 0
                        check(fn(a, a, 0, size, 1, limit), expected)
                    check(list(a), values + [0xDEADBEEF])
            elif example in ("sysArena", "sysArena32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 3
                check_scratch(fn)
            elif example in ("sysBox", "sysBox32"):
                fn.argtypes = [c.c_uint32, c.c_uint32]
                cleanup = library.check_arena
                cleanup.argtypes = [c.c_uint32]
                for x in (0, 1, 2, 0x80000000, 0xFFFFFFFF):
                    for y in (0, 1, 2, 0x80000000, 0xFFFFFFFF):
                        check(fn(x, y), (31 * x + y) % 2**32)
                        check(cleanup(0), 1)  # One four-byte allocation, then one free.
            elif example in ("sysHash", "sysHash32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 4
                check_hash(fn)
            elif example in ("sysHandle", "sysHandle32"):
                fn.argtypes = [c.c_uint32] * 4
                cleanup = library.check_allocations
                cleanup.argtypes = [c.c_uint32]
                for x in (0, 17, 0x80000000, 0xFFFFFFFF):
                    for y in (0, 19, 0x7FFFFFFF, 0xFFFFFFFF):
                        for i in (0, 1, 2, 3, 0xFFFFFFFF):
                            for default in (0, 23, 0xFFFFFFFF):
                                check(fn(x, y, i, default), [x, y][i] if i < 2 else default)
                                check(cleanup(2), 1)
            elif example in ("sysSpan", "sysSpan32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32]
                cases = [[], [0], [0xFFFFFFFF], [0, 0xFFFFFFFF], [9, 3, 18, 3], [4] * 20]
                cases += [[(i * 2654435761 + 37) % 2**32 for i in range(n)] for n in range(2, 129)]
                for values in cases:
                    initial = values + [0xDEADBEEF]
                    a = (c.c_uint32 * len(initial))(*initial)
                    for default in (0, 7, 0xFFFFFFFF):
                        expected = max(values) - min(values) if values else default
                        check(fn(a, a, 0, len(values), 1, default), expected)
                    check(list(a), initial)
            elif example in ("sysParity", "sysParity32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 2
                fn.restype = None
                for size in (*range(34), 255, 256, 257, 4095, 4096):
                    initial = [(i * 0x80000001) % 2**32 for i in range(size)]
                    for even, odd in ((0, 1), (1, 0), (3, 11), (2**32 - 1, 2**31)):
                        a = (c.c_uint32 * (size + 1))(*initial, 0xDEADBEEF)
                        expected = [(x + (odd if i % 2 else even)) % 2**32
                                    for i, x in enumerate(initial)]
                        fn(a, a, 0, size, 1, even, odd)
                        check(list(a), expected + [0xDEADBEEF])
            elif example in ("sysSearch", "sysSearch32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32]
                check_search(fn)
            elif example in ("sysExchange", "sysExchange32"):
                index = c.c_uint32 if example.endswith("32") else c.c_uint64
                fn.argtypes = descriptor[:2] + [index] * 3 + [c.c_uint32] * 2
                for size in (0, 1, 2, 7, 257):
                    initial = [i * 3571 for i in range(size)] + [0xDEADBEEF]
                    for i in [*range(size + 1), 2**31, 2**32 - 1]:
                        a = (c.c_uint32 * len(initial))(*initial)
                        expected = initial.copy()
                        if i < size:
                            expected[i] = 0xCAFEF00D
                        check(fn(a, a, 0, size, 1, i, 0xCAFEF00D), initial[i] if i < size else 0)
                        check(list(a), expected)
            elif example == "sysTwice":
                fn.argtypes = descriptor + [c.c_uint32]
                for old, n, _, mid in increments:
                    a = (c.c_uint32 * 2)(old, 0xDEADBEEF)
                    check(fn(a, a, 0, 1, 1, n), mid)
                    check(list(a), [(old + 2 * n) % 2**32, 0xDEADBEEF])
            elif example == "sysSquare":
                fn.argtypes = [c.c_uint32]
                for x in (0, 1, 42, 65535, 65536, 2**31 + 1, 2**32 - 1):
                    check(fn(x), (x * x) % 2**32)
            elif example == "sysBounded":
                fn.argtypes = [c.c_uint32] * 3
                words = (0, 1, 2, 7, 2**31, 2**32 - 1)
                for x in words:
                    for y in words:
                        for limit in words:
                            check(fn(x, y, limit), min(x // y if y else 0, limit))
            elif example in ("quotient", "sysDivide"):
                fn.argtypes = [c.c_uint32, c.c_uint32]
                for x, y in [(9, 2), (0, 1), (2**32 - 1, 3)]:
                    check(fn(x, y), x // y)
            elif example == "roundTrip":
                fn.argtypes = [c.c_uint32]
                for x in (0, 1, 42, 2**31, 2**32 - 1):
                    check(fn(x), x)
            elif example in ("sum", "sum32", "sysSum", "sysSum32"):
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


def list_layout(order):
    words = [0xABADCAFE] * (4 * len(order) + 3)
    words[0] = order[0] if order else 0
    for addr, link in zip(order, order[1:] + (0,)):
        words[addr] = (addr * 2654435761) % 2**32
        words[addr + 1] = link
    return words


def check_list_reverse(fn):
    # Scatter nodes among unused slots. Exercise all physical orderings
    # through six nodes and compare every word after both reversals.
    for n in range(7):
        for order in permutations(range(1, 4 * n, 4)):
            initial = list_layout(order)
            arena = (c.c_uint32 * len(initial))(*initial)
            for target in (list_layout(order[::-1]), initial):
                fn(arena, arena, 0, len(initial), 1, n)
                check(list(arena), target)


def check_search(fn):
    """All ordered multisets up to length six and larger power-of-two boundaries."""
    words = (0, 1, 3, 2**31 - 1, 2**31, 2**32 - 1)
    keys = (*words, 2, 4, 2**32 - 2)

    def run(xs, probes):
        a = (c.c_uint32 * (len(xs) + 1))(*xs, 0xDEADBEEF)
        before = bytes(a)
        for key in probes:
            i = bisect_left(xs, key)
            expected = i if i < len(xs) and xs[i] == key else len(xs)
            check(fn(a, a, 0, len(xs), 1, key), expected)
            check(bytes(a), before)

    for size in range(7):
        for xs in combinations_with_replacement(words, size):
            run(xs, keys)
    for size in (31, 32, 33, 255, 256, 257, 65535, 65536, 65537):
        xs = [2 * i for i in range(size)]
        run(xs, (*keys, xs[-1], xs[-1] - 1, xs[-1] + 1, xs[size // 2]))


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


def check_scratch(fn):
    mask = 2**32 - 1
    for size in (2, 3, 4, 5, 7, 16, 33, 256, 4097):
        requests = sorted({0, 1, 2, max(0, size - 3), size - 2, size - 1, 2**31, mask})
        for n in requests:
            for m in requests:
                for x in (0, 23, mask - 1, mask):
                    initial = [0xFEEDFACE] * (size + 1)
                    arena = (c.c_uint32 * len(initial))(*initial)
                    expected = initial.copy()
                    expected[:2] = [1, x]
                    total = x
                    for count, value, weight in [(n, x + 1, 3), (m, x + 2, 1)]:
                        if 0 < count <= size - 2:
                            expected[count + 1] = value & mask
                            total += weight * value
                    check(fn(arena, arena, 0, size, 1, n, m, x), total & mask)
                    check(list(arena), expected)


def check_hash(fn):
    # A dictionary is the reference map. Insertion order also models
    # compaction of slot two after deleting the first key.
    mask = 2**32 - 1
    for n in (1, 2, 3, 5, 16, 31, 64, 257):
        words = (c.c_uint32 * (5 * n + 2))(*([0xDEADBEEF] * (5 * n + 2)))
        rows = [{} for _ in range(n)]

        def index(k):
            return ((k * 2654435761) & mask) % n

        def run(op, k, arg):
            got = fn(words, words, 0, 5 * n, 1, n, op, k, arg)
            row = rows[index(k)]
            if op == 0:
                for bucket in rows:
                    bucket.clear()
                expected = 0
                check(list(words)[:-2], [0] * (5 * n))
            elif op == 1:
                expected = int(k in row or len(row) < 2)
                if expected:
                    row[k] = arg
            elif op == 2:
                row.pop(k, None)
                expected = 0
            else:
                expected = row.get(k, arg)
            check(got, expected)
            base = 5 * index(k)
            image = [len(row)] + [x for pair in row.items() for x in pair]
            check(words[base:base + 5], image + [0] * (5 - len(image)))
            check(words[-2:], [0xDEADBEEF] * 2)

        run(0, 0, 0)
        groups = [[] for _ in range(n)]
        for k in [0, mask, 2**31, *range(1, 32 * n)]:
            if len(groups[index(k)]) < 3:
                groups[index(k)].append(k)
        for a, b, d in groups:
            for key, value in [(a, 0), (b, mask), (d, 99), (b, 0), (a, mask)]:
                run(1, key, value)
                for query in (a, b, d):
                    for fallback in (0, mask):
                        run(3, query, fallback)
        for a, b, d in reversed(groups):
            run(2, d, 0)
            run(2, a, 0)
            run(3, b, mask)
            run(1, d, 2**31)
            run(2, d, 0)
            run(2, b, 0)
            run(2, b, 0)
            run(1, a, 5)
        run(0, 0, 0)


def check(actual, expected):
    if actual != expected:
        raise AssertionError(f"Expected {expected}, got {actual}")


if __name__ == "__main__":
    main()
