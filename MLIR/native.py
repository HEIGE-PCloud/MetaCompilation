"""Native lowering and linkage for emitted MLIR modules."""

import ctypes as c
from pathlib import Path
import subprocess


def translate(ir, *, index32=False, vectors=False):
    # The generic LLVM conversion defaults to host-sized indices.
    lower = ["--convert-to-llvm"]
    if index32:
        lower = [
            "--convert-arith-to-llvm=index-bitwidth=32",
            "--convert-cf-to-llvm=index-bitwidth=32",
            "--finalize-memref-to-llvm=index-bitwidth=32",
            "--convert-func-to-llvm=index-bitwidth=32",
        ]
    if vectors and index32:
        lower = ["--convert-vector-to-llvm", *lower]
    if b"memref.subview" in ir:
        lower = ["--expand-strided-metadata", "--lower-affine", *lower]
    for cmd in [
        ["mlir-opt", "--convert-scf-to-cf", *lower, "--reconcile-unrealized-casts"],
        ["mlir-translate", "--mlir-to-llvmir"],
    ]:
        ir = subprocess.check_output(cmd, input=ir)
    return ir


def link(ir, tmp, name, extra=()):
    lib = Path(tmp) / f"{name}.so"
    subprocess.run(
        ["clang", "-shared", "-fPIC", "-O2", "-Wno-override-module", "-x", "ir", "-", *extra, "-o", lib],
        input=ir, check=True,
    )
    return c.CDLL(str(lib))


def check(actual, expected):
    if actual != expected:
        raise AssertionError(f"Expected {expected}, got {actual}")
