"""Test the final Darwin recipes with explicit bootstrap prerequisites."""
import argparse
import ast
import functools
import hashlib
import json
import os
from pathlib import Path
import subprocess

from check import check_bytes, check_stage1, evaluate, reference_closure, report_coverage
from compare import LEAN, stage1_targets


def producer(path):
    """Read the two identity-bearing lists from a local static Derive ATerm."""
    try:
        raw = Path(path).read_bytes()
    except FileNotFoundError:
        raise SystemExit(f"missing local reference {path}")
    if not raw.startswith(b"Derive("):
        raise SystemExit(f"unsupported external producer {path}")
    outputs, deps, tail = raw[7:].split(b"],[", 2)
    return (ast.literal_eval(outputs.decode() + "]"),
            ast.literal_eval("[" + deps.decode() + "]"), outputs, tail)


@functools.cache
def recursive_hash(path):
    """Nix hashDerivationModulo for the external inputs only. Preserve all other bytes."""
    outputs, deps, head, tail = producer(path)
    if len(outputs) == 1 and outputs[0][2]:
        name, dest, algorithm, digest = outputs[0]
        payload = f"fixed:{name}:{algorithm}:{digest}:{dest}".encode()
    else:
        inputs = {}
        for drv, names in deps:
            inputs.setdefault(recursive_hash(drv), set()).update(names)
        pairs = [f'("{h}",{json.dumps(sorted(names), separators=(",", ":"))})'
                 for h, names in sorted(inputs.items())]
        payload = b"Derive(" + head + b"],[" + ",".join(pairs).encode() + b"],[" + tail
    return hashlib.sha256(payload).hexdigest()


def prerequisites(source, env):
    names = subprocess.check_output([LEAN, "--stdenv-inputs"], text=True).splitlines()
    # The final assertion stage repeats the final environment. Walk to stage 3
    # without asking for the final drvPath or any of its recipe fields.
    roots = evaluate(f"""
      let pkgs = import {source} {{ system = "aarch64-darwin"; config = {{}}; overlays = []; }};
          previous = p: p.stdenv.__bootPackages;
          s3 = previous (previous (previous pkgs));
          s2 = previous s3;
          x = previous s2;
          s1 = previous x;
          minimal1 = s1.apple-sdk.override {{ enableBootstrap = true; }};
          minimal2 = s2.apple-sdk.override {{ enableBootstrap = true; }};
      in assert s3.stdenv.name == "bootstrap-stage3-stdenv-darwin";
         map (x: x.drvPath) [ {' '.join(names)} ]
    """, env)
    rows = []
    for name, path in zip(names, roots, strict=True):
        outputs = [f"{k}={dest}" for k, dest, _, _ in producer(path)[0]]
        rows.append("\t".join([name, path, recursive_hash(path), *outputs]))
    return roots, "\n".join(rows) + "\n"


def run(source, env):
    external, stdin = prerequisites(source, env)
    lines = subprocess.check_output([LEAN, source, "--stdenv", "--trace"],
                                    input=stdin, env=dict(env, PATH=""), text=True).splitlines()
    actual = lines.pop()
    root = evaluate(f'(import {source} {{system="aarch64-darwin"; config={{}}; overlays=[];}}).stdenv.drvPath', env)
    return actual, root, external, lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", help="existing pinned Nixpkgs tree")
    parser.add_argument("--coverage", action="store_true",
                        help="also verify stage 1 and measure combined coverage of the six release jobs")
    args = parser.parse_args()
    env = dict(os.environ, NIX_REMOTE="dummy://", NIX_PATH="")
    source = args.source or subprocess.check_output([LEAN, "--source"], text=True).strip()
    actual, root, external, lines = run(source, env)
    if actual != root:
        raise SystemExit(f"final stdenv mismatch\nNix  {root}\nLean {actual}")
    print(root)
    generated = check_bytes([root], lines, set(external))
    missing = reference_closure([root]) - generated
    print(f"{len(external)} external prerequisites, {len(missing)} derivations outside the Lean plan")
    if args.coverage:
        closed = check_stage1(source, env, stage1_targets(), True)
        report_coverage(source, env, closed | generated)


if __name__ == "__main__":
    main()
