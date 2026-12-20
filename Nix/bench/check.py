"""Compare selected Lean packages with a read-only evaluation of pinned Nixpkgs."""
import argparse
import ast
import json
import os
import subprocess
from pathlib import Path

from compare import LEAN, expression, specialized_command, stage1_targets


def reference_closure(roots, generated=None):
    # These static Darwin derivations use the Derive([...],...) ATerm subset.
    # Follow only the inputDrvs field, never path-like text in shell scripts.
    pending = list(roots)
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        try:
            reference = Path(path).read_bytes()
        except FileNotFoundError:
            raise SystemExit(f"reference {path} unavailable locally for byte comparison")
        if generated is not None and generated.get(path) != reference:
            raise SystemExit(f"missing or byte-different derivation {path}")
        if not reference.startswith(b"Derive("):
            raise SystemExit(f"unsupported derivation format in {path}")
        inputs = ast.literal_eval(reference[6:].decode())[1]
        pending.extend(drv for drv, _ in inputs)
    return seen


def check_bytes(roots, trace):
    generated = {}
    for line in trace:
        path, text = json.loads(line)
        if path in generated:
            raise SystemExit(f"duplicate producer {path}")
        generated[path] = text.encode()
    seen = reference_closure(roots, generated)
    extra = generated.keys() - seen
    if extra:
        raise SystemExit(f"unexpected derivations {sorted(extra)}")
    print(f"{len(seen)} byte-identical derivations")
    return seen


def evaluate(expr, env):
    reference = subprocess.check_output(
        ["nix-instantiate", "--eval", "--strict", "--json", "--expr", expr], env=env, text=True)
    return json.loads(reference)


def report_coverage(source, env, verified):
    # Independent reference only. No information from this evaluation enters Lean.
    roots = evaluate(f"""
      let p = import {source} {{ system = "aarch64-darwin"; config = {{}}; overlays = []; }};
      in map (pkg: pkg.drvPath) [ p.stdenv p.git p.python3 p.nix p.go p.cargo ]
    """, env)
    stdenv = reference_closure(roots[:1])
    all_six = stdenv | reference_closure(roots[1:])
    for label, paths in [("final stdenv", stdenv), ("six release jobs", all_six)]:
        print(f"{label}: {len(paths & verified)}/{len(paths)} verified, {len(paths - verified)} remaining")


def check_stage1(source, env, packages, check_content, specialized=False):
    cmd = specialized_command(source, packages) if specialized else [LEAN, source, "--packages", *packages]
    if check_content:
        cmd.append("--trace")
    lines = subprocess.check_output(cmd, env=dict(env, PATH=""), text=True).splitlines()
    actual = lines.pop().split(",")
    roots = evaluate(expression(source, packages), env).split(",")
    if len(actual) != len(roots) or len(roots) != len(packages):
        raise SystemExit("unexpected number of root paths")
    errors = [f"{name}\n  Nix  {ref}\n  Lean {path}"
              for name, ref, path in zip(packages, roots, actual) if ref != path]
    if errors:
        raise SystemExit("\n".join(errors))
    print("Matching paths for", ", ".join(packages))
    return check_bytes(roots, lines) if check_content else set()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", nargs="*")
    parser.add_argument("--source", help="existing pinned Nixpkgs tree")
    parser.add_argument("--specialized", action="store_true", help="check the generated catalog")
    parser.add_argument("--bytes", action="store_true", help="require local reference .drv files")
    parser.add_argument("--coverage", action="store_true",
                        help="check bytes and measure overlap with the six local release closures")
    args = parser.parse_args()
    args.packages = args.packages or stage1_targets()
    source = args.source or subprocess.check_output([LEAN, "--source"], text=True).strip()
    env = dict(os.environ, NIX_REMOTE="dummy://", NIX_PATH="")
    verified = check_stage1(source, env, args.packages, args.bytes or args.coverage, args.specialized)
    if args.coverage:
        report_coverage(source, env, verified)


if __name__ == "__main__":
    main()
