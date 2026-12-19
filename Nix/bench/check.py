"""Compare selected Lean packages with a read-only evaluation of pinned Nixpkgs."""
import argparse
import ast
import json
import os
import subprocess
from pathlib import Path

from compare import CORE, LEAN, STAGE1, expression


def check_bytes(roots, trace):
    # These static Darwin derivations use the Derive([...],...) ATerm subset.
    # Follow only the inputDrvs field, never path-like text in shell scripts.
    generated = {}
    for line in trace:
        path, text = json.loads(line)
        if path in generated:
            raise SystemExit(f"duplicate producer {path}")
        generated[path] = text.encode()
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
            raise SystemExit(f"reference {path} unavailable locally, omit --bytes for path comparison")
        if generated.get(path) != reference:
            raise SystemExit(f"missing or byte-different derivation {path}")
        if not reference.startswith(b"Derive("):
            raise SystemExit(f"unsupported derivation format in {path}")
        inputs = ast.literal_eval(reference[6:].decode())[1]
        pending.extend(drv for drv, _ in inputs)
    extra = generated.keys() - seen
    if extra:
        raise SystemExit(f"unexpected derivations {sorted(extra)}")
    print(f"{len(seen)} byte-identical derivations")
    return len(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", nargs="*")
    parser.add_argument("--core", action="store_true", help="select from the final Darwin set")
    parser.add_argument("--source", help="existing pinned Nixpkgs tree")
    parser.add_argument("--bytes", action="store_true", help="require local reference .drv files")
    args = parser.parse_args()
    if not args.packages:
        args.packages = CORE if args.core else STAGE1
    source = args.source or subprocess.check_output([LEAN, "--source"], text=True).strip()
    env = dict(os.environ, NIX_REMOTE="dummy://", NIX_PATH="")
    expr = expression(source, args.packages, args.core)
    reference = subprocess.check_output(
        ["nix-instantiate", "--eval", "--strict", "--json", "--expr", expr], env=env, text=True)
    roots = json.loads(reference).split(",")
    cmd = [LEAN, source, "--core" if args.core else "--packages", *args.packages]
    if args.bytes:
        cmd.append("--trace")
    lines = subprocess.check_output(cmd, env=env, text=True).splitlines()
    actual = lines.pop().split(",")
    if len(actual) != len(roots) or len(roots) != len(args.packages):
        raise SystemExit("unexpected number of root paths")
    errors = [f"{name}\n  Nix  {ref}\n  Lean {path}"
              for name, ref, path in zip(args.packages, roots, actual) if ref != path]
    if errors:
        raise SystemExit("\n".join(errors))
    print("Matching paths for", ", ".join(args.packages))
    if args.bytes:
        count = check_bytes(roots, lines)
        if args.core and set(args.packages) == set(CORE) and count != 1439:
            raise SystemExit(f"expected 1439 core derivations, got {count}")


if __name__ == "__main__":
    main()
