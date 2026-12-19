"""Generate the complete Darwin bootstrap in Lean and compare it with pinned Nixpkgs."""
import argparse
import os
import subprocess

from check import check_bytes, evaluate, report_coverage
from compare import LEAN


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", help="existing pinned Nixpkgs tree")
    parser.add_argument("--coverage", action="store_true",
                        help="measure overlap with the six release jobs")
    args = parser.parse_args()
    source = args.source or subprocess.check_output([LEAN, "--source"], text=True).strip()

    # Finish generation before looking up even the reference root. The Lean
    # compiler receives the source tree only, with no stdin or CLI tools.
    lines = subprocess.check_output(
        [LEAN, source, "--stdenv", "--trace"], stdin=subprocess.DEVNULL,
        env={"PATH": ""}, text=True).splitlines()
    actual = lines.pop()
    env = dict(os.environ, NIX_REMOTE="dummy://", NIX_PATH="")
    root = evaluate(f"""
      (import {source} {{ system = "aarch64-darwin"; config = {{}}; overlays = []; }}).stdenv.drvPath
    """, env)
    if actual != root:
        raise SystemExit(f"final stdenv mismatch\nNix  {root}\nLean {actual}")
    print(root)
    verified = check_bytes([root], lines)
    if args.coverage:
        report_coverage(source, env, verified)


if __name__ == "__main__":
    main()
