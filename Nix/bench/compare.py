"""Fresh-process, read-only evaluation of the Darwin bootstrap.

Run through run.sh so executable paths and the workload come from Nix.
"""
import argparse
import json
import os
import platform
import random
import re
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

LEAN = ".lake/build/bin/bootstrapBench"
HERE = Path(__file__).resolve().parent


def stage1_targets():
    return subprocess.check_output([LEAN, "--stage1-targets"], text=True).splitlines()


def expression(source, packages, stdenv=False):
    template = "stage1.nix" if packages else "stdenv.nix" if stdenv else "bootstrap.nix"
    expr = (HERE / template).read_text().replace("<nixpkgs>", source)
    if any(not re.fullmatch(r"[a-zA-Z0-9_+-]+", name) for name in packages):
        raise ValueError("expected simple stage-1 attribute names")
    names = " ".join(map(json.dumps, packages))
    return f"({expr}) [ {names} ]" if packages else expr


def specialized_command(source, packages, stdenv=False):
    roots = ["stage1." + name for name in packages]
    if not roots:
        roots = ["stage4.stdenv" if stdenv else "stage0.bootstrap-stage1-stdenv-darwin"]
    return [".lake/build/bin/specialized", source, *roots]


def commands(tools, source, workload, packages, stdenv):
    # Brix requires a literal path in pure mode. Give everyone the same file.
    workload.write_text(expression(source, packages, stdenv))
    lean_args = ["--stdenv"] if stdenv else []
    if packages:
        lean_args = ["--packages", *packages]
    return evaluator_commands(tools, source, workload, [LEAN, source, *lean_args])


def evaluator_commands(tools, source, workload, lean):
    file = str(workload)
    cases = {
        "Nix": [tools["nix"], "--eval", "--strict", file],
        "Lix": [tools["lix"], "--eval", "--strict", file],
        "Brix": [tools["brix"], "eval", "--no-compiled-inputs", "-I", f"nixpkgs={source}", "--file", file],
        "Lean": lean,
    }
    for workers in ("1", "4"):
        cases["iets w" + workers] = [
            tools["iets"], "eval", "--impure", "--strict", "--no-cache",
            "--workers", workers, file,
        ]
        cases["fix w" + workers] = [
            tools["fix"], "eval", "--strict", "--no-progress", "--no-compile-cache",
            # fix has no dummy store. Its eval mode defaults to read-only.
            "--store", "unix:///nonexistent", "--option", "pure-eval", "false",
            "--workers", workers, file,
        ]
    return cases


def measure(argv, env, timeout=None):
    # wait4 gives per-child CPU and maximum RSS (bytes on macOS). Redirect
    # output before starting the timer, then decode and verify after stopping it.
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        actions = [(os.POSIX_SPAWN_DUP2, stdout.fileno(), 1),
                   (os.POSIX_SPAWN_DUP2, stderr.fileno(), 2)]
        start = time.perf_counter_ns()
        pid = os.posix_spawn(argv[0], argv, env, file_actions=actions)
        if timeout is not None:
            def stop():
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            timer = threading.Timer(timeout, stop)
            timer.start()
        try:
            _, status, usage = os.wait4(pid, 0)
        finally:
            if timeout is not None:
                timer.cancel()
        wall_ms = (time.perf_counter_ns() - start) / 1e6
        stdout.seek(0)
        stderr.seek(0)
        value = stdout.read().decode().strip()
        if status:
            code = os.waitstatus_to_exitcode(status)
            if timeout and code == -signal.SIGKILL and wall_ms >= timeout * 1000:
                raise TimeoutError(f"exceeded {timeout}s")
            detail = stderr.read().decode(errors="replace")
            raise RuntimeError(f"{argv[0]} exited {code}\n{detail}")
        if value.startswith('"'):
            value = json.loads(value)
        return value, {
            "wall_ms": wall_ms,
            "cpu_ms": (usage.ru_utime + usage.ru_stime) * 1000,
            "peak_mib": usage.ru_maxrss / 2**20,
        }


def compare(cases, env, runs, warmups, packages, stdenv):
    reference, _ = measure(cases["Nix"], env)
    paths = reference.split(",")
    if packages:
        if len(paths) != len(packages) or not all(p.endswith(".drv") for p in paths):
            raise RuntimeError(f"unexpected Nix result {reference!r}")
    else:
        name = "stdenv-darwin" if stdenv else "bootstrap-stage1-stdenv-darwin"
        if not re.fullmatch(r"[0-9a-z]{32}-" + name + r"\.drv", Path(reference).name):
            raise RuntimeError(f"unexpected Nix result {reference!r}")
    print("Targets", ", ".join(packages) if packages else reference, flush=True)
    samples = {label: [] for label in cases}
    rng = random.Random(42)
    for i in range(-warmups, runs):
        order = list(cases)
        rng.shuffle(order)
        for label in order:
            value, stats = measure(cases[label], env)
            if value != reference:
                raise RuntimeError(f"{label} returned {value!r}, expected {reference!r}")
            if i >= 0:
                samples[label].append(stats)
    return reference, samples


def report(samples):
    def median(name, key="wall_ms"):
        return statistics.median(row[key] for row in samples[name])

    print("Medians            wall ms    CPU ms   peak MiB    Nix / wall")
    for label in sorted(samples, key=median):
        wall = median(label)
        print(f"{label:17} {wall:8.2f}  {median(label, 'cpu_ms'):8.2f}  "
              f"{median(label, 'peak_mib'):9.1f}   {median('Nix') / wall:9.2f}x")


def main():
    tools, source = json.loads(sys.argv[1]), sys.argv[2]
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=int, default=10)
    parser.add_argument("--warmups", type=int, default=2)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--specialized", action="store_true", help="also measure the generated Lean catalog")
    workload = parser.add_mutually_exclusive_group()
    workload.add_argument("--stdenv", action="store_true", help="final Darwin stdenv")
    workload.add_argument("--stage1", action="store_true")
    workload.add_argument("--packages", nargs="+", default=[])
    args = parser.parse_args(sys.argv[3:])
    if args.stage1:
        args.packages = stage1_targets()
    if args.runs < 1 or args.warmups < 0:
        parser.error("need at least one run and nonnegative warmups")
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, NIX_REMOTE="dummy://", NIX_PATH="", XDG_CACHE_HOME=tmp,
                   BRIX_DELEGATE_NIX="/usr/bin/false")
        cases = commands(tools, source, Path(tmp) / "bootstrap.nix", args.packages, args.stdenv)
        if args.specialized:
            cases["Lean generated"] = specialized_command(source, args.packages, args.stdenv)
        versions = {name: subprocess.check_output([path, "--version"], env=env,
                    text=True).strip().splitlines()[0] for name, path in tools.items()}
        versions["lean"] = subprocess.check_output(["lean", "--version"], text=True).strip()
        for name, version in versions.items():
            print(name, version, flush=True)
        target, samples = compare(cases, env, args.runs, args.warmups, args.packages, args.stdenv)
    report(samples)
    if args.json:
        results = dict(target=target, packages=args.packages, source=source, tools=tools, versions=versions,
                       platform=platform.platform(), warmups=args.warmups, samples=samples)
        args.json.write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
