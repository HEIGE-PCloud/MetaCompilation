"""Offline specialization of the pinned Darwin package functions.

Observe the inputs to builtins.derivation, abstract the concrete store paths
back into parameters, then factor common arguments out of each recipe family.
No reference .drv files or realized outputs are read.
"""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent


def evaluate(source):
    env = dict(os.environ, NIX_REMOTE="dummy://", NIX_PATH="")
    result = subprocess.run([
        "nix-instantiate", "--eval", "--strict", "--json", "-vvv",
        "--option", "allow-import-from-derivation", "false",
        str(HERE / "specialize.nix"), "--argstr", "source", str(source)
    ], env=env, text=True, capture_output=True)
    if result.returncode:
        raise SystemExit(result.stderr[-2000:])
    records, files, texts = {}, {}, {}
    for line in result.stderr.splitlines():
        # Nix 2.35 reports the original file for each path literal here.
        if match := re.match(r"hashed '([^']+)' to '([^']+)'", line):
            path, dest = match.groups()
            files[dest] = str(Path(path).relative_to(source))
        elif line.startswith("trace: mc-text "):
            t = json.loads(line.removeprefix("trace: mc-text "))
            texts[t["path"]] = t
        elif line.startswith("trace: mc-drv "):
            r = json.loads(line.removeprefix("trace: mc-drv "))
            records[r["drv"]] = r
    return json.loads(result.stdout), records, files, texts


def closure(records, roots):
    pending, seen = list(roots), set()
    while pending:
        p = pending.pop()
        if p not in seen:
            seen.add(p)
            pending.extend(d for d, c in records[p]["context"].items() if "outputs" in c)
    return seen


def labels(info, records, base, stage1):
    names = {v: k for k, v in info["roots"].items()}
    used = set(names.values())
    for p, r in records.items():
        name = r["attrs"]["name"]
        if p in names:
            continue
        if p in base or p in stage1:
            # Both stages can produce e.g. die-hook. The first Perl is
            # private to libxcrypt, only the full variant escapes stage 1.
            if name.startswith("perl-") and not r["sri"] and not r["attrs"].get("propagatedBuildInputs"):
                name += "-minimal"
            name = ("boot/" if p in base else "stage1/") + name
        elif name == "source":
            a = r["attrs"]
            name = "source/" + (a.get("repo") or a.get("pname") or "archive")
        stem = name
        n = 1
        while name in used:
            n += 1
            name = f"{stem}~{n}"
        names[p] = name
        used.add(name)
    return names


@dataclass
class References:
    store: str
    names: dict
    files: dict
    texts: dict
    paths: dict
    producers: dict


def abstract(record, records, refs):
    # A fixed output may have multiple producers. Resolve it within the
    # *consumer's* context. Never infer an input edge from a path alone.
    inputs = {}

    def add(path, key):
        if path in inputs and key != inputs[path]:
            raise ValueError(f"ambiguous input {path}")
        inputs[path] = key

    for p, ctx in record["context"].items():
        if ctx.get("path"):
            add(p, "text:" + refs.texts[p]["name"] if p in refs.texts else "file:" + refs.files[p])
        else:
            for output in ctx["outputs"]:
                add(records[p]["paths"][output], refs.names[p] + ("" if output == "out" else ":" + output))

    used = set()
    pattern = re.compile(re.escape(refs.store.rstrip("/")) + r"/[a-z0-9]{32}-")

    def string(s):
        if "@{" in s:
            raise ValueError("reserved interpolation marker in source")
        # Use the complete known path so suffixes like .dev and /bin survive.
        def replace(m):
            path = refs.paths[m.group()]
            if not s.startswith(path, m.start()):
                raise ValueError(f"unexpected path spelling at {s[m.start():m.end()+60]}")
            if path in inputs:
                used.add(path)
                key = inputs[path]
            else:
                # unsafeDiscardStringContext in outputChecks
                [(p, output)] = refs.producers[path]
                if output != "out":
                    raise ValueError("unexpected context-free sibling")
                key = "literal:" + refs.names[p]
            return "@{" + key + "}"

        pieces, pos = [], 0
        for m in pattern.finditer(s):
            pieces.extend([s[pos:m.start()], replace(m)])
            pos = m.start() + len(refs.paths[m.group()])
        pieces.append(s[pos:])
        return "".join(pieces).replace(refs.store, "@{store}")

    def walk(v):
        if isinstance(v, str):
            return string(v)
        if isinstance(v, list):
            return [walk(x) for x in v]
        if isinstance(v, dict):
            return {k: walk(x) for k, x in v.items()}
        return v

    attrs = walk(record["attrs"])
    if used != inputs.keys():
        raise ValueError(f"lost string context in {attrs['name']}: {inputs.keys() - used}")
    attrs.pop("__ignoreNulls", None)
    # Legacy fetchers use hex or nix32 in the environment. Keep that
    # spelling while supplying a canonical digest to the Lean type checker.
    if record["sri"] and record["sri"] != attrs["outputHash"]:
        attrs["$sri"] = record["sri"]
    return attrs


def family(a):
    if "outputHash" in a:
        return "fetch" if "urls" in a else "fixed"
    if "__structuredAttrs" not in a:
        return "environment"
    return "structured" if a["__structuredAttrs"] else "legacy"


def factor(rows):
    # Default a field only when every member has it. Explicit overrides
    # preserve false, empty lists, and the difference from absence.
    common = set.intersection(*(set(row) for row in rows))
    defaults = {}
    for k in sorted(common):
        values = Counter(json.dumps(row[k]) for row in rows)
        value, freq = values.most_common(1)[0]
        if freq * 2 > len(rows):
            defaults[k] = json.loads(value)
            for row in rows:
                if json.dumps(row[k]) == value:
                    del row[k]
    return defaults


def specialize(info, records, files, texts):
    base = closure(records, [info["stage0"]])
    stage1 = closure(records, info["stage1"]) - base
    active = closure(records, info["roots"].values())
    if not (base | stage1) <= active or (len(base), len(stage1), len(active)) != (27, 60, 1439):
        raise ValueError("unexpected pinned bootstrap or core closure")
    if info["store"] == "/":
        raise ValueError("specialize in a non-root store so store literals are distinguishable")
    names = labels(info, records, base, stage1)
    producers = defaultdict(list)
    for p, r in records.items():
        for output, path in r["paths"].items():
            producers[path].append((p, output))
    paths = {}
    for path in producers.keys() | files.keys() | texts.keys():
        # A store basename starts with a 32-character digest and a dash.
        prefix = str(Path(path).parent / Path(path).name[:33])
        if paths.setdefault(prefix, path) != path:
            raise ValueError(f"ambiguous path prefix {prefix}")
    refs = References(info["store"], names, files, texts, paths, producers)
    [(shell, output)] = producers[info["shell"].removesuffix("/bin/bash")]
    if output != "out":
        raise ValueError("expected the primary shell output")
    families = defaultdict(dict)
    remaining = active - base - stage1
    for p, r in records.items():
        if p in remaining:
            attrs = abstract(r, records, refs)
            families[family(attrs)][names[p]] = attrs
    defaults = {kind: factor(list(rows.values())) for kind, rows in families.items()}
    text_map = {v["name"]: v["text"] for v in texts.values()}
    if len(text_map) != len(texts):
        raise ValueError("duplicate text source names")
    return {"shell": names[shell], "texts": text_map, "defaults": defaults, "families": families}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="pinned Nixpkgs source tree")
    parser.add_argument("--check", action="store_true", help="verify the committed specialization")
    args = parser.parse_args()
    data = specialize(*evaluate(args.source.resolve()))
    text = json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2) + "\n"
    if re.search(r"/[0123456789abcdfghijklmnpqrsvwxyz]{32}-", text):
        raise ValueError("concrete store paths survived specialization")
    target = HERE / "recipes.json"
    if args.check:
        if text != target.read_text():
            raise SystemExit("specialization is stale")
    else:
        target.write_text(text)
    print({kind: len(rows) for kind, rows in data["families"].items()})


if __name__ == "__main__":
    main()
