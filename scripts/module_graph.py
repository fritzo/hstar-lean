#!/usr/bin/env python3
"""Summarize the Hstar import graph: depth, critical path, rebuild blast
radius, and direct imports already implied by other direct imports.

Usage: python3 scripts/module_graph.py [--redundant] [--top N]
"""

import argparse
import collections
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
IMPORT = re.compile(r"^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(\S+)", re.M)


def load(lib="Hstar"):
    mods = {}
    for path in sorted((ROOT / lib).rglob("*.lean")):
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        src = path.read_text()
        mods[name] = {
            "path": path,
            "imports": [i for i in IMPORT.findall(src) if i.startswith(lib + ".")],
            "lines": src.count("\n"),
        }
    return mods


def ancestors(mods):
    memo = {}

    def go(m):
        if m not in memo:
            memo[m] = set()
            acc = set()
            for i in mods[m]["imports"]:
                if i in mods:
                    acc.add(i)
                    acc |= go(i)
            memo[m] = acc
        return memo[m]

    for m in mods:
        go(m)
    return memo


def critical_path(mods):
    memo = {}

    def go(m):
        if m not in memo:
            best = max((go(i) for i in mods[m]["imports"] if i in mods),
                       key=lambda t: t[0], default=(0, []))
            memo[m] = (best[0] + mods[m]["lines"], best[1] + [m])
        return memo[m]

    return max((go(m) for m in mods), key=lambda t: t[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--redundant", action="store_true",
                        help="list direct imports implied by another direct import")
    parser.add_argument("--top", type=int, default=10)
    args = parser.parse_args()

    mods = load()
    anc = ancestors(mods)
    depth = {}
    for m in sorted(mods, key=lambda m: len(anc[m])):
        depth[m] = 1 + max((depth[i] for i in mods[m]["imports"] if i in depth), default=0)
    dependents = collections.Counter(x for a in anc.values() for x in a)

    print(f"modules: {len(mods)}  lines: {sum(v['lines'] for v in mods.values())}"
          f"  max depth: {max(depth.values())}")
    lines, path = critical_path(mods)
    print(f"critical path: {len(path)} modules, {lines} lines")
    print("  " + " -> ".join(m.split(".")[-1] for m in path))
    print(f"largest rebuild blast radius (top {args.top}):")
    for m, c in dependents.most_common(args.top):
        print(f"  {c:4d}  {m}")

    redundant = [(m, i) for m, v in mods.items() for i in v["imports"]
                 if any(i in anc[j] for j in v["imports"] if j != i and j in mods)]
    print(f"redundant direct imports: {len(redundant)}")
    if args.redundant:
        for m, i in redundant:
            print(f"  {m}: {i}")


if __name__ == "__main__":
    main()
