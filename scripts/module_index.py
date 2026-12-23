#!/usr/bin/env python3
"""Generate doc/module-index.md: every module in dependency order with the
title or first sentence of its module docstring.

Usage: python3 scripts/module_index.py [--check]
With --check, exit 1 if the committed index is stale instead of writing it.
"""

import argparse
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import module_graph  # noqa: E402

ROOT = module_graph.ROOT
OUT = ROOT / "doc" / "module-index.md"
DOC = re.compile(r"/-!(.*?)-/", re.S)


def summary(src):
    match = DOC.search(src)
    if not match:
        return ""
    text = match.group(1).strip()
    heading = re.match(r"#+\s*(.+)", text)
    if heading:
        return heading.group(1).strip()
    first = re.split(r"(?<=[.!?])\s", " ".join(text.split()), maxsplit=1)[0]
    return first


def render():
    mods = module_graph.load()
    anc = module_graph.ancestors(mods)
    depth = {}
    for m in sorted(mods, key=lambda m: len(anc[m])):
        depth[m] = 1 + max((depth[i] for i in mods[m]["imports"] if i in depth), default=0)
    dependents = {m: 0 for m in mods}
    for a in anc.values():
        for x in a:
            dependents[x] += 1
    lines = [
        "# Module index",
        "",
        "Generated on demand by `python3 scripts/module_index.py` (untracked).",
        "Modules are listed in dependency order: depth is the longest import",
        "chain below a module, and dependents counts transitive importers.",
        "",
        "| Depth | Module | Dependents | Summary |",
        "| ---: | --- | ---: | --- |",
    ]
    for m in sorted(mods, key=lambda m: (depth[m], m)):
        path = mods[m]["path"].relative_to(ROOT).as_posix()
        text = summary(mods[m]["path"].read_text()).replace("|", "\\|")
        lines.append(f"| {depth[m]} | [`{m}`](../{path}) | {dependents[m]} | {text} |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = render()
    if args.check:
        if not OUT.exists() or OUT.read_text() != text:
            print(f"{OUT.relative_to(ROOT)} is stale; run python3 scripts/module_index.py")
            sys.exit(1)
        return
    OUT.write_text(text)
    print(f"wrote {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
