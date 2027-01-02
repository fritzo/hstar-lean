"""Score prefix trees under a probabilistic context-free grammar.

The machine row of each input gives the exact expansion used in that table.
Factor after simplification so no new symbol is required by the simplifier.
"""

import argparse
import json
import math
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

WEIGHT = 0.0019


def grammar(path: Path, mode: str) -> dict[str, tuple[int, float]]:
    groups = json.loads(path.read_text())
    weights = {}
    for group, degree in (("NULLARY", 0), ("BINARY", 2)):
        for key, value in groups[group].items():
            if key in weights or not math.isfinite(value) or value <= 0:
                raise ValueError(f"Invalid production {key}")
            weights[key] = degree, value
    names = {
        "expanded": (),
        "machine": ("MACHINE",),
        "observe": ("MACHINE", "OBSERVE"),
        "hol": ("ZIFF", "ZGUARD"),
    }
    if mode == "hol" and not {"MACHINE", "HOLMODEL"} <= weights.keys():
        raise ValueError("Expected a higher-order logic grammar with MACHINE and HOLMODEL")
    for name in names[mode]:
        if name in weights:
            raise ValueError(f"Expected a base grammar without {name}")
        weights[name] = 0, WEIGHT
    total = math.fsum(w for _, w in weights.values())
    return {s: (n, math.log2(total / w)) for s, (n, w) in weights.items()}


@dataclass(frozen=True)
class Tree:
    symbol: str
    children: tuple["Tree", ...] = ()

    def __str__(self):
        return " ".join([self.symbol, *map(str, self.children)])

    def walk(self):
        yield self
        for child in self.children:
            yield from child.walk()

    def name(self, machine, mode):
        if self == machine:
            return Tree("MACHINE")
        args = tuple(t.name(machine, mode) for t in self.children)
        # C (MACHINE d) z = OBSERVE d z
        if mode == "observe" and self.symbol == "TRAN":
            op, seed = args
            if op.symbol == "APP" and op.children[0] == Tree("MACHINE"):
                return Tree(
                    "APP", (Tree("APP", (Tree("OBSERVE"), op.children[1])), seed)
                )
        return Tree(self.symbol, args)


def parse(term, costs):
    stack = []
    for symbol in reversed(term.split()):
        if symbol not in costs:
            raise ValueError(f"Unknown symbol {symbol}")
        arity, _ = costs[symbol]
        if len(stack) < arity:
            raise ValueError(f"Incomplete term at {symbol}")
        stack.append(Tree(symbol, tuple(stack.pop() for _ in range(arity))))
    if len(stack) != 1:
        raise ValueError("Expected exactly one term")
    return stack[0]


def table(path, costs, mode):
    result = {}
    for line in path.read_text().splitlines():
        label, term = line.split("\t")
        if not label or label in result:
            raise ValueError(f"Invalid label {label!r}")
        result[label] = parse(term, costs)
    if mode in ("expanded", "hol"):
        return result
    machine = result.get("machine", Tree("MACHINE"))
    if "machine" not in result and not any(
        node == machine for term in result.values() for node in term.walk()
    ):
        raise ValueError(
            "Regenerate --terms with the machine row or use --mode expanded"
        )
    return {k: t.name(machine, mode) for k, t in result.items()}


def bits(tree, costs):
    return math.fsum(costs[t.symbol][1] for t in tree.walk())


def breakdown(tables, costs, labels):
    """Root bits include all occurrences. Tree bits price one complete subtree."""
    print("sample\tprogram\tcount\troot_bits\ttree_bits\tsubterm")
    for sample, rows in tables.items():
        for label in labels:
            for t, count in Counter(rows[label].walk()).items():
                own = count * costs[t.symbol][1]
                print(
                    f"{sample}\t{label}\t{count}\t{own:.6f}\t{bits(t, costs):.6f}\t{t}"
                )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", type=Path)
    parser.add_argument("terms", type=Path)
    parser.add_argument("simplified", type=Path, nargs="?")
    parser.add_argument(
        "--mode",
        choices=["expanded", "machine", "observe", "hol"],
        default="machine",
        help="expanded keeps the supplied weights, hol adds ZIFF and ZGUARD",
    )
    parser.add_argument(
        "--breakdown",
        nargs="+",
        metavar="LABEL",
        help="itemize distinct subterms of the selected programs",
    )
    args = parser.parse_args()
    costs = grammar(args.weights, args.mode)
    rows = table(args.terms, costs, args.mode)
    tables = {"bits": rows}
    if args.simplified:
        other = table(args.simplified, costs, args.mode)
        if rows.keys() != other.keys():
            raise ValueError("Expected identical sets of benchmark labels")
        tables["simplified"] = other
    if args.breakdown:
        return breakdown(tables, costs, args.breakdown)
    print("program", *tables, sep="\t")
    for label in rows:
        print(
            label, *(f"{bits(t[label], costs):.2f}" for t in tables.values()), sep="\t"
        )


if __name__ == "__main__":
    main()
