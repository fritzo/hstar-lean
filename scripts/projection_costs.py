"""Measure prefix trees under a probabilistic context-free grammar.

Read tab-separated labels and terms from projection_sizes.lean --terms.
An optional second table holds the same labels after simplification.
"""

import argparse
import json
import math
from pathlib import Path


def grammar(path: Path) -> dict[str, tuple[int, float]]:
    groups = json.loads(path.read_text())
    weights = {}
    for group, degree in (("NULLARY", 0), ("BINARY", 2)):
        for key, value in groups[group].items():
            if key in weights or not math.isfinite(value) or value <= 0:
                raise ValueError(f"Invalid production {key}")
            weights[key] = degree, value
    total = math.fsum(w for _, w in weights.values())
    return {s: (n, math.log2(total / w)) for s, (n, w) in weights.items()}


def table(path: Path, costs: dict[str, tuple[int, float]]) -> dict[str, float]:
    result = {}
    for line in path.read_text().splitlines():
        label, term = line.split("\t")
        if not label or label in result:
            raise ValueError(f"Invalid label {label!r}")
        remaining = 1
        bits = 0.0
        for symbol in term.split():
            if remaining == 0:
                raise ValueError(f"Extra term in {label}")
            arity, cost = costs[symbol]
            remaining += arity - 1
            bits += cost
        if remaining:
            raise ValueError(f"Incomplete term in {label}")
        result[label] = bits
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", type=Path)
    parser.add_argument("terms", type=Path)
    parser.add_argument("simplified", type=Path, nargs="?")
    args = parser.parse_args()
    costs = grammar(args.weights)
    rows = table(args.terms, costs)
    other = table(args.simplified, costs) if args.simplified else None
    if other is not None and rows.keys() != other.keys():
        raise ValueError("Expected identical sets of benchmark labels")
    print("program\tbits" + ("\tsimplified" if other is not None else ""))
    for label, bits in rows.items():
        extra = f"\t{other[label]:.2f}" if other is not None else ""
        print(f"{label}\t{bits:.2f}{extra}")


if __name__ == "__main__":
    main()
