"""Audit the same orbit queries against a read-only prefix simplifier.

Call probe(simplify, terms) with a function from prefix strings to canonical
strings and the complete collection of stored representatives. The returned
counts are for ordered (seed, step) pairs, including aliases. This does not
insert any expressions or propose facts.
"""

from collections import Counter
from functools import cache
from itertools import product

SYMBOLS = "I K F B C S J BOT TOP CI INR PAIR A V SEMI DIV".split()


def spellings(z, s):
    shift = f"TRAN B {s}"
    return {
        "compose": f"COMP APP CI {z} APP V {shift}",
        "transpose": f"TRAN APP V {shift} {z}",
        "iterate": f"APP APP V TRAN B {shift} APP CI {z}",
    }


def probe(simplify, terms):
    """Count present terms and established inequalities separately."""
    known = set(terms)
    reduce = cache(simplify)
    assert all(reduce(s) in known for s in SYMBOLS)
    assert reduce("LESS I I") == "I" and reduce("LESS TOP BOT") == "BOT"
    counts = {key: Counter() for key in [*spellings("K", "INR"), "union"]}
    seen = {key: set() for key in counts}
    pairs = list(product(SYMBOLS, repeat=2))
    for z, s in pairs:
        forms = spellings(z, s)
        present = {key: reduce(t) for key, t in forms.items() if reduce(t) in known}
        if not present:
            continue
        # Keep all original lookup results. Equivalent programs can still
        # have different representatives in an incomplete graph.
        groups = {k: {v} for k, v in present.items()}
        groups["union"] = set(present.values())
        for key, values in groups.items():
            row = counts[key]
            row["present"] += 1
            seen[key].update(values)
            row["distinct_aliases"] += len(values) > 1
            row["nonextreme"] += any(x not in {"BOT", "TOP"} for x in values)
            row["scott"] += (z, s) == ("K", "INR")
            for label, lhs in [
                ("seed", lambda _: f"APP CI {z}"),
                ("next", lambda _: f"APP CI APP {s} {z}"),
                ("step", lambda e: f"COMP {e} TRAN B {s}"),
            ]:
                queries = [(reduce(lhs(e)), e) for e in values]
                answers = {(a, b): reduce(f"LESS {a} {b}") for a, b in queries if a in known}
                if "BOT" in answers.values():
                    raise ValueError((z, s, key, label, answers))
                row[label + "_present"] += bool(answers)
                row[label + "_proved"] += "I" in answers.values()
                row[label + "_nontrivial"] += any(
                    a != b and a != "BOT" and b != "TOP" and v == "I"
                    for (a, b), v in answers.items()
                )
    for key, row in counts.items():
        row["total"] = len(pairs)
        row["classes"] = len(seen[key])
        for e in seen[key]:
            operator = f"COMP APP B {e} CS"
            row["guard"] += reduce(operator) in known
            guarded = {}
            for f in SYMBOLS:
                a = reduce(f"APP {operator} {f}")
                b = reduce(f"COMP {e} TRAN S {f}")
                guarded[f] = (a, b)
                row["via_guard"] += a in known
                row["direct"] += b in known
                row["either"] += a in known or b in known
                row["selection"] += reduce(f"COMP {e} APP S {f}") in known
                if a in known and b in known and reduce(f"EQUAL {a} {b}") == "BOT":
                    raise ValueError((e, f, a, b))
            for f, g in product(SYMBOLS, repeat=2):
                if f == g or f == "BOT" or g == "TOP":
                    continue
                row["order_queries"] += 1
                for j, way in enumerate(("via_guard", "direct")):
                    a, b = guarded[f][j], guarded[g][j]
                    if a not in known or b not in known:
                        continue
                    result = reduce(f"LESS {a} {b}")
                    if result == "BOT" and reduce(f"LESS {f} {g}") == "I":
                        raise ValueError((e, f, g))
                    row[way + "_represented"] += 1
                    row[way + "_proved"] += result == "I"
                    row[way + "_refuted"] += result == "BOT"
                    row[way + "_local"] += (
                        a != b and result == "I" and reduce(f"LESS {f} {g}") != "I"
                    )
    return counts


def case_probe(simplify, terms):
    """Return (seed, step, decoder) triples and those with a stored enumeration."""
    known = set(terms)

    def search(decoders, candidates):
        found = set()
        for k in decoders:
            steps = [s for s in candidates if simplify(f"COMP {k} {s}") == "INR"]
            if steps:
                for z in candidates:
                    if simplify(f"APP {k} {z}") == "K":
                        found.update((z, s, k) for s in steps)
        present = {
            (z, s, k) for z, s, k in found
            if any(simplify(t) in known for t in spellings(z, s).values())
        }
        return found, present

    return {
        "small": search(SYMBOLS, SYMBOLS),
        "all_constructors": search(SYMBOLS, known),
        "all_decoders": search(known, SYMBOLS),
    }
