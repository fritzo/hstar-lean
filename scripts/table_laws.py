"""Discover implications among the nine laws in doc/table-laws.md.

A bit of a state denotes a law, a bit of an input denotes an element.
Tables are monotone maps of powersets on up to three elements. The
independent Lean proofs check the selected examples, basis and lower
bound. Nothing here is a premise of those proofs.
"""

from functools import lru_cache
from itertools import product

LAWS = "EDIUMJAZT"  # In the order of TableLaws.Law.
# Each word ends in its conclusion. Preceding letters are hypotheses.
BASIS = "ET DZ EDI UI MI IJU IAM EIU DIM DUJ DUA DJI DUTE EMA EMJ EAI EMZD".split()


def tables(n):
    """Choose one monotone Boolean function per output coordinate."""
    inputs = range(1 << n)
    covers = [(x, x | (1 << i)) for x in inputs for i in range(n) if not x >> i & 1]
    bits = [
        row
        for row in product((0, 1), repeat=len(inputs))
        if all(row[x] <= row[y] for x, y in covers)
    ]
    for rows in product(bits, repeat=n):
        yield tuple(sum(t[i] << j for j, t in enumerate(rows)) for i in inputs)


def theory(t):
    xs = range(len(t))
    pairs = list(product(xs, repeat=2))
    return frozenset(
        c
        for c, holds in (
            ("E", all(x & t[x] == x for x in xs)),
            ("D", all(x | t[x] == x for x in xs)),
            ("I", all(t[t[x]] == t[x] for x in xs)),
            ("U", all(t[t[x] | y] == t[x | y] for x, y in pairs)),
            ("M", all(t[t[x] & y] == t[x & y] for x, y in pairs)),
            ("J", all(t[x] | t[y] == t[x | y] for x, y in pairs)),
            ("A", all(t[x] & t[y] == t[x & y] for x, y in pairs)),
            ("Z", t[0] == 0),
            ("T", t[-1] == len(t) - 1),
        )
        if holds
    )


def name(s):
    return "".join(c for c in LAWS if c in s)


def states():
    for i in range(1 << len(LAWS)):
        yield frozenset(c for j, c in enumerate(LAWS) if i >> j & 1)


def number(s):
    return sum(1 << LAWS.index(c) for c in s)


def violated(s):
    return [r for r in BASIS if set(r[:-1]) <= s and r[-1] not in s]


def separate(candidates, close):
    """Choose failures that cannot share any sound single-conclusion rule."""
    if not candidates:
        return []
    (rule, choices), *tail = sorted(candidates, key=lambda item: len(item[1]))
    for s in choices:
        remaining = [
            (r, [t for t in options if close(s & t) <= s | t]) for r, options in tail
        ]
        rest = separate(remaining, close)
        if rest is not None:
            return [(rule, s)] + rest
    return None


def main():
    examples = {}
    for n in (1, 2, 3):
        for t in tables(n):
            examples.setdefault(theory(t), t)

    @lru_cache(None)
    def close(s):
        return frozenset.intersection(*(u for u in examples if s <= u))

    failures = set()
    for c in LAWS:
        neg = [s for s in examples if c not in s]
        failures.update(s for s in neg if not any(s < t for t in neg))
    for s in sorted(failures, key=name):
        print("example", name(s), examples[s])

    for s in states():
        assert (s == close(s)) == (not violated(s))
    print("closed sets of laws", len({close(s) for s in states()}))
    print("valid implications", sum(len(close(s)) for s in states()))

    candidates = [(r, [s for s in states() if violated(s) == [r]]) for r in BASIS]
    marks = separate(candidates, close)
    assert marks is not None
    for rule, s in marks:
        print("failure", rule, name(s), number(s))
    patches = {
        (number(s & t), number(close(s & t)))
        for _, s in marks
        for _, t in marks
        if s != t and close(s & t) != s & t
    }
    print("intersections requiring closure", sorted(patches))


if __name__ == "__main__":
    main()
