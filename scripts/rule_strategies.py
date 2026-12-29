"""Count pairs of finite rule graphs admitting each kind of successful strategy.

Rows of a and b are the premise and conclusion sets of the same rule,
stored as bit masks. A route maps goals to sets of rules. All counts
are over labelled graphs of the indicated size. See doc/rule-induction.md.
"""

from itertools import product


def census(n):
    full = (1 << n) - 1
    vertices = range(n)
    rows = list(product(range(full + 1), repeat=n))
    identity = tuple(1 << i for i in vertices)

    def close(a, b):
        x = 0
        while True:
            old = x
            for i in vertices:
                if not a[i] & ~x:
                    x |= b[i]
            if x == old:
                return x == full

    def after(route, a):
        def image(x):
            result = 0
            for i in vertices:
                if x & (1 << i):
                    result |= a[i]
            return result

        return tuple(map(image, route))

    def transpose(b):
        return tuple(sum(1 << i for i in vertices if b[i] & (1 << j)) for j in vertices)

    total = {a for a in rows if close(a, identity)}
    mul = {route: {a: after(route, a) for a in rows} for route in rows}
    covers = {a for a in rows if all(a[i] & (1 << i) for i in vertices)}
    permutations = {a for a in rows if sorted(a) == list(identity)}
    converse = {b: transpose(b) for b in rows}
    selectors = list(product(identity, repeat=n))
    constants = [tuple(i for _ in vertices) for i in identity]

    def words(a, b, extra=()):
        """Enumerate the distinct relations denoted by words including identity."""
        alphabet = (a, b, *extra)
        seen = set()
        todo = [identity]
        while todo:
            route = todo.pop()
            if route not in seen:
                seen.add(route)
                yield route
                todo.extend(mul[route][x] for x in alphabet)

    def sums(a, b, extra=()):
        # Each expression is a union of words by distributivity. Prune a
        # partial union if adding more edges can no longer give termination.
        seen = {tuple(0 for _ in vertices)}
        for w in words(a, b, extra):
            if mul[w][a] not in total:
                continue
            for v in list(seen):
                route = tuple(x | y for x, y in zip(v, w))
                if route not in seen and mul[route][a] in total:
                    seen.add(route)
                    yield route

    tests = {
        "identity": lambda a, b: (identity,),
        "length one or less": lambda a, b: (identity, a, b),
        "length two or less": lambda a, b: (
            identity, a, b, mul[a][a], mul[a][b], mul[b][a], mul[b][b]
        ),
        "all words": words,
        "all unions of words": sums,
        "constant functions": lambda a, b: constants,
        "unions of words with constants": lambda a, b: sums(a, b, constants),
        "converse of conclusions": lambda a, b: (converse[b],),
        "permutations": lambda a, b: permutations,
        "all functions": lambda a, b: selectors,
    }
    counts = dict.fromkeys(tests, 0)
    generated = 0
    for a, b in product(rows, repeat=2):
        if not close(a, b):
            continue
        generated += 1
        for name, test in tests.items():
            counts[name] += any(
                mul[route][a] in total and mul[route][b] in covers
                for route in test(a, b)
            )
    assert counts["all functions"] == generated
    print(f"Size {n}, {generated} of {len(rows) ** 2} pairs generate every vertex")
    for name, count in counts.items():
        print(f"  {name:<32} {count:>6}")


if __name__ == "__main__":
    for size in range(1, 4):
        census(size)
