"""Compare the four-clause table with the eleven separate rank clauses."""

import argparse
from itertools import chain, product

import bench
import calculus as c
from calculus import app, atoms, dot, push, stage, pad, rise, same, lift, const
from saturate import Run, subterms
import workloads as w


def row(p, q, r, b, s, t):
    return push(p, push(q, push(r, push(b, push(s, t)))))


def record(m, n):
    k = max(m, n)
    return row(pad(m, k), pad(n, k), stage(k), rise(k), same(k), same(k + 1))


def atoms_for(n, table):
    for i, j in product(range(n), repeat=2):
        if table:
            yield push(stage(i), stage(j))
            yield record(i, j)
        else:
            yield from w.support(i, j)


def alignment():
    i = atoms["I"]
    x, r, b, s, t, p, q = "x", "r", "b", "s", "t", "p", "q"
    yield (
        "start",
        ("align", push(i, i), row(i, i, i, atoms["base"], atoms["zero"], atoms["one"])),
    )
    after = const(r), app(atoms["B"], b), t, lift(lift(s))
    yield (
        "both",
        ("align", push(const(r), const(r)), row(i, i, *after)),
        ("align", push(r, r), row(i, i, r, b, s, t)),
    )
    yield (
        "first",
        ("align", push(const(r), x), row(i, dot(b, q), *after)),
        ("align", push(r, x), row(i, q, r, b, s, t)),
    )
    yield (
        "second",
        ("align", push(x, const(r)), row(dot(b, p), i, *after)),
        ("align", push(x, r), row(p, i, r, b, s, t)),
    )


def inline(rule):
    """Expand marked levels and inline conjunction operators from Align."""
    subst = {}
    name, head, *body = rule
    conditions = []
    for j, atom in enumerate(body):
        if atom[0] == "level":
            conditions.append(("align", push(atom[1], atom[1]), f"witness{j}"))
        elif atom[0] == "blend":
            # The output pattern is S (B pair r) f.
            _, key, out = atom
            r, f = out[0][1][1], out[1]
            assert push(r, f) == out and isinstance(f, str)
            p, q, b, s, t = [f"field{j}_{i}" for i in range(5)]
            conditions.append(("align", key, row(p, q, r, b, s, t)))
            subst[f] = c.arrange(p, q, s)
        else:
            conditions.append(atom)

    def expand(x):
        if isinstance(x, tuple):
            return app(expand(x[0]), expand(x[1]))
        return subst.get(x, x)

    return (
        name,
        *[(label, *map(expand, terms)) for label, *terms in [head, *conditions]],
    )


def twenty():
    yield from alignment()
    for rule in c.rules(27, fixed=True):
        if rule[1][0] == "infer":
            yield inline(rule)


def supported(n):
    """Include every conjunction operator, whether or not used in a proof."""
    shared = subterms(c.merge(i, j) for i, j in product(range(n), repeat=2))
    old, new = (subterms(atoms_for(n, v)) for v in (False, True))
    return len(old), len(new), len(shared), len(old - shared), len(new - shared)


def compare(graph):
    old = Run(graph, 27, fixed=True)
    new = Run(graph, 20, schemes=twenty())
    a, b = old.db["infer"].all, new.db["infer"].all
    return (
        len(old.db["blend"].all),
        len(new.db["align"].all),
        len(a),
        len(b),
        len(a - b),
        len(b - a),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis")
    parser.add_argument("--budget", type=int, default=4096)
    args = parser.parse_args()
    c.load(args.basis)
    print("levels old new operators extra-old extra-new")
    for n in (1, 2, 4, 8, 10, 16, 32):
        print(n, *supported(n))
    print("prefix classes blend align facts27 facts20 only27 only20", flush=True)
    for label, roots in (
        ("mixed", w.workload()),
        ("joint", chain(atoms_for(10, True), w.workload())),
        ("witness", chain(atoms_for(10, True), w.probes())),
    ):
        graph = bench.fill(bench.ordered(roots), args.budget, c.equations())
        print(label, graph.size, *compare(graph), flush=True)


if __name__ == "__main__":
    main()
