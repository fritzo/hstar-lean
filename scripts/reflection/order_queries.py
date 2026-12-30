"""Count zero-set consequences using only program equalities already in the graph."""

import argparse
import json
from itertools import product

import bench
import calculus as c
import unary
import workloads as w
from calculus import atoms, dot, join, entry, zero


def requests():
    for f in w.arith_ops():
        yield f, dot(atoms["div"], f)
        yield dot(atoms["div"], f), f
    for x, y in product(w.insertions(), repeat=2):
        u = c.read(c.fork(x, y))
        yield u, c.box(x)
        yield u, c.read(y)


def expressions(f, g):
    d = dot(atoms["div"], f)
    return d, join(g, d)


def roots(packed):
    for f, g in requests():
        yield from expressions(f, g)
        if packed:
            yield unary.curried(entry(zero(f)), entry(zero(g)))
    yield from w.literal()


def measure(graph):
    found = set()
    registered = set()
    available = set()
    for f, g in requests():
        x, y = graph.resolve(f), graph.resolve(g)
        if x is None or y is None or x == y:
            continue
        available.add((x, y))
        rhs, lhs = map(graph.resolve, expressions(f, g))
        if rhs is not None and lhs == rhs:
            found.add((x, y))
            if graph.resolve(unary.curried(entry(zero(f)), entry(zero(g)))) is not None:
                registered.add((x, y))
    return dict(distinct=len(available), certified=len(found), packed=len(registered))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis")
    parser.add_argument(
        "--budget", nargs="+", type=int, default=[512, 1024, 2048, 4096]
    )
    parser.add_argument(
        "--plain",
        action="store_true",
        help="use the original mixed stream without packing",
    )
    args = parser.parse_args()
    c.load(args.basis)
    for n in args.budget:
        if args.plain:
            graph = bench.fill(
                bench.ordered(w.workload()), n, unary.equations(unary.curried, True)
            )
            print(
                json.dumps(dict(budget=n, order="plain", **measure(graph))), flush=True
            )
            continue
        for pack in (False, True):
            g = bench.fill(
                bench.ordered(roots(pack)), n, unary.equations(unary.curried, True)
            )
            print(
                json.dumps(dict(budget=n, includeKeys=pack, **measure(g))), flush=True
            )


if __name__ == "__main__":
    main()
