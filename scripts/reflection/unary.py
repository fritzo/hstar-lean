"""Existing-term saturation with two unary relations and no binary fact table."""

import argparse
from collections import Counter
from itertools import product, zip_longest
import json
import time

import align
import bench
import calculus as c
from calculus import app, atoms, dot, push, entry, pull, eq, stage, truth, zero, neg
from saturate import Matcher, Relation, Run
import workloads as w


def curried(x, y):
    return app(atoms["pair"], x, y)


def equations(put, transport):
    result = c.equations()
    x, y, t = "x", "y", "t"
    if put == curried:
        result.update(
            hdPair=(app(atoms["hd"], curried(x, y)), x),
            tlPair=(app(atoms["tl"], curried(x, y)), y),
        )
    if transport:
        result.update(
            joinPull=(dot(c.join(x, y), t), c.join(dot(x, t), dot(y, t))),
            strict=(dot(atoms["div"], atoms["bot"]), atoms["bot"]),
        )
    return result


def unary(put, shortcut=False):
    def atom(row):
        r, x, y = row
        if r == "equal":
            return row
        return ({"align": "grid", "infer": "judgment"}[r], put(x, y))

    for name, *rows in align.twenty():
        yield (name, *map(atom, rows))
    if shortcut:
        for name, *rows in c.rules(31):
            if name == "zeros":
                yield (name, *map(atom, rows))


class Search:
    def __init__(self, graph, put, shortcut=False):
        self.db = {"app": graph.app, "grid": Relation(1), "judgment": Relation(1)}
        self.gains = Counter()
        self.fired = Counter()
        self.rounds = []
        rules = {"grid": [], "judgment": []}
        for name, (dest, key), *body in unary(put, shortcut):
            rules[dest].append((name, dest, Matcher(graph, [key], body)))
        for group in rules.values():
            Run.close(self, group, False)


def grid(put):
    for i, j in product(range(10), repeat=2):
        yield put(push(stage(i), stage(j)), align.record(i, j))


def base(put):
    """Supply the program of a candidate inference without assuming its truth."""
    yield from grid(put)
    for p, q in (
        (truth(), c.falsehood()),
        (truth(), pull(c.data(), c.const(atoms["seed"]))),
        (c.data(), pull(c.data(), atoms["next"])),
    ):
        yield put(entry(p), entry(q))


def probe_terms(put):
    yield from base(put)
    a, t = atoms["hd"], atoms["tl"]
    b = c.Builder()
    left = c.const(atoms["bot"])
    yield dot(atoms["pair"], dot(left, t))
    for right in (left, c.const(atoms["top"])):
        yield app(c.S, dot(dot(atoms["pair"], left), t), dot(right, t))
    fail = c.falsehood()
    for _, test in w.tests():
        r = c.reject(test)
        demand = (r[0], app(c.S, dot(neg(r)[1], t), a))
        ctx = b.meet(pull(truth(), t), demand)
        yield dot(c.K, dot(r[1], t))
        for p, q in (
            (r, fail),
            (pull(r, t), pull(fail, t)),
            (ctx, demand),
            (ctx, fail),
            (truth(), neg(r)),
        ):
            yield put(entry(p), entry(q))
    yield from w.literal()


def keys(put):
    """Candidate conclusions and support, followed by general program pairs."""
    yield from base(put)
    for x in w.atoms_of_data():
        yield put(
            entry(pull(c.data(), x)), entry(pull(pull(c.data(), atoms["next"]), x))
        )
    for _, p, q in w.goals():
        yield put(entry(p), entry(q))
    for f, g in product(w.samples(), repeat=2):
        for p, q in (
            (zero(f), zero(g)),
            (zero(f), zero(c.join(f, g))),
            (zero(c.join(f, g)), zero(f)),
            (eq(f, g), eq(g, f)),
        ):
            yield put(entry(p), entry(q))
    yield from w.literal()


def mixed(put):
    for group in zip_longest(keys(put), w.workload()):
        for t in group:
            if t is not None:
                yield t


def measure(graph, put, shortcut, probes):
    start = time.monotonic()
    run = Search(graph, put, shortcut)
    found = run.db["judgment"].all

    def key(p, q):
        return graph.resolve(put(entry(p), entry(q)))

    if (key(truth(), c.falsehood()),) in found:
        raise AssertionError("proved contradiction")
    groups = {}
    available = set()
    domain = set()
    for family, p, q in w.probe_goals() if probes else w.goals():
        k = key(p, q)
        if k is None or graph.resolve(entry(p)) == graph.resolve(entry(q)):
            continue
        groups.setdefault(family, set()).add(k)
        available.add(k)
        if not probes and family not in (
            "projection",
            "total",
            "stability",
            "agreement",
        ):
            domain.add(k)

    def score(s):
        return sum((t,) in found for t in s), len(s)

    return dict(
        shortcut=shortcut,
        grid=len(run.db["grid"].all),
        facts=len(found),
        goals=score(available),
        domain=score(domain),
        families={k: score(v) for k, v in groups.items()},
        gains=dict(run.gains),
        seconds=round(time.monotonic() - start, 3),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis")
    parser.add_argument("--budget", nargs="+", type=int, default=[4096])
    parser.add_argument(
        "--order", choices=["mixed", "probes", "plain"], default="mixed"
    )
    parser.add_argument(
        "--put", choices=["both", "curried", "pointwise"], default="both"
    )
    args = parser.parse_args()
    c.load(args.basis)
    for n in args.budget:
        for name, put in (("pointwise", push), ("curried", curried)):
            if args.put not in ("both", name):
                continue
            probes = args.order == "probes"
            order = {
                "mixed": mixed,
                "probes": probe_terms,
                "plain": lambda _: w.workload(),
            }[args.order]
            graph = bench.fill(bench.ordered(order(put)), n, equations(put, True))
            for shortcut in (False, True):
                print(
                    json.dumps(
                        dict(
                            put=name,
                            order=args.order,
                            budget=n,
                            terms=len(graph.domain),
                            **measure(graph, put, shortcut, probes),
                        )
                    ),
                    flush=True,
                )


if __name__ == "__main__":
    main()
