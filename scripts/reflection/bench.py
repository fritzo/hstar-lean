"""Compare binary reflection rules on identical saturated term graphs."""

import argparse
import json
from itertools import islice
from time import perf_counter

import calculus as c
import workloads as w
from saturate import Graph, Packed


def ordered(roots):
    """Subterm-closed prefixes, independent of the Horn variant."""
    known = set()

    def visit(t):
        if t not in known:
            if t >= 3:
                for x in c.nodes[t]:
                    yield from visit(x)
            known.add(t)
            yield t

    for t in (0, 1, 2):
        yield from visit(t)
    for t in roots:
        yield from visit(t)


def fill(order, budget, eqs):
    """Keep issuing terms until the requested number of classes remains."""
    active = []
    graph = None
    while graph is None or graph.size < budget:
        more = budget if graph is None else budget - graph.size
        n = len(active)
        active.extend(islice(order, more))
        if len(active) - n != more:
            raise ValueError("exhausted program enumeration")
        graph = Graph(active, eqs)
    assert graph.size == budget
    return graph


def measure(graph, version, mode="", probes=False):
    start = perf_counter()
    run = Packed(graph, version, mode == "zero", mode == "fact")
    goals = {}
    pairs, successes = set(), set()
    domain = set()
    for family, p, q in w.probe_goals() if probes else w.goals():
        pair = graph.resolve(c.entry(p)), graph.resolve(c.entry(q))
        result = run.status(p, q)
        record = goals.setdefault(family, dict(merged=0, unknown=0, absent=0, proved=0))
        record[result] += 1
        if result in ("unknown", "proved"):
            pairs.add(pair)
            if family in (
                "add-zero",
                "mul-zero",
                "data-step",
                "member",
                "subset",
                "duplicate",
                "arith-zeros",
            ):
                domain.add(pair)
        if result == "proved":
            successes.add(pair)
    if run.status(c.truth(), c.falsehood()) in ("merged", "proved"):
        raise AssertionError("inconsistent graph")
    return dict(
        version=str(version) + ("-" + mode if mode else ""),
        keys=len(run.ids),
        facts=run.size,
        nontrivial=run.nondiagonal,
        present=len(pairs),
        proved=len(successes),
        domainPresent=len(domain),
        domainProved=len(domain & successes),
        goals=goals,
        rounds=run.rounds,
        instances=run.footprints,
        matches=dict(run.fired),
        gains=dict(run.gains),
        seconds=round(perf_counter() - start, 3),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", help="text emitted by export.lean")
    parser.add_argument(
        "--order", choices=["literal", "keys", "mixed", "probes"], default="mixed"
    )
    parser.add_argument("--budget", type=int, nargs="+", default=[4096, 65536])
    parser.add_argument(
        "--versions",
        nargs="+",
        default=["27", "28", "31", "32", "32-zero", "27-fact", "32-fact"],
    )
    parser.add_argument(
        "--bare", action="store_true", help="only the eighteen conversion schemes"
    )
    args = parser.parse_args()
    c.load(args.basis)
    order = dict(
        literal=w.literal, keys=w.literals_with_keys, mixed=w.workload, probes=w.probes
    )[args.order]
    for n in args.budget:
        start = perf_counter()
        graph = fill(ordered(order()), n, c.equations(not args.bare))
        print(
            json.dumps(
                dict(
                    order=args.order,
                    bare=args.bare,
                    budget=n,
                    terms=len(graph.domain),
                    merges=dict(graph.merges),
                    seconds=round(perf_counter() - start, 3),
                )
            ),
            flush=True,
        )
        for version in args.versions:
            number, _, mode = version.partition("-")
            if int(number) not in (27, 28, 31, 32) or (
                mode and version not in ("32-zero", "27-fact", "32-fact")
            ):
                raise ValueError(version)
            print(
                json.dumps(measure(graph, int(number), mode, args.order == "probes")),
                flush=True,
            )


if __name__ == "__main__":
    main()
