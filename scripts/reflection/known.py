"""Six direct rules for theoremhood without a packed truth antecedent."""

import argparse
import json

import align
import bench
import calculus as c
from calculus import entry, eq, pull, truth, neg
from saturate import Matcher, Relation, Run
import unary
import workloads as w


def direct(put):
    def yes(p):
        return "known", entry(p)

    x, y, t = "x", "y", "t"
    m, n = "m", "n"
    p, q = (m, x), (n, y)

    def marked(i):
        return ("grid", put(c.push(i, i), f"witness_{i}"))

    yield "import", ("known", x), ("judgment", put(entry(truth()), x))
    yield "apply", ("known", y), ("known", x), ("judgment", put(x, y))
    yield "equation", yes(eq(x, x))
    yield "compose", yes(pull(p, t)), marked(m), yes(p)

    def compile_rule(*rule):
        name, *atoms = align.inline(rule)
        return (
            name,
            *[
                ("grid", put(*args)) if k == "align" else (k, *args)
                for k, *args in atoms
            ],
        )

    b = c.Builder()
    yield compile_rule(
        "meet", yes(b.meet(p, q)), ("level", m), ("level", n), *b.needs, yes(p), yes(q)
    )
    b = c.Builder()
    yield compile_rule("exists", yes(neg(c.reject(b.agree(q)))), ("level", n), *b.needs)


def unpaired(put):
    yield from unary.grid(put)
    for _, _, q in w.probe_goals():
        yield entry(q)
    yield from w.literal()


def bare(put):
    for _, _, q in w.probe_goals():
        yield entry(q)
    yield from w.literal()


def fixed(rank):
    test = c.Builder().agree((c.stage(rank), "x"))
    return "fixed", "known", entry(neg(c.reject(test)))


def measure(graph, put, specialize=False):
    run = unary.Search(graph, put)
    run.db["known"] = Relation(1)
    clauses = [
        (name, dest, Matcher(graph, [key], body))
        for name, (dest, key), *body in direct(put)
    ]
    if specialize:
        name, dest, key = fixed(0)
        clauses.append((name, dest, Matcher(graph, [key], [])))
    Run.close(run, clauses, False)
    valid = run.db["known"].all
    if (graph.resolve(entry(c.falsehood())),) in valid:
        raise AssertionError("proved contradiction")
    paired = run.db["judgment"].all
    goals = {}
    for family, p, q in w.probe_goals():
        k = graph.resolve(entry(q))
        if k is not None:
            j = graph.resolve(put(entry(p), entry(q)))
            goals.setdefault(family, set()).add((k, j))

    def score(items):
        return dict(
            present=len(items),
            packed=sum(j is not None for _, j in items),
            judgments=sum((j,) in paired for _, j in items),
            known=sum((k,) in valid for k, _ in items),
        )

    return dict(known=len(valid), goals={k: score(items) for k, items in goals.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis")
    parser.add_argument("--budget", nargs="+", type=int, default=[4096, 8192])
    args = parser.parse_args()
    c.load(args.basis)
    put = unary.curried
    for n in args.budget:
        for mode in (unpaired, unary.probe_terms, bare):
            graph = bench.fill(bench.ordered(mode(put)), n, unary.equations(put, True))
            print(
                json.dumps(
                    dict(
                        order=mode.__name__,
                        budget=n,
                        **measure(graph, put, mode == bare),
                    )
                ),
                flush=True,
            )


if __name__ == "__main__":
    main()
