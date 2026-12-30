"""Compare every fact of two implementations on small saturated graphs."""

from itertools import islice
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import align
import bench
import unary
import known
import order_queries
import calculus as c
from saturate import Graph, Run, Packed
import workloads as w


def ground(pattern, values):
    if isinstance(pattern, int):
        return pattern
    if isinstance(pattern, str):
        return values[pattern]
    return c.app(*(ground(arg, values) for arg in pattern))


def load_basis():
    path = os.getenv("REFLECTION_BASIS")
    if path:
        c.load(path)
        return
    root = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "terms"
        with path.open("w") as out:
            subprocess.run(
                ["lake", "env", "lean", "--run", "scripts/reflection/export.lean"],
                cwd=root,
                stdout=out,
                check=True,
            )
        c.load(path)


class Saturation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        load_basis()

    def test_counts(self):
        for n in (27, 28, 31, 32):
            rules = list(c.rules(n))
            self.assertEqual(n, len(rules))
            self.assertEqual(n, len(set(row[0] for row in rules)))
        self.assertEqual(len(c.equations(False)), 18)
        self.assertEqual(len(c.equations()), 31)

    def test_unary(self):
        for put in (unary.curried, c.push):
            rules = list(unary.unary(put))
            self.assertEqual(20, len(rules))
            direct = list(known.direct(put))
            self.assertEqual(6, len(direct))
            for _, *atoms in rules + direct:
                for atom in atoms:
                    self.assertIn(atom[0], ("grid", "judgment", "known"))
                    self.assertEqual(2, len(atom))
            graph = bench.fill(
                bench.ordered(unary.probe_terms(put)), 2048, unary.equations(put, True)
            )
            results = known.measure(graph, put)["goals"]["collection"]
            self.assertGreater(results["judgments"], 0)
            self.assertEqual(results["known"], results["judgments"])
            graph = bench.fill(
                bench.ordered(known.unpaired(put)), 2048, unary.equations(put, True)
            )
            results = known.measure(graph, put)["goals"]["collection"]
            self.assertEqual(0, results["packed"])
            self.assertGreater(results["known"], 0)

    def test_fixed_rank(self):
        put = unary.curried
        graph = bench.fill(
            bench.ordered(known.bare(put)), 2048, unary.equations(put, True)
        )
        before = known.measure(graph, put)["goals"]["collection"]
        after = known.measure(graph, put, True)["goals"]["collection"]
        self.assertEqual(before["known"], 0)
        self.assertGreater(after["known"], 0)
        self.assertEqual(after["known"], after["present"])
        self.assertEqual(after["packed"], 0)

    def test_unpacked_queries(self):
        graph = bench.fill(
            bench.ordered(order_queries.roots(False)),
            512,
            unary.equations(unary.curried, True),
        )
        m = order_queries.measure(graph)
        self.assertEqual(m["packed"], 0)
        self.assertGreater(m["certified"], 0)
        self.assertLessEqual(m["certified"], m["distinct"])

    def test_unary_order(self):
        for put in (unary.curried, c.push):
            f = c.atoms["scan"]
            g = c.dot(c.atoms["div"], f)
            term = put(c.entry(c.zero(f)), c.entry(c.zero(g)))
            graph = Graph([term, c.join(g, g)], unary.equations(put, True))
            self.assertIn(
                (graph.resolve(term),),
                unary.Search(graph, put, True).db["judgment"].all,
            )
            self.assertNotIn(
                (graph.resolve(term),),
                unary.Search(graph, put, False).db["judgment"].all,
            )

    def test_alignment(self):
        rules = list(align.twenty())
        self.assertEqual(20, len(rules))
        self.assertEqual({"infer", "align"}, {rule[1][0] for rule in rules})
        terms = list(align.atoms_for(10, True)) + list(
            islice(bench.ordered(w.probes()), 2200)
        )
        graph = Graph(terms, c.equations())
        blend, table, count, _, lost, gained = align.compare(graph)
        self.assertEqual((100, 100), (blend, table))
        self.assertGreater(count, 0)
        self.assertEqual((0, 0), (lost, gained))

    def test_conversions(self):
        env = dict(x=c.K, y=c.S, z=c.J, f=c.app(c.K, c.S), g=c.app(c.K, c.J))
        for label, (x, y) in c.equations().items():
            a, b = ground(x, env), ground(y, env)
            with self.subTest(label=label):
                graph = Graph([c.app(c.J, a), c.app(c.J, b)], {label: (x, y)})
                self.assertEqual(graph.resolve(a), graph.resolve(b))
                self.assertEqual(
                    graph.resolve(c.app(c.J, a)), graph.resolve(c.app(c.J, b))
                )

    def test_existing_terms(self):
        graph = Graph([c.atoms["I"], c.S], c.equations())
        self.assertIsNone(graph.resolve(c.dot(c.atoms["I"], c.S)))
        self.assertEqual(0, Packed(graph, 27).size)

    def test_engines(self):
        for terms in (w.workload, w.probes):
            graph = Graph(islice(bench.ordered(terms()), 2900), c.equations())
            for n, zero, fixed in (
                (27, False, False),
                (28, False, False),
                (31, False, False),
                (32, False, False),
                (32, True, False),
                (27, False, True),
                (32, False, True),
            ):
                with self.subTest(
                    order=terms.__name__, version=n, zero=zero, fixed=fixed
                ):
                    ref = Run(graph, n, zero, fixed)
                    fast = Packed(graph, n, zero, fixed)
                    edges = set(fast.edges())
                    self.assertEqual(len(edges), fast.size)
                    self.assertEqual(ref.db["infer"].all, edges)
                    for label in ("level", "same", "pad", "rise", "blend"):
                        self.assertEqual(ref.db[label].all, fast.db[label].all)
                    self.assertEqual("unknown", fast.status(c.truth(), c.falsehood()))

    def test_fixed_heads(self):
        graph = bench.fill(bench.ordered(w.probes()), 2048, c.equations())
        self.assertEqual(graph.size, 2048)
        for n, kind in ((27, "collection"), (32, "complement")):
            before = bench.measure(graph, n, "", True)
            after = bench.measure(graph, n, "fact", True)
            self.assertEqual(before["proved"], 0)
            self.assertGreater(after["goals"][kind]["proved"], 0)
            self.assertEqual(before["present"], after["present"])

    def test_data(self):
        graph = bench.fill(bench.ordered(w.workload()), 4096, c.equations())
        plain = bench.measure(graph, 27)
        fast = bench.measure(graph, 31)
        zero = bench.measure(graph, 32, "zero")
        self.assertEqual(plain["domainPresent"], fast["domainPresent"])
        self.assertGreater(fast["domainProved"], plain["domainProved"])
        self.assertEqual(zero["domainProved"], fast["domainProved"])
        self.assertGreater(plain["goals"]["add-zero"]["proved"], 0)
        self.assertGreater(fast["goals"]["member"]["proved"], 0)


if __name__ == "__main__":
    unittest.main()
