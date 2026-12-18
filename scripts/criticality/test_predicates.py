"""Run with python3 -B -m unittest discover -s scripts/criticality."""

import unittest
from fractions import Fraction as F

from predicates import Table, skj_table


class PredicateTests(unittest.TestCase):
    def test_min_succ(self):
        # Event i denotes x <= i. An input <= 6 forces the result into [0,7].
        n = 7
        t = Table(n, 1, tuple((i, 0) for i in range(n)),
                  tuple(("either", i, i) for i in range(n - 1)),
                  tuple((i, 0, i - 1) for i in range(1, n)), ((6, 6),))
        p = F(99, 100)
        rates = []
        for k in range(n + 1):
            rate, v, dw, _ = t.evaluate([1 - p, p], k)
            rates.append(rate)
            self.assertEqual(v[:k], [1 - p ** (2 ** (i + 1) - 1) for i in range(k)])
        self.assertEqual(rates, sorted(rates, reverse=True))
        self.assertGreater(rates[-2], 1)
        self.assertEqual(rate, 2 * p**128)
        self.assertLess(rate, 1)
        self.assertEqual(dw[1] - dw[0], 256 * p**127)

    def test_two_sided(self):
        # Boolean join and meet. Events are true and false, respectively.
        t = Table(2, 2, ((0, 0), (1, 1)),
                  (("either", 0, 0), ("both", 1, 1),
                   ("both", 0, 0), ("either", 1, 1)),
                  ((0, 0, 0), (1, 0, 1), (0, 1, 2), (1, 1, 3)), ((0, 0), (1, 1)))
        weights = [0.18, 0.12, 0.45, 0.25]
        seed = [0.1, 0.08]
        _, _, dw, ds = t.evaluate(weights, 5, seed)
        eps = 1e-6
        for i in range(3):
            def score(step):
                w = weights.copy()
                w[i] += step
                w[-1] -= step
                return t.evaluate(w, 5, seed)[0]
            diff = (score(eps) - score(-eps)) / (2 * eps)
            self.assertAlmostEqual(diff, dw[i] - dw[-1], places=7)
        for i in range(2):
            def score_seed(step):
                s = seed.copy()
                s[i] += step
                return t.evaluate(weights, 5, s)[0]
            diff = (score_seed(eps) - score_seed(-eps)) / (2 * eps)
            self.assertAlmostEqual(diff, ds[i], places=7)

    def test_alternatives_and_repeated_inputs(self):
        # For join, true on the left and (false, true) are disjoint.
        t = Table(2, 2, ((0, 0), (1, 1)),
                  (("left", 0), ("both", 1, 0), ("disjoint", 0, 1),
                   ("right", 0), ("best", 3, 2)),
                  ((0, 0, 4),), ((0, 0),))
        rate, v, _, ds = t.evaluate([F(1, 4), F(1, 4), F(1, 2)], 1, [F(1, 4)] * 2)
        self.assertEqual(v[0], F(13, 32))
        self.assertEqual(rate, 1 - v[0])
        self.assertEqual(ds, [F(-5, 8), F(-1, 8)])

    def test_skj(self):
        table = skj_table()
        weights = [F(9, 100)] * 5 + [F(11, 40)] * 2
        # One cold graph step contributes the nullary weights alone.
        seed = [0, F(9, 100), F(27, 100), F(18, 100)]
        self.assertEqual(table.evaluate(weights, 0, seed)[0], F(1001, 1000))
        rate, v, _, _ = table.evaluate(weights, 1, seed)
        self.assertEqual(rate, F(14847503, 16000000))
        self.assertEqual(v, table.evaluate(weights, 2)[1])

    def test_graph_gradient(self):
        table = skj_table()
        members = [set(), {3}, {1, 3, 4}, {3, 4, 5, 6, 7, 8, 9}]
        weights = [F(9, 100)] * 5 + [F(11, 40)] * 2
        # At one graph step each generator has its own node.
        rate, v, dw, dz = table.evaluate_graph(weights, 1, weights[:5] + [0] * 5, members)
        cold_rate, cold_v, cold_dw, _ = table.evaluate(weights, 2)
        self.assertEqual((rate, v), (cold_rate, cold_v))
        self.assertEqual([a + b for a, b in zip(dw[:5], dz[:5])] + dw[5:], cold_dw)
        with self.assertRaises(ValueError):
            table.evaluate_graph(weights, 1, weights[:5], [set(), [3, 3], set(), set()])

    def test_structure(self):
        with self.assertRaises(ValueError):
            Table(1, 1, (), (("best", 0, 0),), (), ((0, 0),))
        with self.assertRaises(ValueError):
            Table(1, 1, (), (("miss",),), ((0, 0, 0), (0, 0, 0)), ((0, 0),))


if __name__ == "__main__":
    unittest.main()
