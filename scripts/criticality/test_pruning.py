"""Small exact checks for the pruning certificate search."""

import unittest
from fractions import Fraction as F

from pruning import certificate, power_bounds, search


class PruningTest(unittest.TestCase):
    def test_enclosures(self):
        for w in [F(1, 12), F(1), F(3, 2)]:
            for n in range(16):
                lo, hi = power_bounds(w, F(n, 16))
                self.assertLessEqual(lo**16, w**n)
                self.assertLessEqual(w**n, hi**16)

    def test_uniform(self):
        s, v, c = search(F(1), [F(1, 12)] * 3, 24)
        self.assertEqual(s, F(16763279, 16777216))
        self.assertLess(s, F(49963, 50000))
        # For application weight one, all inequalities reduce to bounds
        # on x = (1/12)^s. Check them separately from the grid search.
        lo, hi = power_bounds(F(1, 12), s)
        self.assertLessEqual(3 * hi, v)
        self.assertTrue(0 <= c <= v)
        self.assertLessEqual(c * v, lo * v - F(1, 24))
        self.assertLessEqual(3 * hi + v**2, v + c * (v - 3 * hi))

    def test_nonuniform(self):
        leaves = [F(1, 8), F(1, 4), F(1, 8)]
        self.assertIsNotNone(certificate(F(1, 2), leaves, F(511, 512)))
        with self.assertRaises(ValueError):
            search(F(3, 4), leaves, 12)


if __name__ == "__main__":
    unittest.main()
