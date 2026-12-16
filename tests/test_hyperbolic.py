"""Rejection tests for the 30 fixed-scale Picard-Fuchs local strips."""

import gzip
import unittest
from itertools import takewhile
from python import hyperbolic as h


class StripChecks(unittest.TestCase):
    def test_derivative_sign_and_center(self):
        with gzip.open("data/centers.txt.gz", "rt") as file:
            arcs = list(
                map(h.v.decode, takewhile(lambda row: row.startswith("0 "), file))
            )
        with open("data/centers.tsv") as file:
            _, _, center, radius = next(file).split()
        w = h.R(1)
        x, r = h.R(center), h.R(radius)
        values = h.initial(arcs, w, x)
        system = h.reduction(w)
        h.certify(x, r, values, system, w, -1)
        with self.assertRaises(AssertionError):
            h.certify(x, r, values, system, w, 1)
        with self.assertRaises(AssertionError):
            h.initial(arcs, w, x + r)


if __name__ == "__main__":
    unittest.main()
