"""Mutation tests for the fixed-scale curve verifier, independent of checksums."""

import gzip
import io
import unittest
from unittest.mock import patch
from python import verify as v


class Tampering(unittest.TestCase):
    def setUp(self):
        with gzip.open("data/arcs.txt.gz", "rt") as f:
            self.a, self.b = map(v.decode, [next(f), next(f)])

    def check_arc(self, arc):
        v.panel(arc, self.b, 0, v.arb(1), v.arb("-8e-6"))

    def test_control(self):
        self.check_arc(self.a)

    def test_polynomial(self):
        self.a[3][2] += v.arb("1e-40")
        with self.assertRaises(AssertionError):
            self.check_arc(self.a)

    def test_vertex(self):
        flag, x, y, poly = self.a
        with self.assertRaises(AssertionError):
            self.check_arc((flag, x, y + v.arb("1e-80"), poly))

    def test_wrong_sign(self):
        with patch(
            "python.verify.open", return_value=io.StringIO("Pocket -8e-6 -1\n"), create=True
        ):
            with self.assertRaises(AssertionError):
                v.main()


if __name__ == "__main__":
    unittest.main()
