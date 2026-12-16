"""Rejection tests for the 72 remote sextic strip face bounds."""

import unittest
from pathlib import Path
from python.pairs import classify
from python.remote import R, SCALE, check_row, radius_s2_in, radius_s3


class RemoteTests(unittest.TestCase):
    def test_radius_bracketing(self):
        r2 = radius_s2_in(R(1), R(0), R(0))
        self.assertTrue(r2.a < 1 and r2.b > 1)
        r3 = radius_s3(R(1), R(0))
        self.assertTrue(r3.a < 1 and r3.b > 1)
        with self.assertRaises((AssertionError, ValueError)):
            radius_s2_in(R(["0.99", "1.01"]), R(0), R(0))

    def test_tampered_bounds(self):
        row = tuple(
            map(int, Path("data/bounds_h6.tsv").read_text(encoding="utf-8").splitlines()[0].split())
        )
        j, a, b = row
        x = R(a + b) / (2 * SCALE)
        check_row(0, x, row)
        for bad in [(1, a, b), (j, a, b + 1), (j, a + 1, b + 1), (j, -b, -a), (j, 0, 1)]:
            with self.assertRaises(AssertionError):
                check_row(0, x, bad)

    def test_scale_and_remote_classification(self):
        r2a = ("Remote2Inner", 1, 2)
        r2b = ("Remote2Outer", 10, 20)
        r3 = ("Remote3", 1, 2)
        self.assertEqual(classify(r2a, ("Cap", 60, 110)), "scale")
        self.assertEqual(classify(r2a, r3), "scale")
        self.assertEqual(classify(r2a, r2b), "remote")
        with self.assertRaises(ValueError):
            classify(r2a, ("Remote2Inner", 2, 4))


if __name__ == "__main__":
    unittest.main()
