"""Rejection tests for the 66-cycle sextic explicit certificate."""

import unittest
from fractions import Fraction as Q
from flint import ctx
from python import disk, explicit, field_rational


class ExplicitSexticTests(unittest.TestCase):
    def test_exact_rational_field(self):
        field_rational.check_rational(
            field_rational.read_rational_field(field_rational.rows("field_rational_h6.tsv"))
        )

    def test_coefficient_tampering(self):
        rows = field_rational.rows("field_rational_h6.tsv")
        rows[1][3] = str(int(rows[1][3]) + 1)
        with self.assertRaises(AssertionError):
            field_rational.check_rational(field_rational.read_rational_field(rows))

    def test_duplicate_monomial(self):
        rows = field_rational.rows("field_rational_h6.tsv")
        rows[-1] = rows[1]
        with self.assertRaises(AssertionError):
            field_rational.read_rational_field(rows)

    def test_bad_parameters(self):
        for d2, d3, eta, eps in [
            ("1e-260", "1e-580", "1e-320", "0"),
            ("1e-100", "1e-580", "1e-320", "1e-120"),
            ("1e-260", "1e-500", "1e-320", "1e-120"),
            ("1e-260", "1e-580", "1e-320", "1e-60"),
        ]:
            with self.assertRaises(AssertionError):
                explicit.budgets(Q(d2), Q(d3), Q(eta), Q(eps))

    def test_taylor_tampering(self):
        tab_s2 = [int(a) for _, a, _ in field_rational.rows("taylor_s2_h6.tsv")]
        tab_s2o = [(int(a), int(b)) for _, a, b in field_rational.rows("taylor_s2_outer_h6.tsv")]
        tab_s3 = [int(a) for _, a, _ in field_rational.rows("taylor_s3_h6.tsv")]
        with ctx.workprec(512):
            disk.certify_strips(tab_s2, tab_s2o, tab_s3)
            bad_s2 = list(tab_s2)
            bad_s2[0] += 10**35
            with self.assertRaises(AssertionError):
                disk.certify_strips(bad_s2, tab_s2o, tab_s3)

    def test_overlapping_enlarged_strips(self):
        with self.assertRaises(AssertionError):
            explicit.classification([1, "Pocket", -2, -1, ""], [2, "Outer", -1, 0, ""])


if __name__ == "__main__":
    unittest.main()
