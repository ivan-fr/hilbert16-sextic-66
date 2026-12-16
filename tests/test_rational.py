"""Rejection tests for the purely rational sextic witness over QQ."""

import unittest
from pathlib import Path
from fractions import Fraction as Q
from python import field_rational


class RationalWitnessTests(unittest.TestCase):
    def test_exact_rational_field(self):
        field_rational.check_rational(
            field_rational.read_rational_field(field_rational.rows("field_rational_h6.tsv"))
        )

    def test_bad_sqrt_d_approximation(self):
        r_bad = str(Q(Path("data/sqrt_d_rat_h6.txt").read_text(encoding="utf-8").strip()) + Q("1e-340"))
        with self.assertRaises(AssertionError):
            field_rational.check_rational(
                field_rational.read_rational_field(field_rational.rows("field_rational_h6.tsv")),
                r_str=r_bad,
            )


if __name__ == "__main__":
    unittest.main()
