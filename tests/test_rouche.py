"""Unit tests for the 6,291,456-check 3-domain complex-tile Rouche verifier."""

from __future__ import annotations

from pathlib import Path
import unittest
from python import rouche


class RoucheTests(unittest.TestCase):
    def test_matches_committed_certificates(self):
        res = rouche.certify_all_rouche()
        total = 0
        for fname, exp_checks in [
            ("rouche_s2_h6.tsv", 1_048_576),
            ("rouche_s2_outer_h6.tsv", 1_048_576),
            ("rouche_s3_h6.tsv", 4_194_304),
        ]:
            expected = Path("data", fname).read_text(encoding="utf-8")
            self.assertEqual(rouche.format_rows(res[fname]), expected)
            by_key = {k: (n, d) for k, n, d in res[fname]}
            self.assertEqual(by_key["tiles"], (8192, 1))
            self.assertEqual(by_key["total_checks"], (exp_checks, 1))
            total += exp_checks
        self.assertEqual(total, 6_291_456)


if __name__ == "__main__":
    unittest.main()
