"""Unit and rejection tests for 3-scale transfer certification."""

from __future__ import annotations

from pathlib import Path
import unittest
from flint import arb, ctx
from python import transfer


class TransferTests(unittest.TestCase):
    def setUp(self):
        self.params_s = Path("data/params.txt").read_text(encoding="utf-8").split()
        self.s2_s = Path("data/remote_s2_h6.txt").read_text(encoding="utf-8").split()
        self.s3_s = Path("data/remote_s3_h6.txt").read_text(encoding="utf-8").split()
        self.rd_s = Path("data/sqrt_d_rat_h6.txt").read_text(encoding="utf-8").strip()
        ctx.prec = 2048
        self.delta2 = arb("1e-260")
        self.delta3 = arb("1e-580")
        self.eta = arb("1e-320")
        self.eps = arb("1e-120")

    def test_all_three_scales_certify(self):
        s1 = transfer.certify_scale1(
            self.params_s, self.s2_s, self.s3_s, self.rd_s, self.delta2, self.delta3, self.eps
        )
        self.assertTrue(s1["alpha_diff"] < arb("1e-112"))
        self.assertTrue(s1["D_diff"] < arb("1e-230"))
        self.assertTrue(s1["disp_raw"] >= s1["disp_psi"] + s1["closure"] - arb("1e-120"))
        self.assertTrue(s1["disp_psi"] < arb("1e-81"))
        self.assertTrue(s1["closure"] < arb("1e-85"))
        self.assertTrue(s1["disp_raw"] < arb("1e-81"))
        self.assertTrue(s1["mult_fp"] < arb("1e-62"))

        s2_in, s2_out, s3_col, min_disc = transfer.certify_remote_collars(
            self.params_s, self.s2_s, self.s3_s
        )
        self.assertTrue(min_disc > arb("2.35"))
        self.assertEqual(int(float(s2_in["boxes"])), 131072)
        self.assertEqual(int(float(s2_out["boxes"])), 32768)
        self.assertEqual(int(float(s3_col["boxes"])), 131072)

        forms = transfer.certify_remote_forms(
            self.params_s, self.s2_s, self.s3_s, self.rd_s,
            self.delta2, self.delta3, self.eta, self.eps,
            s2_in, s2_out, s3_col,
        )
        self.assertTrue(forms["s2_in"]["alpha_diff"] < arb("1e-138"))
        self.assertTrue(forms["s2_out"]["alpha_diff"] < arb("1e-126"))
        self.assertTrue(forms["s3"]["alpha_diff"] < arb("1e-200"))
        for key, dp_lim, cl_lim, dr_lim, mp_lim in (
            ("s2_in", "1e-113", "1e-114", "1e-113", "1e-110"),
            ("s2_out", "1e-78", "1e-80", "1e-78", "1e-111"),
            ("s3", "1e-112", "1e-113", "1e-112", "1e-104"),
        ):
            f = forms[key]
            self.assertTrue(f["disp_raw"] >= f["disp_psi"] + f["closure"] - arb("1e-200"))
            self.assertTrue(f["disp_raw"] > f["disp_psi"])
            self.assertTrue(f["closure"] > arb(0))
            self.assertTrue(f["disp_psi"] < arb(dp_lim))
            self.assertTrue(f["closure"] < arb(cl_lim))
            self.assertTrue(f["disp_raw"] < arb(dr_lim))
            self.assertTrue(f["mult_fp"] < arb(mp_lim))

    def test_rejects_bad_delta_on_scale1(self):
        with self.assertRaises(AssertionError):
            transfer.certify_scale1(
                self.params_s, self.s2_s, self.s3_s, self.rd_s, arb("1e-100"), self.delta3, self.eps
            )

    def test_rejects_coarse_rd(self):
        s2_in, s2_out, s3_col, _ = transfer.certify_remote_collars(
            self.params_s, self.s2_s, self.s3_s
        )
        with self.assertRaises(AssertionError):
            transfer.certify_remote_forms(
                self.params_s, self.s2_s, self.s3_s, self.rd_s[:50],
                self.delta2, self.delta3, self.eta, self.eps,
                s2_in, s2_out, s3_col,
            )


if __name__ == "__main__":
    unittest.main()
