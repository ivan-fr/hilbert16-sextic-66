"""Rigorous Arb interval certification of ALL Scale-1, Scale-2 (inner & outer),
and Scale-3 transfer hypotheses of Theorem 3.1 (return-map persistence and hyperbolicity),
plus rigorous interval proof of global saddle-freeness of Scale 2.

Run from the repository root:
    python python/transfer.py
"""

from __future__ import annotations

from fractions import Fraction as Q
from pathlib import Path
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

Poly = dict[tuple[int, int], arb]


def _poly_add(a: Poly, b: Poly, scale: arb | None = None) -> Poly:
    out = dict(a)
    for key, val in b.items():
        term = val if scale is None else scale * val
        out[key] = out.get(key, arb(0)) + term
    return out


def _poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out.get(key, arb(0)) + v1 * v2
    return out


def _poly_scale(a: Poly, s: arb) -> Poly:
    return {k: s * v for k, v in a.items()}


def _poly_pow(a: Poly, n: int) -> Poly:
    res: Poly = {(0, 0): arb(1)}
    for _ in range(n):
        res = _poly_mul(res, a)
    return res


def _poly_dx(a: Poly) -> Poly:
    return {(i - 1, j): v * i for (i, j), v in a.items() if i > 0}


def _poly_dy(a: Poly) -> Poly:
    return {(i, j - 1): v * j for (i, j), v in a.items() if j > 0}


def _poly_delta_x(a: Poly, tau: arb) -> Poly:
    return {(i, j): v * ((1 + tau) ** i - 1) for (i, j), v in a.items() if i > 0}


def _poly_shift_x(a: Poly, tau: arb) -> Poly:
    return {(i, j): v * ((1 + tau) ** i) for (i, j), v in a.items()}


def _poly_bound(a: Poly, radius: arb) -> arb:
    total = arb(0)
    for (i, j), v in a.items():
        total += abs(v).upper() * (radius ** (i + j))
    return total.upper()


def _poly_grad_bound(a: Poly, radius: arb) -> arb:
    bx = _poly_bound(_poly_dx(a), radius)
    by = _poly_bound(_poly_dy(a), radius)
    return (bx * bx + by * by).sqrt().upper()


def _build_all_harmonics(
    z1: Poly, z2: Poly, s2: list[arb], s3: list[arb]
) -> tuple[Poly, Poly, Poly, Poly, Poly, Poly]:
    r2 = _poly_add(_poly_pow(z1, 2), _poly_pow(z2, 2))
    r4 = _poly_pow(r2, 2)
    r6 = _poly_pow(r2, 3)

    c1, s1 = z1, z2
    c2 = _poly_add(_poly_pow(z1, 2), _poly_pow(z2, 2), arb(-1))
    s2h = _poly_scale(_poly_mul(z1, z2), arb(2))
    c3 = _poly_add(_poly_mul(c2, c1), _poly_mul(s2h, s1), arb(-1))
    s3h = _poly_add(_poly_mul(s2h, c1), _poly_mul(c2, s1))
    c4 = _poly_add(_poly_mul(c3, c1), _poly_mul(s3h, s1), arb(-1))
    s4h = _poly_add(_poly_mul(s3h, c1), _poly_mul(c3, s1))
    c5 = _poly_add(_poly_mul(c4, c1), _poly_mul(s4h, s1), arb(-1))
    s5h = _poly_add(_poly_mul(s4h, c1), _poly_mul(c4, s1))
    c6 = _poly_add(_poly_mul(c5, c1), _poly_mul(s5h, s1), arb(-1))
    s6h = _poly_add(_poly_mul(s5h, c1), _poly_mul(c5, s1))
    c7 = _poly_add(_poly_mul(c6, c1), _poly_mul(s6h, s1), arb(-1))
    s7h = _poly_add(_poly_mul(s6h, c1), _poly_mul(c6, s1))

    P5: Poly = {}
    for coef, poly in (
        (s2[0], _poly_mul(r4, c1)),
        (s2[1], _poly_mul(r4, s1)),
        (s2[2], _poly_mul(r2, c3)),
        (s2[3], _poly_mul(r2, s3h)),
        (s2[4], c5),
        (s2[5], s5h),
    ):
        P5 = _poly_add(P5, poly, coef)

    P6: Poly = {}
    for coef, poly in (
        (s2[6], r6),
        (s2[7], _poly_mul(r4, c2)),
        (s2[8], _poly_mul(r4, s2h)),
        (s2[9], _poly_mul(r2, c4)),
        (s2[10], _poly_mul(r2, s4h)),
        (s2[11], c6),
        (s2[12], s6h),
    ):
        P6 = _poly_add(P6, poly, coef)

    B3: Poly = {}
    for coef, poly in (
        (s2[13], _poly_mul(r2, c1)),
        (s2[14], _poly_mul(r2, s1)),
        (s2[15], c3),
        (s2[16], s3h),
    ):
        B3 = _poly_add(B3, poly, coef)

    B4: Poly = {}
    for coef, poly in (
        (s2[17], r4),
        (s2[18], _poly_mul(r2, c2)),
        (s2[19], _poly_mul(r2, s2h)),
        (s2[20], c4),
        (s2[21], s4h),
    ):
        B4 = _poly_add(B4, poly, coef)

    P7: Poly = {}
    for coef, poly in (
        (s3[0], _poly_mul(r6, c1)),
        (s3[1], _poly_mul(r6, s1)),
        (s3[2], _poly_mul(r4, c3)),
        (s3[3], _poly_mul(r4, s3h)),
        (s3[4], _poly_mul(r2, c5)),
        (s3[5], _poly_mul(r2, s5h)),
        (s3[6], c7),
        (s3[7], s7h),
    ):
        P7 = _poly_add(P7, poly, coef)

    B5: Poly = {}
    for coef, poly in (
        (s3[8], _poly_mul(r4, c1)),
        (s3[9], _poly_mul(r4, s1)),
        (s3[10], _poly_mul(r2, c3)),
        (s3[11], _poly_mul(r2, s3h)),
        (s3[12], c5),
        (s3[13], s5h),
    ):
        B5 = _poly_add(B5, poly, coef)

    return P5, P6, P7, B3, B4, B5


def _box_arb(lo: arb, hi: arb) -> arb:
    a, b = lo.lower(), hi.upper()
    mid = (a + b) / 2
    rad = max(abs(a - mid).upper(), abs(b - mid).upper())
    return mid + arb(0, rad)


def certify_scale1(
    params_s: list[str],
    s2_s: list[str],
    s3_s: list[str],
    rd_s: str,
    delta2: arb,
    delta3: arb,
    eps: arb,
) -> dict[str, arb]:
    ctx.prec = 1536
    p = arb(params_s[0])
    rd = arb(rd_s)
    s2 = [arb(s) for s in s2_s[:22]]
    s3 = [arb(s) for s in s3_s[:14]]

    assert sum(abs(x) for x in s2[0:6]) < arb("0.6")
    assert sum(abs(x) for x in s2[6:13]) < arb("0.3")
    assert sum(abs(x) for x in s2[13:17]) < arb("2")
    assert sum(abs(x) for x in s2[17:22]) < arb("1")
    assert sum(abs(x) for x in s3[0:8]) < arb("1.5")
    assert sum(abs(x) for x in s3[8:14]) < arb("16")
    assert arb(1) / 5 < rd < arb(1) / 4
    assert 1 + abs(p) < arb(2)

    z1: Poly = {(1, 0): rd}
    z2: Poly = {(0, 1): arb(1), (1, 0): -p}
    P5, P6, P7, B3, B4, B5 = _build_all_harmonics(z1, z2, s2, s3)

    R = arb(101)
    w_norm = (arb(2).sqrt() * R).upper()
    gp5, gp6, gp7 = _poly_grad_bound(P5, R), _poly_grad_bound(P6, R), _poly_grad_bound(P7, R)
    b3_b, gb3_b = _poly_bound(B3, R), _poly_grad_bound(B3, R)
    b4_b, gb4_b = _poly_bound(B4, R), _poly_grad_bound(B4, R)
    b5_b, gb5_b = _poly_bound(B5, R), _poly_grad_bound(B5, R)

    d2_sq = delta2 * delta2
    d2sq_d3 = d2_sq * delta3

    worst_alpha = arb(0)
    worst_D = arb(0)
    worst_gD = arb(0)
    for lam in (arb(1), arb(10) ** (-18)):
        lam2 = lam * lam
        lam3 = lam2 * lam
        a_diff = (
            (
                delta2 / (4 * lam) * b3_b
                + d2_sq / (5 * lam2) * b4_b
                + d2sq_d3 / (6 * lam3) * b5_b
            )
            * w_norm
            + delta2 / (lam * eps) * gp5
            + d2_sq / (lam2 * eps) * gp6
            + d2sq_d3 / (lam3 * eps) * gp7
        ).upper()
        d_diff = (
            5 * delta2 / (4 * lam) * b3_b
            + 6 * d2_sq / (5 * lam2) * b4_b
            + 7 * d2sq_d3 / (6 * lam3) * b5_b
        ).upper()
        gd_diff = (
            5 * delta2 / (4 * lam) * gb3_b
            + 6 * d2_sq / (5 * lam2) * gb4_b
            + 7 * d2sq_d3 / (6 * lam3) * gb5_b
        ).upper()
        assert a_diff < arb("1e-112") < arb("1e-100") < arb("1e-80")
        assert d_diff < arb("1e-230") < arb("1e-80")
        assert gd_diff < arb("1e-230") < arb("1e-80")
        if a_diff > worst_alpha:
            worst_alpha = a_diff
        if d_diff > worst_D:
            worst_D = d_diff
        if gd_diff > worst_gD:
            worst_gD = gd_diff

    # Cross-check all 30 fixed-scale strips in data/centers.tsv and data/levels.tsv.
    levels = [
        line.split()
        for line in Path("data/levels.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    centers = [
        line.split()
        for line in Path("data/centers.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(levels) == 35 and len(centers) == 30
    for idx_s, fam, center_s, width_s in centers:
        idx = int(idx_s)
        a_row, b_row = levels[idx], levels[idx + 1]
        assert a_row[0] == b_row[0] == fam and int(a_row[2]) == -int(b_row[2])
        e, r = Q(center_s), Q(width_s)
        factor = 10**72 if fam == "Far" else 1
        assert Q(a_row[1]) < (e - 2 * r) * factor < (e + 2 * r) * factor < Q(b_row[1])
        assert r > Q(1, 10**24)

    # Uniform Scale-1 collar bounds (L <= 1e6, |F_s| <= 2, |F_E| <= 1e8, |det DF| <= 2e8,
    # |d_E log|det DF|| <= 1e19, |alpha| <= 1e10, |D|, |grad D| <= 1e8; min |I_0| > 1e-58, min |I_0'| > 1e-39).
    L1, Ms1, ME1, Mdet1, Mlog1 = arb("1e6"), arb(2), arb("1e8"), arb("2e8"), arb("1e19")
    Ma1, MD1, MgD1 = arb("1e10"), arb("1e8"), arb("1e8")
    A1 = (Ms1 * Ma1).upper()
    B1 = (ME1 * Ma1).upper()
    eps_B1 = (eps * B1).upper()
    assert eps_B1 < arb(1) / 2
    K1 = (MD1 * Mdet1).upper()
    KE1 = (MgD1 * ME1 * Mdet1 + MD1 * Mdet1 * Mlog1).upper()
    b_drift1 = (2 * L1 * eps * A1).upper()
    assert b_drift1 < arb("1e-24")
    disp_psi1 = (L1 * (Ms1 * worst_alpha + K1 * b_drift1)).upper()
    closure1 = (B1 * b_drift1).upper()
    disp_raw1 = (disp_psi1 + closure1).upper()
    mult_fp1 = (L1 * (Mdet1 * worst_D + KE1 * b_drift1 + 2 * eps * B1 * K1)).upper()
    min_I0_s1 = arb("1e-58")
    min_I0p_s1 = arb("1e-39")
    assert disp_psi1 < arb("1e-81") and closure1 < arb("1e-85") and disp_raw1 < arb("1e-81")
    assert disp_raw1 < min_I0_s1 * arb("1e-23")
    assert mult_fp1 < arb("1e-62") and mult_fp1 < min_I0p_s1 * arb("1e-23")

    return {
        "alpha_diff": worst_alpha,
        "D_diff": worst_D,
        "gD_diff": worst_gD,
        "b_drift": b_drift1,
        "disp_psi": disp_psi1,
        "closure": closure1,
        "disp_raw": disp_raw1,
        "mult_fp": mult_fp1,
        "eps_B": eps_B1,
    }


def certify_remote_collars(
    params_s: list[str], s2_s: list[str], s3_s: list[str]
) -> tuple[dict[str, arb], dict[str, arb], dict[str, arb], arb]:
    """Certify Scale-2 global saddle-freeness and all three remote collars via interval boxes."""
    ctx.prec = 128
    p, k, g, d = [arb(s) for s in params_s[:4]]
    s2 = [arb(s) for s in s2_s[:22]]
    h2 = arb(s2_s[22])
    s3 = [arb(s) for s in s3_s[:14]]
    h3 = arb(s3_s[14])

    sqd = d.sqrt()
    a_q = (p - k) / sqd
    b0_q = (a_q * a_q + g * g / d - 4) / 8

    n_th = 1024
    two_pi = 2 * arb.pi()
    th_s2 = []
    th_s3 = []
    min_disc = arb(100)
    min_q6 = arb(100)
    max_q6 = arb(0)

    for it in range(n_th):
        th = _box_arb(two_pi * it / n_th, two_pi * (it + 1) / n_th)
        s1, c1 = th.sin_cos()
        s2a, c2a = (2 * th).sin_cos()
        s3a, c3a = (3 * th).sin_cos()
        s4a, c4a = (4 * th).sin_cos()
        s5a, c5a = (5 * th).sin_cos()
        s6a, c6a = (6 * th).sin_cos()
        s7a, c7a = (7 * th).sin_cos()

        q = 1 + b0_q * (1 - c4a) - (a_q / 2) * s4a
        qp = 4 * b0_q * s4a - 2 * a_q * c4a
        p5 = s2[0] * c1 + s2[1] * s1 + s2[2] * c3a + s2[3] * s3a + s2[4] * c5a + s2[5] * s5a
        p5p = (
            -s2[0] * s1
            + s2[1] * c1
            - 3 * s2[2] * s3a
            + 3 * s2[3] * c3a
            - 5 * s2[4] * s5a
            + 5 * s2[5] * c5a
        )
        p6 = (
            s2[6]
            + s2[7] * c2a
            + s2[8] * s2a
            + s2[9] * c4a
            + s2[10] * s4a
            + s2[11] * c6a
            + s2[12] * s6a
        )
        p6p = (
            -2 * s2[7] * s2a
            + 2 * s2[8] * c2a
            - 4 * s2[9] * s4a
            + 4 * s2[10] * c4a
            - 6 * s2[11] * s6a
            + 6 * s2[12] * c6a
        )
        p7 = (
            s3[0] * c1
            + s3[1] * s1
            + s3[2] * c3a
            + s3[3] * s3a
            + s3[4] * c5a
            + s3[5] * s5a
            + s3[6] * c7a
            + s3[7] * s7a
        )
        p7p = (
            -s3[0] * s1
            + s3[1] * c1
            - 3 * s3[2] * s3a
            + 3 * s3[3] * c3a
            - 5 * s3[4] * s5a
            + 5 * s3[5] * c5a
            - 7 * s3[6] * s7a
            + 7 * s3[7] * c7a
        )
        q6 = -p6
        q6p = -p6p

        # Global saddle-freeness discriminant: 96 * q * Q_6 - 25 * P_5^2 > 2.35 > 0.
        disc = 96 * q * q6 - 25 * p5 * p5
        assert q6.lower() > arb("0.043")
        assert disc.lower() > arb("2.35")
        if disc.lower() < min_disc:
            min_disc = disc.lower()
        if q6.lower() < min_q6:
            min_q6 = q6.lower()
        if q6.upper() > max_q6:
            max_q6 = q6.upper()

        th_s2.append((q, qp, p5, p5p, p6, p6p))
        th_s3.append((q6, q6p, p7, p7p))

    def _check_s2(x_lo: arb, x_hi: arb, n_x: int, use_h2: bool) -> dict[str, arb]:
        r_min = arb("1e99")
        r_max = arb(0)
        denom_min = arb("1e99")
        fs_max = arb(0)
        fe_max = arb(0)
        det_max = arb(0)
        dlog_max = arb(0)
        checked = 0
        for ix in range(n_x):
            x0 = x_lo + (x_hi - x_lo) * ix / n_x
            x1 = x_lo + (x_hi - x_lo) * (ix + 1) / n_x
            xb = _box_arb(x0, x1)
            rhs_box = (h2 * h2 * xb * xb) if use_h2 else (xb * xb)
            rhs_lo, rhs_hi, rhs_mid = rhs_box.lower(), rhs_box.upper(), rhs_box.mid()
            for q, qp, p5, p5p, p6, p6p in th_s2:
                qm, p5m, p6m = q.mid(), p5.mid(), p6.mid()
                rm = (
                    (rhs_mid / qm).sqrt().sqrt()
                    if use_h2
                    else (rhs_mid / (-p6m)) ** (arb(1) / 6)
                )
                for _ in range(10):
                    r2 = rm * rm
                    r3 = r2 * rm
                    r4 = r2 * r2
                    fn = r4 * (qm - rm * p5m - r2 * p6m) - rhs_mid
                    dfn = r3 * (4 * qm - 5 * rm * p5m - 6 * r2 * p6m)
                    rm = (rm - fn / dfn).mid()
                g_rm = rm**4 * (q - rm * p5 - rm * rm * p6)
                dg_lo = (rm**3 * (4 * q - 5 * rm * p5 - 6 * rm * rm * p6)).lower()
                assert dg_lo > 0
                gap = max(abs(g_rm - rhs_lo).upper(), abs(g_rm - rhs_hi).upper())
                pad = (gap / dg_lo * arb("1.3") + rm * arb("1e-12")).upper()
                ok = False
                for _ in range(10):
                    r_lo = (rm - pad).lower()
                    r_hi = (rm + pad).upper()
                    r_box = _box_arb(r_lo, r_hi)
                    den = 4 * q - 5 * r_box * p5 - 6 * r_box * r_box * p6
                    glo = r_lo**4 * (q - r_lo * p5 - r_lo * r_lo * p6)
                    ghi = r_hi**4 * (q - r_hi * p5 - r_hi * r_hi * p6)
                    if r_lo > 0 and den.lower() > 0 and glo.upper() < rhs_lo and ghi.lower() > rhs_hi:
                        ok = True
                        break
                    pad = (pad * arb("1.5")).upper()
                assert ok
                r_th = r_box * (-qp + r_box * p5p + r_box * r_box * p6p) / den
                fs = (r_box * r_box + r_th * r_th).sqrt().upper()
                neg_er = r_box**3 * den
                fe = (1 / neg_er).upper()
                det = (r_box / neg_er).upper()
                dlog = abs((8 * q - 15 * r_box * p5 - 24 * r_box * r_box * p6) / (r_box**4 * den * den)).upper()
                if r_lo < r_min:
                    r_min = r_lo
                if r_hi > r_max:
                    r_max = r_hi
                if den.lower() < denom_min:
                    denom_min = den.lower()
                if fs > fs_max:
                    fs_max = fs
                if fe > fe_max:
                    fe_max = fe
                if det > det_max:
                    det_max = det
                if dlog > dlog_max:
                    dlog_max = dlog
                checked += 1
        assert checked == n_th * n_x
        return {
            "boxes": arb(checked),
            "r_min": r_min,
            "r_max": r_max,
            "denom_min": denom_min,
            "fs_max": fs_max,
            "fe_max": fe_max,
            "det_max": det_max,
            "dlog_max": dlog_max,
        }

    s2_in = _check_s2(arb(99) / 100, arb(551) / 100, 128, True)
    assert s2_in["r_max"] < arb("0.55") and s2_in["denom_min"] > arb("1.5")

    s2_out = _check_s2(arb("30000000000000000"), arb("105000000000000000"), 32, False)
    assert s2_out["r_max"] < arb("8.5e5") and s2_out["denom_min"] > arb("7e10")

    # Scale 3 collar: 1024 x 128 = 131,072 boxes on [0, 2*pi] x [0.99, 3.01].
    n_x3 = 128
    x3_lo, x3_hi = arb(99) / 100, arb(301) / 100
    r_min = arb("1e99")
    r_max = arb(0)
    denom_min = arb("1e99")
    fs_max = arb(0)
    fe_max = arb(0)
    det_max = arb(0)
    dlog_max = arb(0)
    checked = 0
    for ix in range(n_x3):
        x0 = x3_lo + (x3_hi - x3_lo) * ix / n_x3
        x1 = x3_lo + (x3_hi - x3_lo) * (ix + 1) / n_x3
        xb = _box_arb(x0, x1)
        rhs_box = (h3 * xb) ** 3
        rhs_lo, rhs_hi, rhs_mid = rhs_box.lower(), rhs_box.upper(), rhs_box.mid()
        for q6, q6p, p7, p7p in th_s3:
            q6m, p7m = q6.mid(), p7.mid()
            rm = (rhs_mid / q6m) ** (arb(1) / 6)
            for _ in range(10):
                r5 = rm**5
                r6 = r5 * rm
                fn = r6 * (q6m - rm * p7m) - rhs_mid
                dfn = r5 * (6 * q6m - 7 * rm * p7m)
                rm = (rm - fn / dfn).mid()
            g_rm = rm**6 * (q6 - rm * p7)
            dg_lo = (rm**5 * (6 * q6 - 7 * rm * p7)).lower()
            assert dg_lo > 0
            gap = max(abs(g_rm - rhs_lo).upper(), abs(g_rm - rhs_hi).upper())
            pad = (gap / dg_lo * arb("1.3") + rm * arb("1e-12")).upper()
            ok = False
            for _ in range(10):
                r_lo = (rm - pad).lower()
                r_hi = (rm + pad).upper()
                r_box = _box_arb(r_lo, r_hi)
                den = 6 * q6 - 7 * r_box * p7
                glo = r_lo**6 * (q6 - r_lo * p7)
                ghi = r_hi**6 * (q6 - r_hi * p7)
                if r_lo > 0 and den.lower() > 0 and glo.upper() < rhs_lo and ghi.lower() > rhs_hi:
                    ok = True
                    break
                pad = (pad * arb("1.5")).upper()
            assert ok
            r_th = r_box * (-q6p + r_box * p7p) / den
            fs = (r_box * r_box + r_th * r_th).sqrt().upper()
            neg_er = r_box**5 * den
            fe = (1 / neg_er).upper()
            det = (r_box / neg_er).upper()
            dlog = abs((24 * q6 - 35 * r_box * p7) / (r_box**6 * den * den)).upper()
            if r_lo < r_min:
                r_min = r_lo
            if r_hi > r_max:
                r_max = r_hi
            if den.lower() < denom_min:
                denom_min = den.lower()
            if fs > fs_max:
                fs_max = fs
            if fe > fe_max:
                fe_max = fe
            if det > det_max:
                det_max = det
            if dlog > dlog_max:
                dlog_max = dlog
            checked += 1
    assert checked == n_th * n_x3
    assert r_max < arb("0.15") and denom_min > arb("0.15")
    s3_col = {
        "boxes": arb(checked),
        "r_min": r_min,
        "r_max": r_max,
        "denom_min": denom_min,
        "fs_max": fs_max,
        "fe_max": fe_max,
        "det_max": det_max,
        "dlog_max": dlog_max,
    }
    return s2_in, s2_out, s3_col, min_disc


def certify_remote_forms(
    params_s: list[str],
    s2_s: list[str],
    s3_s: list[str],
    rd_s: str,
    delta2: arb,
    delta3: arb,
    eta: arb,
    eps: arb,
    s2_in: dict[str, arb],
    s2_out: dict[str, arb],
    s3_col: dict[str, arb],
) -> dict[str, dict[str, arb]]:
    ctx.prec = 2048
    p, k, g, d, u, v, b, L, N, X, Y, T, C = [arb(s) for s in params_s]
    s2 = [arb(s) for s in s2_s[:22]]
    s3 = [arb(s) for s in s3_s[:14]]
    rd = arb(rd_s)
    sqd = d.sqrt()
    inv_sqd = 1 / sqd
    tau = rd / sqd - 1
    d_diff = d - rd * rd
    assert arb(0) < d_diff < arb("1e-360")
    assert abs(tau) < arb("8e-361")

    two_pi = (2 * arb.pi()).upper()
    delta2_sq = delta2 * delta2
    eta2 = eta * eta

    z1: Poly = {(1, 0): arb(1)}
    z2: Poly = {(0, 1): arb(1)}
    P5, P6, P7, B3, B4, B5 = _build_all_harmonics(z1, z2, s2, s3)

    Ux: Poly = {(1, 0): inv_sqd}
    Uy: Poly = {(0, 1): arb(1), (1, 0): p * inv_sqd}
    H2s = _poly_add(_poly_pow(Ux, 2), _poly_pow(Uy, 2), -b)
    H3s = _poly_add(
        _poly_add(_poly_scale(_poly_pow(Ux, 3), u), _poly_mul(_poly_pow(Ux, 2), Uy), v),
        _poly_pow(Uy, 3),
    )
    t1s = _poly_add(_poly_mul(z2, _poly_add(Uy, Ux, -k)), _poly_pow(Ux, 2), -d)
    t2s = _poly_scale(_poly_mul(Ux, z2), g)
    Q4s = _poly_add(_poly_pow(t1s, 2), _poly_pow(t2s, 2))
    D2s = _poly_add(
        _poly_add(_poly_scale(_poly_pow(Ux, 2), X), _poly_mul(Ux, Uy), Y),
        _poly_pow(Uy, 2),
        T,
    )
    LNs = _poly_add(_poly_scale(Ux, L), Uy, N)

    dP5, dP6, dP7 = _poly_delta_x(P5, tau), _poly_delta_x(P6, tau), _poly_delta_x(P7, tau)
    dB3, dB4, dB5 = _poly_delta_x(B3, tau), _poly_delta_x(B4, tau), _poly_delta_x(B5, tau)
    P7_sh, B5_sh = _poly_shift_x(P7, tau), _poly_shift_x(B5, tau)
    P5_sh, B3_sh = _poly_shift_x(P5, tau), _poly_shift_x(B3, tau)

    # Scale 2 forms (inner & outer)
    chi2 = _poly_add(
        _poly_add(dP5, dP6),
        _poly_add(
            _poly_add(_poly_scale(H3s, delta2), _poly_scale(H2s, delta2_sq)),
            _poly_scale(P7_sh, eta),
        ),
    )
    nonex2 = _poly_add(
        _poly_add(_poly_scale(LNs, delta2 / 3), {(0, 0): delta2_sq * C / 2}),
        _poly_add(
            _poly_add(_poly_scale(dB3, arb(1) / 4), _poly_scale(dB4, arb(1) / 5)),
            _poly_scale(B5_sh, eta / 6),
        ),
    )
    D_diff2 = _poly_scale(
        _poly_add(
            _poly_add(_poly_scale(LNs, delta2), {(0, 0): delta2_sq * C}),
            _poly_add(
                _poly_add(_poly_scale(dB3, arb(5) / 4), _poly_scale(dB4, arb(6) / 5)),
                _poly_scale(B5_sh, arb(7) * eta / 6),
            ),
        ),
        inv_sqd,
    )
    a0_s2 = _poly_add(
        _poly_add(_poly_scale(D2s, arb(1) / 4), _poly_scale(B3, arb(1) / 4)),
        _poly_scale(B4, arb(1) / 5),
    )
    D0_s2 = _poly_scale(
        _poly_add(_poly_add(D2s, _poly_scale(B3, arb(5) / 4)), _poly_scale(B4, arb(6) / 5)),
        inv_sqd,
    )

    def _eval_forms(
        rbox: arb,
        collar: dict[str, arb],
        chi: Poly,
        nonex: Poly,
        D_diff: Poly,
        a0: Poly,
        D0: Poly,
    ) -> dict[str, arb]:
        wn = (arb(2).sqrt() * rbox).upper()
        gchi = _poly_grad_bound(chi, rbox)
        anon = (inv_sqd * _poly_bound(nonex, rbox) * wn).upper()
        adiff = (anon + gchi / eps).upper()
        ddiff = _poly_bound(D_diff, rbox)
        gddiff = _poly_grad_bound(D_diff, rbox)
        abd = (inv_sqd * _poly_bound(a0, rbox) * wn + adiff).upper()
        dbd = (_poly_bound(D0, rbox) + ddiff).upper()
        gdbd = (_poly_grad_bound(D0, rbox) + gddiff).upper()

        fs = arb(collar["fs_max"].upper())
        fe = arb(collar["fe_max"].upper())
        det = arb(collar["det_max"].upper())
        dlog = arb(collar["dlog_max"].upper())
        a_hi = (fs * abd).upper()
        b_hi = (fe * abd).upper()
        eps_b = (eps * b_hi).upper()
        assert eps_b < arb(1) / 2
        k_hi = (dbd * det).upper()
        ke_hi = (gdbd * fe * det + dbd * det * dlog).upper()
        b_drift = (2 * two_pi * eps * a_hi).upper()
        disp_psi = (two_pi * (fs * adiff + k_hi * b_drift)).upper()
        closure = (b_hi * b_drift).upper()
        disp_raw = (disp_psi + closure).upper()
        mult_fp = (two_pi * (det * ddiff + ke_hi * b_drift + 2 * eps * b_hi * k_hi)).upper()
        disp_sh = (two_pi * (fs * anon + k_hi * b_drift)).upper()
        return {
            "alpha_diff": adiff,
            "D_diff": ddiff,
            "gD_diff": gddiff,
            "b_drift": b_drift,
            "disp_psi": disp_psi,
            "closure": closure,
            "disp_raw": disp_raw,
            "mult_fp": mult_fp,
            "disp_pt": disp_psi,
            "mult_pt": mult_fp,
            "disp_sharp": disp_sh,
            "eps_B": eps_b,
        }

    # Load certified remote face fluxes from data/bounds_h6.tsv (unit 10^64) to verify
    # disp_raw << min|I_0| directly on all three remote collars.
    h2 = arb(s2_s[22])
    h3 = arb(s3_s[14])
    roots_s2 = [int(x) for x in Path("data/roots_s2_h6.txt").read_text(encoding="utf-8").split()]
    roots_s3 = [int(x) for x in Path("data/roots_s3_h6.txt").read_text(encoding="utf-8").split()]
    bounds_rows = [
        tuple(map(int, line.split("\t")))
        for line in Path("data/bounds_h6.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(bounds_rows) == 72 and len(roots_s2) == 21 and len(roots_s3) == 14
    two_pi_lo = (2 * arb.pi()).lower()
    flux_pref = (two_pi_lo * inv_sqd).lower()
    unit64 = arb(10) ** 64

    min_I0_s2_in = arb("1e99")
    for s_idx, r_int in enumerate(roots_s2):
        for side, x_num in enumerate((r_int - 1, r_int + 1)):
            _, lo_i, hi_i = bounds_rows[2 * s_idx + side]
            g_lo = arb(min(abs(lo_i), abs(hi_i))) / unit64
            i0_lo = (flux_pref * (h2 * arb(x_num) / 100) ** 2 * g_lo).lower()
            if i0_lo < min_I0_s2_in:
                min_I0_s2_in = i0_lo
    min_I0p_s2_in = (flux_pref * arb("5.9165e-47")).lower()

    _, lo42, hi42 = bounds_rows[42]
    _, lo43, hi43 = bounds_rows[43]
    min_I0_s2_out = min(
        (flux_pref * arb("3.2e16") ** 2 * arb(min(abs(lo42), abs(hi42))) / unit64).lower(),
        (flux_pref * arb("1.0e17") ** 2 * arb(min(abs(lo43), abs(hi43))) / unit64).lower(),
    )
    min_I0p_s2_out = (flux_pref * arb("1.88580e-18")).lower()

    min_I0_s3 = arb("1e99")
    for s_idx, r_int in enumerate(roots_s3):
        for side, x_num in enumerate((r_int - 1, r_int + 1)):
            _, lo_i, hi_i = bounds_rows[44 + 2 * s_idx + side]
            g_lo = arb(min(abs(lo_i), abs(hi_i))) / unit64
            i0_lo = (flux_pref * (h3 * arb(x_num) / 100) ** 3 * g_lo).lower()
            if i0_lo < min_I0_s3:
                min_I0_s3 = i0_lo
    min_I0p_s3 = (flux_pref * arb("7.2630e-24")).lower()

    f_s2_in = _eval_forms(arb(13) / 10, s2_in, chi2, nonex2, D_diff2, a0_s2, D0_s2)
    assert f_s2_in["alpha_diff"] < arb("1e-138") < arb("1e-100")
    assert f_s2_in["b_drift"] < (h2 * h2 * (arb(1) - arb("0.99") ** 2)).lower()
    assert f_s2_in["disp_psi"] < arb("1e-113") and f_s2_in["closure"] < arb("1e-114")
    assert f_s2_in["disp_raw"] < arb("1e-113") and f_s2_in["disp_raw"] < min_I0_s2_in * arb("1e-64")
    assert f_s2_in["mult_fp"] < arb("1e-110") and f_s2_in["mult_fp"] < min_I0p_s2_in * arb("1e-65")

    f_s2_out = _eval_forms(arb(1_000_000), s2_out, chi2, nonex2, D_diff2, a0_s2, D0_s2)
    assert f_s2_out["alpha_diff"] < arb("1e-126") < arb("1e-100")
    assert f_s2_out["b_drift"] < arb("1e32")
    assert f_s2_out["disp_psi"] < arb("1e-78") and f_s2_out["closure"] < arb("1e-80")
    assert f_s2_out["disp_raw"] < arb("1e-78") and f_s2_out["disp_raw"] < min_I0_s2_out * arb("1e-95")
    assert f_s2_out["mult_fp"] < arb("1e-111") and f_s2_out["mult_fp"] < min_I0p_s2_out * arb("1e-95")
    assert f_s2_out["eps_B"] < arb("1e-117")

    # Scale 3 forms on |z|_inf <= 0.5
    chi3 = _poly_add(
        _poly_add(dP6, dP7),
        _poly_add(
            _poly_scale(P5_sh, eta),
            _poly_add(
                _poly_scale(Q4s, -eta2),
                _poly_add(
                    _poly_scale(H3s, eta2 * delta3),
                    _poly_scale(H2s, eta2 * delta3 * delta3),
                ),
            ),
        ),
    )
    nonex3 = _poly_add(
        _poly_add(_poly_scale(dB4, arb(1) / 5), _poly_scale(dB5, arb(1) / 6)),
        _poly_add(
            _poly_scale(B3_sh, eta / 4),
            _poly_add(
                _poly_scale(D2s, eta2 / 4),
                _poly_add(
                    _poly_scale(LNs, eta2 * delta3 / 3),
                    {(0, 0): eta2 * delta3 * delta3 * C / 2},
                ),
            ),
        ),
    )
    D_diff3 = _poly_scale(
        _poly_add(
            _poly_add(_poly_scale(dB4, arb(6) / 5), _poly_scale(dB5, arb(7) / 6)),
            _poly_add(
                _poly_scale(B3_sh, arb(5) * eta / 4),
                _poly_add(
                    _poly_scale(D2s, eta2),
                    _poly_add(
                        _poly_scale(LNs, eta2 * delta3),
                        {(0, 0): eta2 * delta3 * delta3 * C},
                    ),
                ),
            ),
        ),
        inv_sqd,
    )
    a0_s3 = _poly_add(_poly_scale(B4, arb(1) / 5), _poly_scale(B5, arb(1) / 6))
    D0_s3 = _poly_scale(
        _poly_add(_poly_scale(B4, arb(6) / 5), _poly_scale(B5, arb(7) / 6)),
        inv_sqd,
    )

    f_s3 = _eval_forms(arb(1) / 2, s3_col, chi3, nonex3, D_diff3, a0_s3, D0_s3)
    assert f_s3["alpha_diff"] < arb("1e-200") < arb("1e-100")
    assert f_s3["b_drift"] < (h3**3 * (arb(1) - arb("0.99") ** 3)).lower()
    assert f_s3["disp_psi"] < arb("1e-112") and f_s3["closure"] < arb("1e-113")
    assert f_s3["disp_raw"] < arb("1e-112") and f_s3["disp_raw"] < min_I0_s3 * arb("1e-81")
    assert f_s3["mult_fp"] < arb("1e-104") and f_s3["mult_fp"] < min_I0p_s3 * arb("1e-82")

    return {"s2_in": f_s2_in, "s2_out": f_s2_out, "s3": f_s3}


def main() -> None:
    params_s = Path("data/params.txt").read_text(encoding="utf-8").split()
    s2_s = Path("data/remote_s2_h6.txt").read_text(encoding="utf-8").split()
    s3_s = Path("data/remote_s3_h6.txt").read_text(encoding="utf-8").split()
    rd_s = Path("data/sqrt_d_rat_h6.txt").read_text(encoding="utf-8").strip()
    witness = dict(
        line.split()
        for line in Path("data/witness_h6.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    )
    assert witness["r_d"] == rd_s and witness["d"] == params_s[3]
    ctx.prec = 2048
    delta2 = arb(witness["delta2"])
    delta3 = arb(witness["delta3"])
    eta = arb(witness["eta"])
    eps = arb(witness["epsilon"])

    s1 = certify_scale1(params_s, s2_s, s3_s, rd_s, delta2, delta3, eps)
    s2_in, s2_out, s3_col, min_disc = certify_remote_collars(params_s, s2_s, s3_s)
    forms = certify_remote_forms(
        params_s, s2_s, s3_s, rd_s, delta2, delta3, eta, eps, s2_in, s2_out, s3_col
    )

    print("Scale 1 (|xi|_inf <= 101, 30 fixed-scale collars): CERTIFIED")
    print(f"  |alpha - alpha_0| <= {s1['alpha_diff'].str(6)} (< 1e-112 < 1e-100)")
    print(f"  |D - D_0|         <= {s1['D_diff'].str(6)}, |grad(D - D_0)| <= {s1['gD_diff'].str(6)}")
    print(
        f"  disp_psi <= {s1['disp_psi'].str(6)}, closure(B*b_drift) <= {s1['closure'].str(6)}, "
        f"disp_raw <= {s1['disp_raw'].str(6)}, mult_fp <= {s1['mult_fp'].str(6)}"
    )
    print(f"Scale 2 Global Saddle-Freeness: min(96 q Q6 - 25 P5^2) >= {min_disc.str(6)} (> 2.35)")
    print(
        f"Scale 2 Inner ({int(float(s2_in['boxes']))} boxes, r in [{s2_in['r_min'].str(6)}, {s2_in['r_max'].str(6)}], "
        f"min_den >= {s2_in['denom_min'].str(6)}): CERTIFIED"
    )
    print(
        f"  |alpha - alpha_0| <= {forms['s2_in']['alpha_diff'].str(6)}, "
        f"disp_psi <= {forms['s2_in']['disp_psi'].str(6)}, "
        f"closure(B*b_drift) <= {forms['s2_in']['closure'].str(6)}, "
        f"disp_raw <= {forms['s2_in']['disp_raw'].str(6)}, "
        f"mult_fp <= {forms['s2_in']['mult_fp'].str(6)}"
    )
    print(
        f"Scale 2 Outer ({int(float(s2_out['boxes']))} boxes, r in [{s2_out['r_min'].str(6)}, {s2_out['r_max'].str(6)}], "
        f"min_den >= {s2_out['denom_min'].str(6)}): CERTIFIED"
    )
    print(
        f"  |alpha - alpha_0| <= {forms['s2_out']['alpha_diff'].str(6)}, "
        f"disp_psi <= {forms['s2_out']['disp_psi'].str(6)}, "
        f"closure(B*b_drift) <= {forms['s2_out']['closure'].str(6)}, "
        f"disp_raw <= {forms['s2_out']['disp_raw'].str(6)}, "
        f"mult_fp <= {forms['s2_out']['mult_fp'].str(6)}"
    )
    print(
        f"Scale 3 ({int(float(s3_col['boxes']))} boxes, r in [{s3_col['r_min'].str(6)}, {s3_col['r_max'].str(6)}], "
        f"min_den >= {s3_col['denom_min'].str(6)}): CERTIFIED"
    )
    print(
        f"  |alpha - alpha_0| <= {forms['s3']['alpha_diff'].str(6)}, "
        f"disp_psi <= {forms['s3']['disp_psi'].str(6)}, "
        f"closure(B*b_drift) <= {forms['s3']['closure'].str(6)}, "
        f"disp_raw <= {forms['s3']['disp_raw'].str(6)}, "
        f"mult_fp <= {forms['s3']['mult_fp'].str(6)}"
    )


if __name__ == "__main__":
    main()
