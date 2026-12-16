"""Arb validation on all three remote sextic domains:
  1. Scale 2 Inner: 337-row Taylor table (y = X_*/8, UNIT = 10^80) & 21 inner strips
  2. Scale 2 Outer:   9-row Taylor table (v = X^{-2/3}, UNIT = 10^80) & outer strip #22
  3. Scale 3:       297-row Taylor table (y = X_*/4, UNIT = 10^60) & 14 Scale-3 strips
  4. --faces: Direct 4096-bit Arb radius-bracketing of ALL 72 remote strip faces.

Run from the repository root:
    python python/disk.py --write
    python python/disk.py --outdir /tmp/out
    python python/disk.py
    python python/disk.py --faces
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import sys
from flint import arb, arb_poly, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 4096
N_HALF = N // 2
ORDER_S2 = 336
L_S2 = 2 * ORDER_S2 + 1
UNIT_S2 = 10**80

ORDER_S2O = 8
L_S2O = 2 * ORDER_S2O + 1
UNIT_S2O = 10**80

ORDER_S3 = 296
UNIT_S3 = 10**60

S2_OUTER_X_LO = "32000000000000000"
S2_OUTER_X_HI = "100000000000000000"


def load_inputs():
    p, k, g, d, *_, X, Y, T, _ = map(
        arb, Path("data/params.txt").read_text(encoding="utf-8").split()
    )
    s2 = list(map(arb, Path("data/remote_s2_h6.txt").read_text(encoding="utf-8").split()))
    s3 = list(map(arb, Path("data/remote_s3_h6.txt").read_text(encoding="utf-8").split()))
    assert len(s2) == 23 and len(s3) == 15
    h2, h3 = s2[22], s3[14]
    assert arb("0.032") < h2 < arb("0.033")
    assert arb("0.0020") < h3 < arb("0.0021")
    roots_s2 = [int(x) for x in Path("data/roots_s2_h6.txt").read_text(encoding="utf-8").split()]
    roots_s3 = [int(x) for x in Path("data/roots_s3_h6.txt").read_text(encoding="utf-8").split()]
    assert len(roots_s2) == 21 and len(roots_s3) == 14
    return (
        (p, k, g, d, X, Y, T),
        (s2[0:6], s2[6:13], s2[13:17], s2[17:22], h2),
        (s3[0:8], s3[8:14], h3),
        roots_s2,
        roots_s3,
    )


def _trig_pow_table(prec: int):
    ctx.prec = prec
    dth = arb.pi() / N_HALF
    s, c = dth.sin_cos()
    tab = [(s, c)]
    for _ in range(1, 11):
        s, c = 2 * s * c, c * c - s * s
        tab.append((s, c))
    return tab


def _eval_node(idx: int, tab, base, s2_c, s3_c):
    p, k, g, d, X, Y, T = base
    p5c, p6c, b3c, b4c, _ = s2_c
    p7c, b5c, _ = s3_c
    inv_ds = 1 / d.sqrt()
    s1, c1 = arb(0), arb(1)
    for bit in range(11):
        if idx & (1 << bit):
            sb, cb = tab[bit]
            s1, c1 = s1 * cb + c1 * sb, c1 * cb - s1 * sb
    s2, c2 = 2 * s1 * c1, c1 * c1 - s1 * s1
    s3, c3 = s2 * c1 + c2 * s1, c2 * c1 - s2 * s1
    s4, c4 = 2 * s2 * c2, c2 * c2 - s2 * s2
    s5, c5 = s4 * c1 + c4 * s1, c4 * c1 - s4 * s1
    s6, c6 = 2 * s3 * c3, c3 * c3 - s3 * s3
    s7, c7 = s6 * c1 + c6 * s1, c6 * c1 - s6 * s1
    x = c1 * inv_ds
    y = s1 + p * x
    q = (s1 * (y - k * x) - d * x * x) ** 2 + (g * x * s1) ** 2
    D2 = X * x * x + Y * x * y + T * y * y
    P5 = p5c[0] * c1 + p5c[1] * s1 + p5c[2] * c3 + p5c[3] * s3 + p5c[4] * c5 + p5c[5] * s5
    P6 = (
        p6c[0]
        + p6c[1] * c2
        + p6c[2] * s2
        + p6c[3] * c4
        + p6c[4] * s4
        + p6c[5] * c6
        + p6c[6] * s6
    )
    B3 = b3c[0] * c1 + b3c[1] * s1 + b3c[2] * c3 + b3c[3] * s3
    B4 = b4c[0] + b4c[1] * c2 + b4c[2] * s2 + b4c[3] * c4 + b4c[4] * s4
    P7 = (
        p7c[0] * c1
        + p7c[1] * s1
        + p7c[2] * c3
        + p7c[3] * s3
        + p7c[4] * c5
        + p7c[5] * s5
        + p7c[6] * c7
        + p7c[7] * s7
    )
    B5 = b5c[0] * c1 + b5c[1] * s1 + b5c[2] * c3 + b5c[3] * s3 + b5c[4] * c5 + b5c[5] * s5
    return q, D2, P5, P6, B3, B4, P7, B5


def _series_chunk(args: tuple[int, int, int]) -> tuple[list, list, list]:
    i0, i1, prec = args
    ctx.prec = prec
    base, s2_c, s3_c, _, _ = load_inputs()
    tab = _trig_pow_table(prec)

    sums_s2 = [arb(0) for _ in range(ORDER_S2 + 1)]
    sums_s2o = [arb(0) for _ in range(ORDER_S2O + 1)]
    sums_s3 = [arb(0) for _ in range(ORDER_S3 + 1)]

    one_p = arb_poly([1])
    two_p = arb_poly([2])
    four_p = arb_poly([4])
    six_p = arb_poly([6])

    for idx in range(i0, i1):
        q, D2, P5, P6, B3, B4, P7, B5 = _eval_node(idx, tab, base, s2_c, s3_c)

        # --- 1. Scale 2 Inner (arb_poly Newton for w^4(1 - a t w - b t^2 w^2) = 1) ---
        iq = 1 / q
        r0 = iq.sqrt().sqrt()
        a = P5 * iq * r0
        b = P6 * iq * r0 * r0

        w = one_p
        v = arb_poly([arb(1) / 4])
        m = 1
        while m < L_S2:
            m2 = min(2 * m, L_S2)
            dm = m2 - m
            w2 = (w * w).truncate(m2)
            w4 = (w2 * w2).truncate(m2)
            u = one_p - (w.left_shift(1) * a).truncate(m2) - (w2.left_shift(2) * b).truncate(m2)
            F_hi = ((w4 * u).truncate(m2) - one_p).right_shift(m)
            if m > 1:
                w_m = w.truncate(dm)
                w2_m = w2.truncate(dm)
                w3_m = (w2_m * w_m).truncate(dm)
                u_p = (
                    four_p
                    - (w_m.left_shift(1) * (5 * a)).truncate(dm)
                    - (w2_m.left_shift(2) * (6 * b)).truncate(dm)
                )
                Fp_m = (w3_m * u_p).truncate(dm)
                v = (v * (two_p - (Fp_m * v).truncate(dm))).truncate(dm)
            delta = (F_hi * v).truncate(dm).left_shift(m)
            w = w - delta
            m = m2

        w2 = (w * w).truncate(L_S2)
        w4 = (w2 * w2).truncate(L_S2)
        w5 = (w4 * w).truncate(L_S2)
        w6 = (w4 * w2).truncate(L_S2)

        c_d2 = D2 * iq / 4
        c_b3 = B3 * iq * r0 / 4
        c_b4 = B4 * iq * r0 * r0 / 5
        sums_s2[0] += c_d2 * w4[0]
        for j in range(1, ORDER_S2 + 1):
            sums_s2[j] += c_d2 * w4[2 * j] + c_b3 * w5[2 * j - 1] + c_b4 * w6[2 * j - 2]

        # --- 2. Scale 2 Outer (w^6 - a1 u w^5 + a2 u^2 w^4 = 1 up to u^16) ---
        q6 = -P6
        iq6 = 1 / q6
        q6_m16 = iq6.sqrt() ** (arb(1) / 3)
        q6_m13 = q6_m16 * q6_m16
        q6_m23 = q6_m13 * q6_m13
        q6_m56 = q6_m23 * q6_m16
        a1 = P5 * q6_m56
        a2 = q * q6_m23

        wo = one_p
        vo = arb_poly([arb(1) / 6])
        mo = 1
        while mo < L_S2O:
            m2 = min(2 * mo, L_S2O)
            dm = m2 - mo
            w2o = (wo * wo).truncate(m2)
            w4o = (w2o * w2o).truncate(m2)
            w6o = (w4o * w2o).truncate(m2)
            w5o = (w4o * wo).truncate(m2)
            F_hi = (
                w6o
                - (w5o.left_shift(1) * a1).truncate(m2)
                + (w4o.left_shift(2) * a2).truncate(m2)
                - one_p
            ).right_shift(mo)
            if mo > 1:
                w_m = wo.truncate(dm)
                w2_m = w2o.truncate(dm)
                w3_m = (w2_m * w_m).truncate(dm)
                Fp_m = (
                    (w3_m * w2_m).truncate(dm) * six_p
                    - (w3_m * w_m).truncate(dm).left_shift(1) * (5 * a1)
                    + w3_m.left_shift(2) * (4 * a2)
                ).truncate(dm)
                vo = (vo * (two_p - (Fp_m * vo).truncate(dm))).truncate(dm)
            wo = wo - (F_hi * vo).truncate(dm).left_shift(mo)
            mo = m2

        w2o = (wo * wo).truncate(L_S2O)
        w4o = (w2o * w2o).truncate(L_S2O)
        w5o = (w4o * wo).truncate(L_S2O)
        w6o = (w4o * w2o).truncate(L_S2O)
        co_b4 = iq6 * B4 / 5
        co_b3 = q6_m56 * B3 / 4
        co_d2 = q6_m23 * D2 / 4
        sums_s2o[0] += co_b4 * w6o[0]
        for j in range(1, ORDER_S2O + 1):
            sums_s2o[j] += co_b4 * w6o[2 * j] + co_b3 * w5o[2 * j - 1] + co_d2 * w4o[2 * j - 2]

        # --- 3. Scale 3 (exact closed-form Lagrange-Burmann recurrence) ---
        a3 = P7 * iq6
        a3_2 = a3 * a3
        sums_s3[0] += iq6 * B4 / 5
        rpow = iq6 * q6_m13
        a_ev = a3_2
        a_od = a3
        c_b4_s3 = B4 / 5
        c_b5_s3 = B5 / 6
        for j in range(1, ORDER_S3 + 1):
            sums_s3[j] += rpow * (c_b4_s3 * a_ev + c_b5_s3 * a_od)
            rpow *= q6_m13
            a_od *= a3_2
            a_ev *= a3_2

    return (
        [(s.mid().str(200), s.rad().str(20)) for s in sums_s2],
        [(s.mid().str(200), s.rad().str(20)) for s in sums_s2o],
        [(s.mid().str(200), s.rad().str(20)) for s in sums_s3],
    )


def compute_tables(prec: int = 640) -> tuple[list[int], list[tuple[int, int]], list[int]]:
    ctx.prec = prec
    _, s2_c, s3_c, _, _ = load_inputs()
    h2, h3 = s2_c[4], s3_c[2]

    workers = min(4, os.cpu_count() or 1)
    chunk = N_HALF // workers
    tasks = [
        (t * chunk, N_HALF if t + 1 == workers else (t + 1) * chunk, prec)
        for t in range(workers)
    ]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            parts = list(pool.map(_series_chunk, tasks))
    else:
        parts = [_series_chunk(tasks[0])]

    sums_s2 = [arb(0) for _ in range(ORDER_S2 + 1)]
    sums_s2o = [arb(0) for _ in range(ORDER_S2O + 1)]
    sums_s3 = [arb(0) for _ in range(ORDER_S3 + 1)]
    for p2, p2o, p3 in parts:
        for j, (ms, rs) in enumerate(p2):
            sums_s2[j] += arb(ms, rs)
        for j, (ms, rs) in enumerate(p2o):
            sums_s2o[j] += arb(ms, rs)
        for j, (ms, rs) in enumerate(p3):
            sums_s3[j] += arb(ms, rs)

    # Scale 2 Inner: y = X_*/8, UNIT = 10^80
    tab_s2: list[int] = []
    hs2 = 8 * h2
    hs2_pow = arb(1)
    for j, z in enumerate(sums_s2):
        scaled = (z / N_HALF) * hs2_pow * UNIT_S2
        b = int(scaled.mid().floor().unique_fmpz())
        assert b < scaled < b + 1, f"S2 width exceeded 1 ULP at m={j}: {scaled}"
        tab_s2.append(b)
        hs2_pow *= hs2

    # Scale 2 Outer: v = X^{-2/3}, UNIT = 10^80 (note: g_6 is identically 0 by symmetry? check!)
    tab_s2o: list[tuple[int, int]] = []
    for j, z in enumerate(sums_s2o):
        scaled = (z / N_HALF) * UNIT_S2O
        lo = int(scaled.lower().floor().unique_fmpz())
        hi = int(scaled.upper().ceil().unique_fmpz())
        if hi == lo:
            hi = lo + 1
        assert lo <= scaled <= hi and hi - lo <= 2, f"S2 outer width at m={j}: [{lo}, {hi}]"
        tab_s2o.append((lo, hi))

    # Scale 3: y = X_*/4, UNIT = 10^60, beta_m = (3/(3+m)) * binom(7m/3, 2m)
    tab_s3: list[int] = []
    hs3 = 4 * h3
    hs3_pow = arb(1)
    for m, z in enumerate(sums_s3):
        if m == 0:
            beta = arb(1)
        else:
            beta = arb(3) / (3 + m)
            for j in range(1, 2 * m + 1):
                beta = beta * (7 * m - 3 * (j - 1)) / (3 * j)
        scaled = (z * beta / N_HALF) * hs3_pow * UNIT_S3
        b = int(scaled.mid().floor().unique_fmpz())
        assert b < scaled < b + 1, f"S3 width exceeded 1 ULP at m={m}: {scaled}"
        tab_s3.append(b)
        hs3_pow *= hs3

    return tab_s2, tab_s2o, tab_s3


def certify_strips(
    tab_s2: list[int], tab_s2o: list[tuple[int, int]], tab_s3: list[int]
) -> None:
    ctx.prec = 512
    _, s2_c, s3_c, roots_s2, roots_s3 = load_inputs()
    h2, h3 = s2_c[4], s3_c[2]

    # --- 1. Scale 2 Inner (21 strips, split m <= 90) ---
    assert len(tab_s2) == ORDER_S2 + 1
    assert arb("0.53") ** 2 / h2 > arb("8.623")
    # Finite tail on m = 91..336 at y = 5.55/8 < 111/160
    rem2_val = sum(
        max(abs(a), abs(a + 1)) * (111**m) * (160 ** (ORDER_S2 - m))
        for m, a in enumerate(tab_s2)
        if m >= 91
    )
    rem2_der = sum(
        m * max(abs(a), abs(a + 1)) * (111 ** (m - 1)) * (160 ** (ORDER_S2 + 1 - m))
        for m, a in enumerate(tab_s2)
        if m >= 91
    )
    assert rem2_val * (10**90) < UNIT_S2 * (160**ORDER_S2)
    assert rem2_der * (10**88) < 8 * UNIT_S2 * (160**ORDER_S2)

    err2_v = arb(0, "1e-60")
    err2_d = arb(0, "1e-59")
    r_hw = arb("0.01")
    head2 = tab_s2[:91]
    min_f2 = arb(10)
    min_h2 = arb(10)
    for idx, rn in enumerate(roots_s2):
        center = arb(rn) / 100
        a: list[arb] = []
        for n in reversed(head2):
            c = arb(2 * n + 1, 1) / (2 * UNIT_S2)
            a = [c] + [v / 8 for v in a]
            for i in range(len(a) - 1):
                a[i] += center * a[i + 1]

        def val2(y: arb) -> arb:
            z = arb(0)
            for coef in reversed(a):
                z = coef + y * z
            return z + err2_v

        q_comb = []
        for k in range(len(head2)):
            term = (1 + arb(k) / 2) * a[k]
            if k + 1 < len(head2):
                term += (center / 2) * (k + 1) * a[k + 1]
            q_comb.append(term)
        err_comb = err2_v + (center + arb(0, r_hw)) * err2_d / 2

        sigma = -1 if (idx + 1) % 2 == 1 else 1
        vp, vm = val2(r_hw), val2(-r_hw)
        f_lo = min((sigma * vp).lower(), (-sigma * vm).lower())
        assert f_lo > arb("5e-49"), f"S2 inner face failed strip {idx + 1}: {f_lo}"
        if f_lo < min_f2:
            min_f2 = f_lo

        for sb in range(4):
            y0 = -r_hw + r_hw * sb / 2
            y1 = -r_hw + r_hw * (sb + 1) / 2
            ybox = (y0 + y1) / 2 + arb(0, (y1 - y0) / 2)
            z = arb(0)
            for coef in reversed(q_comb):
                z = coef + ybox * z
            z += err_comb
            h_lo = (sigma * z).lower()
            assert h_lo > arb("5e-47"), f"S2 inner hyp failed strip {idx + 1}: {h_lo}"
            if h_lo < min_h2:
                min_h2 = h_lo

    # --- 2. Scale 2 Outer Strip #22 (9-row v = X^{-2/3} Taylor table) ---
    assert len(tab_s2o) == ORDER_S2O + 1
    g_s2o = [arb(lo + hi, hi - lo) / (2 * UNIT_S2O) for lo, hi in tab_s2o]
    v_lo = arb(S2_OUTER_X_HI) ** (arb(-2) / 3)
    v_hi = arb(S2_OUTER_X_LO) ** (arb(-2) / 3)
    err2o_v = arb(0, "1e-60")
    err2o_d = arb(0, "1e-58")

    def val2o(v: arb) -> arb:
        z = arb(0)
        for coef in reversed(g_s2o):
            z = coef + v * z
        return z + err2o_v

    g_lo = val2o(v_hi)  # X = 3.2e16
    g_hi = val2o(v_lo)  # X = 1.0e17
    assert g_lo.upper() < arb("-2.17e-18") and g_hi.lower() > arb("4.30e-18")

    min_h2o = arb(10)
    for ib in range(16):
        vb0 = v_lo + (v_hi - v_lo) * ib / 16
        vb1 = v_lo + (v_hi - v_lo) * (ib + 1) / 16
        vbox = (vb0 + vb1) / 2 + arb(0, (vb1 - vb0) / 2)
        z = arb(0)
        for m in range(ORDER_S2O, -1, -1):
            coef = (1 - arb(m) / 3) * g_s2o[m]
            z = coef + vbox * z
        z += err2o_d
        assert z.lower() > arb("1.88e-18")
        if z.lower() < min_h2o:
            min_h2o = z.lower()

    # --- 3. Scale 3 (14 strips, split m <= 140) ---
    assert len(tab_s3) == ORDER_S3 + 1
    assert arb("0.091") ** 2 / h3 > arb("4.134")
    # Finite tail on m = 141..296 at y = 3.05/4 = 61/80
    rem3_val = sum(
        max(abs(a), abs(a + 1)) * (61**m) * (80 ** (ORDER_S3 - m))
        for m, a in enumerate(tab_s3)
        if m >= 141
    )
    rem3_der = sum(
        m * max(abs(a), abs(a + 1)) * (61 ** (m - 1)) * (80 ** (ORDER_S3 + 1 - m))
        for m, a in enumerate(tab_s3)
        if m >= 141
    )
    assert rem3_val * (10**38) < UNIT_S3 * (80**ORDER_S3)
    assert rem3_der * (10**36) < 4 * UNIT_S3 * (80**ORDER_S3)

    err3_v = arb(0, "1e-35")
    err3_d = arb(0, "1e-34")
    head3 = tab_s3[:141]
    min_f3 = arb(10)
    min_h3 = arb(10)
    for idx, rn in enumerate(roots_s3):
        center = arb(rn) / 100
        a = []
        for n in reversed(head3):
            c = arb(2 * n + 1, 1) / (2 * UNIT_S3)
            a = [c] + [v / 4 for v in a]
            for i in range(len(a) - 1):
                a[i] += center * a[i + 1]

        def val3(y: arb) -> arb:
            z = arb(0)
            for coef in reversed(a):
                z = coef + y * z
            return z + err3_v

        q_comb = []
        for k in range(len(head3)):
            term = (1 + arb(k) / 3) * a[k]
            if k + 1 < len(head3):
                term += (center / 3) * (k + 1) * a[k + 1]
            q_comb.append(term)
        err_comb = err3_v + (center + arb(0, r_hw)) * err3_d / 3

        sigma = -1 if (idx + 1) % 2 == 1 else 1
        vp, vm = val3(r_hw), val3(-r_hw)
        f_lo = min((sigma * vp).lower(), (-sigma * vm).lower())
        assert f_lo > arb("2.04e-25"), f"S3 face failed strip {idx + 1}: {f_lo}"
        if f_lo < min_f3:
            min_f3 = f_lo

        for sb in range(4):
            y0 = -r_hw + r_hw * sb / 2
            y1 = -r_hw + r_hw * (sb + 1) / 2
            ybox = (y0 + y1) / 2 + arb(0, (y1 - y0) / 2)
            z = arb(0)
            for coef in reversed(q_comb):
                z = coef + ybox * z
            z += err_comb
            h_lo = (sigma * z).lower()
            assert h_lo > arb("7.26e-24"), f"S3 hyp failed strip {idx + 1}: {h_lo}"
            if h_lo < min_h3:
                min_h3 = h_lo

    print(
        f"Certified 36/36 remote strips uniformly: "
        f"S2-in(21) min|face|>={min_f2.str(6)} min|hyp|>={min_h2.str(6)}; "
        f"S2-out(1) min|hyp|>={min_h2o.str(6)}; "
        f"S3(14) min|face|>={min_f3.str(6)} min|hyp|>={min_h3.str(6)}",
        file=sys.stderr,
    )


def _faces_worker(jobs: list[tuple[int, str, int, int]]) -> list[tuple[int, str, str, str]]:
    ctx.prec = 4096
    base, s2_c, s3_c, _, _ = load_inputs()
    h2, h3 = s2_c[4], s3_c[2]
    tab = _trig_pow_table(4096)
    nodes = [_eval_node(idx, tab, base, s2_c, s3_c) for idx in range(N_HALF)]

    ctx.prec = 512
    nodes512 = [
        (arb(q.mid()), arb(P5.mid()), arb(P6.mid()), arb(P7.mid()))
        for q, _, P5, P6, _, _, P7, _ in nodes
    ]
    h2_5, h3_5 = arb(h2.mid()), arb(h3.mid())

    ctx.prec = 4096
    tol = arb(0, "1e-85")
    rad_eps = arb("1e-220")
    out: list[tuple[int, str, str, str]] = []

    for face_id, domain, param, side in jobs:
        if domain == "S2_in":
            x_star = arb(param + side) / 100
            t = (h2 * x_star).sqrt()
            t2 = t * t
            tm, t2m = t.mid(), t2.mid()
            ctx.prec = 512
            t5 = (h2_5 * arb(param + side) / 100).sqrt()
            t5_2 = t5 * t5
            ctx.prec = 4096
            flux = arb(0)
            deriv = arb(0)
            for (q, D2, P5, P6, B3, B4, _, _), (q5, p5_5, p6_5, _) in zip(
                nodes, nodes512, strict=True
            ):
                qm, p6m = q.mid(), P6.mid()
                for sgn in (1, -1):
                    P5s = P5 if sgn == 1 else -P5
                    B3s = B3 if sgn == 1 else -B3
                    p5s5 = p5_5 if sgn == 1 else -p5_5
                    ctx.prec = 512
                    x5 = 1 / q5.sqrt().sqrt()
                    for _ in range(12):
                        x5_2 = x5 * x5
                        x5_3 = x5_2 * x5
                        x5_4 = x5_2 * x5_2
                        fn = x5_4 * (q5 - t5 * x5 * p5s5 - t5_2 * x5_2 * p6_5) - 1
                        dfn = x5_3 * (4 * q5 - 5 * t5 * x5 * p5s5 - 6 * t5_2 * x5_2 * p6_5)
                        x5 = (x5 - fn / dfn).mid()
                    ctx.prec = 4096
                    x = arb(x5)
                    p5m = P5s.mid()
                    x2 = x * x
                    x3 = x2 * x
                    x4 = x2 * x2
                    fn = x4 * (qm - tm * x * p5m - t2m * x2 * p6m) - 1
                    dfn = x3 * (4 * qm - 5 * tm * x * p5m - 6 * t2m * x2 * p6m)
                    x = (x - fn / dfn).mid()
                    r = x + arb(0, rad_eps)
                    lo, hi = r.lower(), r.upper()
                    assert lo > 0 and hi < arb("1.8")
                    denom = 4 * q - 5 * t * P5s * r - 6 * t2 * P6 * r * r
                    assert denom > 0
                    assert (
                        lo**4 * (q - t * P5s * lo - t2 * P6 * lo * lo)
                        < 1
                        < hi**4 * (q - t * P5s * hi - t2 * P6 * hi * hi)
                    )
                    r2 = r * r
                    r4 = r2 * r2
                    tr = t * r
                    flux += r4 * (D2 / 4 + tr * B3s / 4 + tr * tr * B4 / 5)
                    deriv += (D2 + arb(5) / 4 * tr * B3s + arb(6) / 5 * tr * tr * B4) / denom
            f_val = flux / N + tol
            d_val = deriv / N + tol
            sidx = face_id // 2
            sigma = -1 if (sidx + 1) % 2 == 1 else 1
            assert side * sigma * f_val > arb("5e-49")
            assert sigma * d_val > arb("5e-47")
            out.append((face_id, domain, f_val.str(12), d_val.str(12)))

        elif domain == "S2_out":
            X_val = arb(S2_OUTER_X_LO if side == -1 else S2_OUTER_X_HI)
            u = X_val ** (arb(-1) / 3)
            u2 = u * u
            um, u2m = u.mid(), u2.mid()
            ctx.prec = 512
            u5 = arb(S2_OUTER_X_LO if side == -1 else S2_OUTER_X_HI) ** (arb(-1) / 3)
            u5_2 = u5 * u5
            ctx.prec = 4096
            flux = arb(0)
            deriv = arb(0)
            for (q, D2, P5, P6, B3, B4, _, _), (q5, p5_5, p6_5, _) in zip(
                nodes, nodes512, strict=True
            ):
                q6 = -P6
                q6m, qm = q6.mid(), q.mid()
                q6_5 = -p6_5
                for sgn in (1, -1):
                    P5s = P5 if sgn == 1 else -P5
                    B3s = B3 if sgn == 1 else -B3
                    p5s5 = p5_5 if sgn == 1 else -p5_5
                    ctx.prec = 512
                    x5 = q6_5 ** (arb(-1) / 6)
                    for _ in range(12):
                        x5_3 = x5 * x5 * x5
                        x5_4 = x5_3 * x5
                        fn = x5_4 * (u5_2 * q5 - u5 * x5 * p5s5 + x5 * x5 * q6_5) - 1
                        dfn = x5_3 * (4 * u5_2 * q5 - 5 * u5 * x5 * p5s5 + 6 * x5 * x5 * q6_5)
                        x5 = (x5 - fn / dfn).mid()
                    ctx.prec = 4096
                    x = arb(x5)
                    p5m = P5s.mid()
                    x3 = x * x * x
                    x4 = x3 * x
                    fn = x4 * (u2m * qm - um * x * p5m + x * x * q6m) - 1
                    dfn = x3 * (4 * u2m * qm - 5 * um * x * p5m + 6 * x * x * q6m)
                    x = (x - fn / dfn).mid()
                    r = x + arb(0, rad_eps)
                    lo, hi = r.lower(), r.upper()
                    assert lo > 0 and hi < arb(3)
                    denom = 4 * u2 * q - 5 * u * P5s * r + 6 * q6 * r * r
                    assert denom > 0
                    assert (
                        lo**4 * (u2 * q - u * P5s * lo + q6 * lo * lo)
                        < 1
                        < hi**4 * (u2 * q - u * P5s * hi + q6 * hi * hi)
                    )
                    r2 = r * r
                    r4 = r2 * r2
                    flux += r4 * (u2 * D2 / 4 + u * r * B3s / 4 + r2 * B4 / 5)
                    deriv += (u2 * D2 + arb(5) / 4 * u * r * B3s + arb(6) / 5 * r2 * B4) / denom
            f_val = flux / N + tol
            d_val = deriv / N + tol
            assert (f_val < arb("-2.17e-18")) if side == -1 else (f_val > arb("4.30e-18"))
            assert d_val > arb("1.88e-18")
            out.append((face_id, domain, f_val.str(12), d_val.str(12)))

        else:  # S3
            x_star = arb(param + side) / 100
            t = (h3 * x_star).sqrt()
            tm = t.mid()
            ctx.prec = 512
            t5 = (h3_5 * arb(param + side) / 100).sqrt()
            ctx.prec = 4096
            flux = arb(0)
            deriv = arb(0)
            for (_, _, _, P6, _, B4, P7, B5), (_, _, p6_5, p7_5) in zip(
                nodes, nodes512, strict=True
            ):
                q6 = -P6
                q6m = q6.mid()
                q6_5 = -p6_5
                for sgn in (1, -1):
                    P7s = P7 if sgn == 1 else -P7
                    B5s = B5 if sgn == 1 else -B5
                    p7s5 = p7_5 if sgn == 1 else -p7_5
                    ctx.prec = 512
                    x5 = q6_5 ** (arb(-1) / 6)
                    for _ in range(12):
                        x5_5 = x5**5
                        x5_6 = x5_5 * x5
                        fn = x5_6 * (q6_5 - t5 * x5 * p7s5) - 1
                        dfn = x5_5 * (6 * q6_5 - 7 * t5 * x5 * p7s5)
                        x5 = (x5 - fn / dfn).mid()
                    ctx.prec = 4096
                    x = arb(x5)
                    p7m = P7s.mid()
                    x5p = x**5
                    x6p = x5p * x
                    fn = x6p * (q6m - tm * x * p7m) - 1
                    dfn = x5p * (6 * q6m - 7 * tm * x * p7m)
                    x = (x - fn / dfn).mid()
                    r = x + arb(0, rad_eps)
                    lo, hi = r.lower(), r.upper()
                    assert lo > 0 and hi < arb(3)
                    denom = 6 * q6 - 7 * t * P7s * r
                    assert denom > 0
                    assert lo**6 * (q6 - t * P7s * lo) < 1 < hi**6 * (q6 - t * P7s * hi)
                    r6 = r**6
                    tr = t * r
                    flux += r6 * (B4 / 5 + tr * B5s / 6)
                    deriv += (arb(6) / 5 * B4 + arb(7) / 6 * tr * B5s) / denom
            f_val = flux / N + tol
            d_val = deriv / N + tol
            sidx = (face_id - 44) // 2
            sigma = -1 if (sidx + 1) % 2 == 1 else 1
            assert side * sigma * f_val > arb("2.04e-25")
            assert sigma * d_val > arb("7.26e-24")
            out.append((face_id, domain, f_val.str(12), d_val.str(12)))

    return out


def faces() -> None:
    _, _, _, roots_s2, roots_s3 = load_inputs()
    all_faces: list[tuple[int, str, int, int]] = []
    fid = 0
    for rn in roots_s2:
        for side in (-1, 1):
            all_faces.append((fid, "S2_in", rn, side))
            fid += 1
    for side in (-1, 1):
        all_faces.append((fid, "S2_out", 0, side))
        fid += 1
    for rn in roots_s3:
        for side in (-1, 1):
            all_faces.append((fid, "S3", rn, side))
            fid += 1
    assert len(all_faces) == 72

    workers = min(4, os.cpu_count() or 1)
    buckets = [all_faces[w::workers] for w in range(workers)]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            parts = list(pool.map(_faces_worker, buckets))
    else:
        parts = [_faces_worker(all_faces)]
    results = sorted((row for part in parts for row in part), key=lambda r: r[0])
    assert len(results) == 72
    for face_id, domain, f_str, d_str in results:
        print(face_id, domain, f_str, d_str, flush=True)


def format_tab1(tab: list[int]) -> str:
    return "".join(f"{i}\t{b}\t{b + 1}\n" for i, b in enumerate(tab))


def format_tab2(tab: list[tuple[int, int]]) -> str:
    return "".join(f"{i}\t{lo}\t{hi}\n" for i, (lo, hi) in enumerate(tab))


def main() -> None:
    parser = argparse.ArgumentParser(description="Compute and certify all 3 remote Taylor tables.")
    parser.add_argument("--write", action="store_true", help="Write Taylor tables to data/")
    parser.add_argument("--outdir", type=str, default=None, help="Write Taylor tables to DIR")
    parser.add_argument("--faces", action="store_true", help="Direct 4096-bit Arb check of all 72 faces")
    args = parser.parse_args()

    if args.faces:
        faces()
        return

    tab_s2, tab_s2o, tab_s3 = compute_tables()
    certify_strips(tab_s2, tab_s2o, tab_s3)

    outputs = {
        "taylor_s2_h6.tsv": format_tab1(tab_s2),
        "taylor_s2_outer_h6.tsv": format_tab2(tab_s2o),
        "taylor_s3_h6.tsv": format_tab1(tab_s3),
    }
    if args.write:
        for fname, text in outputs.items():
            Path("data", fname).write_text(text, encoding="utf-8")
        print("Wrote 3 Taylor tables (337 + 9 + 297 rows) to data/.", file=sys.stderr)
    elif args.outdir is not None:
        out_p = Path(args.outdir)
        out_p.mkdir(parents=True, exist_ok=True)
        for fname, text in outputs.items():
            (out_p / fname).write_text(text, encoding="utf-8")
        print(f"Wrote 3 Taylor tables to {out_p}.", file=sys.stderr)
    else:
        for fname, text in outputs.items():
            expected = Path("data", fname).read_text(encoding="utf-8")
            assert text == expected, f"Mismatch against data/{fname}"
        print(
            "All 3 Taylor tables (337 + 9 + 297 rows) and 36 remote strips verified identically."
        )


if __name__ == "__main__":
    main()
