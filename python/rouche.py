"""Rigorous 8,192-tile complex-strip Rouche verifier across all three remote domains
(6,291,456 total complex tile-arc inequalities in python-flint Arb ball arithmetic):

  1. Scale 2 Inner: 8,192 tiles x 128 arcs = 1,048,576 checks -> rouche_s2_h6.tsv
  2. Scale 2 Outer: 8,192 tiles x 128 arcs = 1,048,576 checks -> rouche_s2_outer_h6.tsv
  3. Scale 3:       8,192 tiles x 512 arcs = 4,194,304 checks -> rouche_s3_h6.tsv

Run from the repository root:
    python python/rouche.py --outdir /tmp/out
    python python/rouche.py --write
    python python/rouche.py            # verifies against data/rouche_*_h6.tsv
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import os
from pathlib import Path
import sys
from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

PREC = 128
N_TILES = 2048
N_VBOX = 4
TILES = N_TILES * N_VBOX
N_ARCS_S2 = 128
N_ARCS_S2O = 128
N_ARCS_S3 = 512
N_QUAD = 4096
ORDER_S2 = 336
ORDER_S2O = 8
ORDER_S3 = 296

ETA_S2_NUMS = (22, 28, 36, 43, 50, 57)
ETA_S2O_NUM = 20
ETA_S3_NUM = 38

SCALE_12 = 10**12
SCALE_FOURIER = 10**99
SCALE_CAUCHY_S2_VAL = 10**74
SCALE_CAUCHY_S2_DER = 10**73
SCALE_CAUCHY_S2O_VAL = 10**73
SCALE_CAUCHY_S2O_DER = 10**61
SCALE_CAUCHY_S3_VAL = 10**48
SCALE_CAUCHY_S3_DER = 10**47

Box = tuple[arb, arb]
CBox = tuple[Box, Box]


def _box(x: arb) -> Box:
    return (x.lower(), x.upper())


def _iadd(a: Box, b: Box) -> Box:
    return ((a[0] + b[0]).lower(), (a[1] + b[1]).upper())


def _isub(a: Box, b: Box) -> Box:
    return ((a[0] - b[1]).lower(), (a[1] - b[0]).upper())


def _ineg(a: Box) -> Box:
    return (-a[1], -a[0])


def _imul(a: Box, b: Box) -> Box:
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    return (
        min(p1.lower(), p2.lower(), p3.lower(), p4.lower()),
        max(p1.upper(), p2.upper(), p3.upper(), p4.upper()),
    )


def _isqr(a: Box) -> Box:
    if a[0] >= 0:
        return ((a[0] * a[0]).lower(), (a[1] * a[1]).upper())
    if a[1] <= 0:
        return ((a[1] * a[1]).lower(), (a[0] * a[0]).upper())
    m = max(-a[0], a[1])
    return (arb(0), (m * m).upper())


def _cadd(a: CBox, b: CBox) -> CBox:
    return (_iadd(a[0], b[0]), _iadd(a[1], b[1]))


def _csub(a: CBox, b: CBox) -> CBox:
    return (_isub(a[0], b[0]), _isub(a[1], b[1]))


def _cmul(a: CBox, b: CBox) -> CBox:
    return (
        _isub(_imul(a[0], b[0]), _imul(a[1], b[1])),
        _iadd(_imul(a[0], b[1]), _imul(a[1], b[0])),
    )


def _cscale(s: Box, a: CBox) -> CBox:
    return (_imul(s, a[0]), _imul(s, a[1]))


def _cabs(a: CBox) -> Box:
    s = _iadd(_isqr(a[0]), _isqr(a[1]))
    return (s[0].sqrt().lower(), s[1].sqrt().upper())


def _sin_cos_box(u0: arb, u1: arb, half_pi: arb) -> tuple[Box, Box]:
    sa, ca = u0.sin_cos()
    sb, cb = u1.sin_cos()
    slo, shi = min(sa.lower(), sb.lower()), max(sa.upper(), sb.upper())
    clo, chi = min(ca.lower(), cb.lower()), max(ca.upper(), cb.upper())
    kmin = int(float((u0 / half_pi).lower())) - 1
    kmax = int(float((u1 / half_pi).upper())) + 1
    one, neg_one = arb(1), arb(-1)
    for m in range(kmin, kmax + 1):
        kp = m * half_pi
        if kp.upper() >= u0 and kp.lower() <= u1:
            r = m % 4
            if r == 0:
                chi = max(chi, one)
            elif r == 1:
                shi = max(shi, one)
            elif r == 2:
                clo = min(clo, neg_one)
            else:
                slo = min(slo, neg_one)
    return (max(slo, neg_one), min(shi, one)), (max(clo, neg_one), min(chi, one))


def _sinh_cosh_box(v0: arb, v1: arb) -> tuple[Box, Box]:
    sha, cha = v0.sinh_cosh()
    shb, chb = v1.sinh_cosh()
    clo = min(cha.lower(), chb.lower())
    if v0 <= 0 <= v1:
        clo = min(clo, arb(1))
    return (sha.lower(), shb.upper()), (clo, max(cha.upper(), chb.upper()))


def _verify_harmonic_identities(params_q: list[Fraction]) -> None:
    """Verify on complex test points in acb that Cartesian Q4* and D2* equal the harmonic forms."""
    p, k, g, d = params_q[0], params_q[1], params_q[2], params_q[3]
    X, Y, T = params_q[9], params_q[10], params_q[11]
    p_a = arb(str(p.numerator)) / arb(str(p.denominator))
    k_a = arb(str(k.numerator)) / arb(str(k.denominator))
    g_a = arb(str(g.numerator)) / arb(str(g.denominator))
    d_a = arb(str(d.numerator)) / arb(str(d.denominator))
    X_a = arb(str(X.numerator)) / arb(str(X.denominator))
    Y_a = arb(str(Y.numerator)) / arb(str(Y.denominator))
    T_a = arb(str(T.numerator)) / arb(str(T.denominator))
    sqd = d_a.sqrt()
    a_q = (p_a - k_a) / sqd
    b0_q = (a_q * a_q + g_a * g_a / d_a - 4) / 8
    XX = (X_a + Y_a * p_a + T_a * p_a * p_a) / d_a
    D0_q = (XX + T_a) / 2
    D1_q = (XX - T_a) / 2
    D2_q = (Y_a + 2 * T_a * p_a) / (2 * sqd)
    for j in range(1, 11):
        z = acb(arb(j) / 3, arb(j - 5) / 100)
        s1, c1 = z.sin(), z.cos()
        x = c1 / sqd
        y = s1 + p_a * x
        q_cart = (s1 * (y - k_a * x) - d_a * x * x) ** 2 + (g_a * x * s1) ** 2
        q_harm = 1 + b0_q * (1 - (4 * z).cos()) - (a_q / 2) * (4 * z).sin()
        d_cart = X_a * x * x + Y_a * x * y + T_a * y * y
        d_harm = D0_q + D1_q * (2 * z).cos() + D2_q * (2 * z).sin()
        assert abs(q_cart - q_harm) < arb("1e-30")
        assert abs(d_cart - d_harm) < arb("1e-30")


def _floor_scaled(x: arb, scale: int) -> int:
    val = (x.lower() * scale).lower()
    n = int(val.floor().unique_fmpz())
    assert arb(n) <= x.lower() * scale
    return n


def _ceil_scaled(x: arb, scale: int) -> int:
    val = (x.upper() * scale).upper()
    n = int(val.ceil().unique_fmpz())
    assert x.upper() * scale <= arb(n)
    return n


def _cbrt_pos(x: arb) -> arb:
    return x ** (arb(1) / 3)


def _worker_tiles(args: tuple[int, int, str, str, str]) -> dict[str, object]:
    kt0, kt1, params_path, s2_path, s3_path = args
    ctx.prec = PREC
    params = [arb(s) for s in Path(params_path).read_text(encoding="utf-8").split()]
    s2 = [arb(s) for s in Path(s2_path).read_text(encoding="utf-8").split()]
    s3 = [arb(s) for s in Path(s3_path).read_text(encoding="utf-8").split()]

    p, k, g, d = params[0], params[1], params[2], params[3]
    X, Y, T = params[9], params[10], params[11]
    p5b = [_box(x) for x in s2[0:6]]
    p6b = [_box(x) for x in s2[6:13]]
    b3b = [_box(x) for x in s2[13:17]]
    b4b = [_box(x) for x in s2[17:22]]
    p7b = [_box(x) for x in s3[0:8]]
    b5b = [_box(x) for x in s3[8:14]]

    sqd = d.sqrt()
    inv_ds = 1 / sqd
    a_q_half = _box((p - k) * inv_ds / 2)
    b0_q = _box(((p - k) ** 2 / d + g**2 / d - 4) / 8)
    XX = (X + Y * p + T * p * p) / d
    D0_q = _box((XX + T) / 2)
    D1_q = _box((XX - T) / 2)
    D2_q = _box((Y + 2 * T * p) * inv_ds / 2)

    ONE: Box = (arb(1), arb(1))
    ZERO: Box = (arb(0), arb(0))
    CONE: CBox = (ONE, ZERO)

    pi = arb.pi()
    half_pi = pi / 2
    two_pi = 2 * pi
    rho = arb(1) / 20
    half_rho = rho / 2

    td2 = arb(53) / 100
    td2_sq = td2 * td2
    u_disk_s2o = arb(1) / 100
    u2_disk_s2o = u_disk_s2o * u_disk_s2o
    td3 = arb(91) / 1000

    # Precompute arc tables for all 3 domains.
    arc_s2: list[list[tuple[arb, arb, arb]]] = []
    for en in ETA_S2_NUMS:
        eta = _box(arb(en) / 100)
        tab: list[tuple[arb, arb, arb]] = []
        for j in range(N_ARCS_S2):
            ph0 = (two_pi * j / N_ARCS_S2).lower()
            ph1 = (two_pi * (j + 1) / N_ARCS_S2).upper()
            sp, cp = _sin_cos_box(ph0, ph1, half_pi)
            w = (_iadd(ONE, _imul(eta, cp)), _imul(eta, sp))
            w2 = _cmul(w, w)
            lhs_lo = _cabs(_csub(_cmul(w2, w2), CONE))[0]
            assert lhs_lo > 0
            wa = _cabs(w)[1]
            wa2 = (wa * wa).upper()
            wa4 = (wa2 * wa2).upper()
            tab.append((lhs_lo, (wa4 * wa).upper(), (wa4 * wa2).upper()))
        arc_s2.append(tab)

    eta_s2o = _box(arb(ETA_S2O_NUM) / 100)
    arc_s2o: list[tuple[arb, arb, arb]] = []
    for j in range(N_ARCS_S2O):
        ph0 = (two_pi * j / N_ARCS_S2O).lower()
        ph1 = (two_pi * (j + 1) / N_ARCS_S2O).upper()
        sp, cp = _sin_cos_box(ph0, ph1, half_pi)
        w = (_iadd(ONE, _imul(eta_s2o, cp)), _imul(eta_s2o, sp))
        w2 = _cmul(w, w)
        w6 = _cmul(_cmul(w2, w2), w2)
        lhs_lo = _cabs(_csub(w6, CONE))[0]
        assert lhs_lo > 0
        wa = _cabs(w)[1]
        wa2 = (wa * wa).upper()
        wa4 = (wa2 * wa2).upper()
        arc_s2o.append((lhs_lo, wa4, (wa4 * wa).upper()))

    eta_s3 = _box(arb(ETA_S3_NUM) / 100)
    arc_s3: list[tuple[arb, arb]] = []
    for j in range(N_ARCS_S3):
        ph0 = (two_pi * j / N_ARCS_S3).lower()
        ph1 = (two_pi * (j + 1) / N_ARCS_S3).upper()
        sp, cp = _sin_cos_box(ph0, ph1, half_pi)
        w = (_iadd(ONE, _imul(eta_s3, cp)), _imul(eta_s3, sp))
        w2 = _cmul(w, w)
        w6 = _cmul(_cmul(w2, w2), w2)
        lhs_lo = _cabs(_csub(w6, CONE))[0]
        assert lhs_lo > 0
        wa = _cabs(w)[1]
        wa2 = (wa * wa).upper()
        wa4 = (wa2 * wa2).upper()
        arc_s3.append((lhs_lo, (wa4 * wa2 * wa).upper()))

    v_boxes = [
        (-rho.upper(), -half_rho.lower()),
        (-half_rho.upper(), arb(0)),
        (arb(0), half_rho.upper()),
        (half_rho.lower(), rho.upper()),
    ]
    v_sc = [
        [_sinh_cosh_box((m * vb[0]).lower(), (m * vb[1]).upper()) for m in range(1, 8)]
        for vb in v_boxes
    ]

    w_s2o_hi = (arb(100 + ETA_S2O_NUM) / 100).upper()
    w_s2o_lo = (arb(100 - ETA_S2O_NUM) / 100).lower()
    w_s2o_hi2 = (w_s2o_hi * w_s2o_hi).upper()
    w_s2o_hi4 = (w_s2o_hi2 * w_s2o_hi2).upper()
    w_s2o_hi5 = (w_s2o_hi4 * w_s2o_hi).upper()
    w_s2o_hi6 = (w_s2o_hi4 * w_s2o_hi2).upper()
    w_s2o_lo2 = (w_s2o_lo * w_s2o_lo).lower()
    w_s3_hi = (arb(100 + ETA_S3_NUM) / 100).upper()

    min_q_re = arb(10)
    min_q_abs = arb(10)
    min_q6_re = arb(10)
    min_q6_abs = arb(10)
    min_m_s2 = arb(10)
    min_m_s2o = arb(10)
    min_m_s3 = arb(10)
    max_m_s2 = arb(0)
    max_m_s2o_g = arb(0)
    max_m_s2o_d = arb(0)
    max_m_s3 = arb(0)
    eta_s2_hist = [0] * len(ETA_S2_NUMS)
    checks_s2 = 0
    checks_s2o = 0
    checks_s3 = 0

    for kt in range(kt0, kt1):
        u0 = (pi * kt / N_TILES).lower()
        u1 = (pi * (kt + 1) / N_TILES).upper()
        u_sc = [_sin_cos_box((m * u0).lower(), (m * u1).upper(), half_pi) for m in range(1, 8)]
        for vi in range(N_VBOX):
            sc: list[tuple[CBox, CBox]] = []
            for m in range(7):
                su, cu = u_sc[m]
                shv, chv = v_sc[vi][m]
                sc.append(
                    (
                        (_imul(su, chv), _imul(cu, shv)),
                        (_imul(cu, chv), _ineg(_imul(su, shv))),
                    )
                )
            (s1, c1), (s2h, c2h), (s3h, c3h), (s4h, c4h), (s5h, c5h), (s6h, c6h), (s7h, c7h) = sc

            qv = _csub(_cadd(CONE, _cscale(b0_q, _csub(CONE, c4h))), _cscale(a_q_half, s4h))
            d2v = _cadd(_cadd((D0_q, ZERO), _cscale(D1_q, c2h)), _cscale(D2_q, s2h))
            pv5 = _cadd(
                _cadd(
                    _cadd(_cscale(p5b[0], c1), _cscale(p5b[1], s1)),
                    _cadd(_cscale(p5b[2], c3h), _cscale(p5b[3], s3h)),
                ),
                _cadd(_cscale(p5b[4], c5h), _cscale(p5b[5], s5h)),
            )
            pv6 = _cadd(
                _cadd(
                    _cadd((p6b[0], ZERO), _cscale(p6b[1], c2h)),
                    _cadd(_cscale(p6b[2], s2h), _cscale(p6b[3], c4h)),
                ),
                _cadd(_cadd(_cscale(p6b[4], s4h), _cscale(p6b[5], c6h)), _cscale(p6b[6], s6h)),
            )
            bv3 = _cadd(
                _cadd(_cscale(b3b[0], c1), _cscale(b3b[1], s1)),
                _cadd(_cscale(b3b[2], c3h), _cscale(b3b[3], s3h)),
            )
            bv4 = _cadd(
                _cadd((b4b[0], ZERO), _cscale(b4b[1], c2h)),
                _cadd(_cscale(b4b[2], s2h), _cadd(_cscale(b4b[3], c4h), _cscale(b4b[4], s4h))),
            )
            pv7 = _cadd(
                _cadd(
                    _cadd(_cscale(p7b[0], c1), _cscale(p7b[1], s1)),
                    _cadd(_cscale(p7b[2], c3h), _cscale(p7b[3], s3h)),
                ),
                _cadd(
                    _cadd(_cscale(p7b[4], c5h), _cscale(p7b[5], s5h)),
                    _cadd(_cscale(p7b[6], c7h), _cscale(p7b[7], s7h)),
                ),
            )
            bv5 = _cadd(
                _cadd(
                    _cadd(_cscale(b5b[0], c1), _cscale(b5b[1], s1)),
                    _cadd(_cscale(b5b[2], c3h), _cscale(b5b[3], s3h)),
                ),
                _cadd(_cscale(b5b[4], c5h), _cscale(b5b[5], s5h)),
            )
            q6v: CBox = (_ineg(pv6[0]), _ineg(pv6[1]))

            q_re_lo = qv[0][0]
            q_abs_b = _cabs(qv)
            q_abs_lo, q_abs_hi = q_abs_b[0], q_abs_b[1]
            q6_re_lo = q6v[0][0]
            q6_abs_b = _cabs(q6v)
            q6_abs_lo, q6_abs_hi = q6_abs_b[0], q6_abs_b[1]

            assert q_re_lo > 0 and q_abs_lo > 0
            assert q6_re_lo > 0 and q6_abs_lo > 0
            if q_re_lo < min_q_re:
                min_q_re = q_re_lo
            if q_abs_lo < min_q_abs:
                min_q_abs = q_abs_lo
            if q6_re_lo < min_q6_re:
                min_q6_re = q6_re_lo
            if q6_abs_lo < min_q6_abs:
                min_q6_abs = q6_abs_lo

            p5_hi = _cabs(pv5)[1]
            p6_hi = q6_abs_hi
            b3_hi = _cabs(bv3)[1]
            b4_hi = _cabs(bv4)[1]
            d2_hi = _cabs(d2v)[1]
            p7_hi = _cabs(pv7)[1]
            b5_hi = _cabs(bv5)[1]

            # --- Domain 1: Scale 2 Inner (128 arcs) ---
            r0_hi = (1 / q_abs_lo.sqrt().sqrt()).upper()
            at_hi = (p5_hi * r0_hi / q_abs_lo * td2).upper()
            bt2_hi = (p6_hi * r0_hi * r0_hi / q_abs_lo * td2_sq).upper()

            best_m = arb(-1)
            best_ei = -1
            for ei, tab in enumerate(arc_s2):
                m_eta = arb(10)
                for lhs_lo, w5_hi, w6_hi in tab:
                    m_val = (lhs_lo - (at_hi * w5_hi + bt2_hi * w6_hi)).lower()
                    if m_val < m_eta:
                        m_eta = m_val
                if m_eta > best_m:
                    best_m = m_eta
                    best_ei = ei
            assert best_m > 0 and best_ei >= 0
            if best_m < min_m_s2:
                min_m_s2 = best_m
            eta_s2_hist[best_ei] += 1
            checks_s2 += N_ARCS_S2

            r_tile = (r0_hi * (100 + ETA_S2_NUMS[best_ei]) / 100).upper()
            r2 = (r_tile * r_tile).upper()
            r4 = (r2 * r2).upper()
            m_tile = (
                r4 * (d2_hi / 4 + td2 * r_tile * b3_hi / 4 + td2_sq * r2 * b4_hi / 5)
            ).upper()
            if m_tile > max_m_s2:
                max_m_s2 = m_tile

            # --- Domain 2: Scale 2 Outer (128 arcs) ---
            q6_inv_6 = (1 / _cbrt_pos(q6_abs_lo.sqrt())).upper()
            q6_m1 = (1 / q6_abs_lo).upper()
            q6_m23 = (q6_inv_6**4).upper()
            q6_m56 = (q6_inv_6**5).upper()
            q6_p16_hi = _cbrt_pos(q6_abs_hi.sqrt()).upper()
            q6_p13_hi = (q6_p16_hi * q6_p16_hi).upper()

            c_p5 = (u_disk_s2o * q6_m56 * p5_hi).upper()
            c_q4 = (u2_disk_s2o * q6_m23 * q_abs_hi).upper()
            m_s2o = arb(10)
            for lhs_lo, w4_hi, w5_hi in arc_s2o:
                m_val = (lhs_lo - (c_p5 * w5_hi + c_q4 * w4_hi)).lower()
                if m_val < m_s2o:
                    m_s2o = m_val
            assert m_s2o > 0
            if m_s2o < min_m_s2o:
                min_m_s2o = m_s2o
            checks_s2o += N_ARCS_S2O

            int_g = (
                w_s2o_hi4 * u2_disk_s2o * q6_m23 * d2_hi / 4
                + w_s2o_hi5 * u_disk_s2o * q6_m56 * b3_hi / 4
                + w_s2o_hi6 * q6_m1 * b4_hi / 5
            ).upper()
            if int_g > max_m_s2o_g:
                max_m_s2o_g = int_g

            den_lo = (
                6 * q6_abs_lo
                - 4 * q_abs_hi * u2_disk_s2o * q6_p13_hi / w_s2o_lo2
                - 5 * p5_hi * u_disk_s2o * q6_p16_hi / w_s2o_lo
            ).lower()
            assert den_lo > 0
            num_hi = (
                d2_hi * u2_disk_s2o * q6_p13_hi / w_s2o_lo2
                + arb(5) / 4 * b3_hi * u_disk_s2o * q6_p16_hi / w_s2o_lo
                + arb(6) / 5 * b4_hi
            ).upper()
            int_d = (num_hi / den_lo).upper()
            if int_d > max_m_s2o_d:
                max_m_s2o_d = int_d

            # --- Domain 3: Scale 3 (512 arcs) ---
            u3_hi = (td3 * p7_hi * q6_m1 * q6_inv_6).upper()
            m_s3 = arb(10)
            for lhs_lo, w7_hi in arc_s3:
                m_val = (lhs_lo - u3_hi * w7_hi).lower()
                if m_val < m_s3:
                    m_s3 = m_val
            assert m_s3 > 0
            if m_s3 < min_m_s3:
                min_m_s3 = m_s3
            checks_s3 += N_ARCS_S3

            r_s3_hi = (q6_inv_6 * w_s3_hi).upper()
            r6_s3 = (r_s3_hi**6).upper()
            int_s3 = (r6_s3 * (b4_hi / 5 + td3 * r_s3_hi * b5_hi / 6)).upper()
            if int_s3 > max_m_s3:
                max_m_s3 = int_s3

    return {
        "min_q_re": min_q_re.str(45),
        "min_q_abs": min_q_abs.str(45),
        "min_q6_re": min_q6_re.str(45),
        "min_q6_abs": min_q6_abs.str(45),
        "min_m_s2": min_m_s2.str(45),
        "min_m_s2o": min_m_s2o.str(45),
        "min_m_s3": min_m_s3.str(45),
        "max_m_s2": max_m_s2.str(45),
        "max_m_s2o_g": max_m_s2o_g.str(45),
        "max_m_s2o_d": max_m_s2o_d.str(45),
        "max_m_s3": max_m_s3.str(45),
        "eta_s2_hist": eta_s2_hist,
        "checks_s2": checks_s2,
        "checks_s2o": checks_s2o,
        "checks_s3": checks_s3,
    }


def certify_all_rouche(
    params_path: str = "data/params.txt",
    s2_path: str = "data/remote_s2_h6.txt",
    s3_path: str = "data/remote_s3_h6.txt",
    roots_s2_path: str = "data/roots_s2_h6.txt",
    roots_s3_path: str = "data/roots_s3_h6.txt",
) -> dict[str, list[tuple[str, int, int]]]:
    ctx.prec = PREC
    params_raw = Path(params_path).read_text(encoding="utf-8").split()
    s2_raw = Path(s2_path).read_text(encoding="utf-8").split()
    s3_raw = Path(s3_path).read_text(encoding="utf-8").split()
    roots_s2 = [int(x) for x in Path(roots_s2_path).read_text(encoding="utf-8").split()]
    roots_s3 = [int(x) for x in Path(roots_s3_path).read_text(encoding="utf-8").split()]
    assert len(params_raw) == 13 and len(s2_raw) == 23 and len(s3_raw) == 15
    assert len(roots_s2) == 21 and len(roots_s3) == 14
    assert roots_s2[-1] + 1 + 5 == 555
    assert roots_s3[-1] + 1 + 5 == 305

    for en in ETA_S2_NUMS:
        assert en * en < 2 * 100 * 100
    assert ETA_S2O_NUM < 100 and ETA_S3_NUM < 100

    _verify_harmonic_identities([Fraction(s) for s in params_raw])

    workers = min(4, os.cpu_count() or 1)
    chunk = N_TILES // workers
    tasks = [
        (
            w * chunk,
            N_TILES if w + 1 == workers else (w + 1) * chunk,
            params_path,
            s2_path,
            s3_path,
        )
        for w in range(workers)
    ]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            parts = list(pool.map(_worker_tiles, tasks))
    else:
        parts = [_worker_tiles(tasks[0])]

    min_q_re = min(arb(p["min_q_re"]).lower() for p in parts)
    min_q_abs = min(arb(p["min_q_abs"]).lower() for p in parts)
    min_q6_re = min(arb(p["min_q6_re"]).lower() for p in parts)
    min_q6_abs = min(arb(p["min_q6_abs"]).lower() for p in parts)
    min_m_s2 = min(arb(p["min_m_s2"]).lower() for p in parts)
    min_m_s2o = min(arb(p["min_m_s2o"]).lower() for p in parts)
    min_m_s3 = min(arb(p["min_m_s3"]).lower() for p in parts)
    max_m_s2 = max(arb(p["max_m_s2"]).upper() for p in parts)
    max_m_s2o_g = max(arb(p["max_m_s2o_g"]).upper() for p in parts)
    max_m_s2o_d = max(arb(p["max_m_s2o_d"]).upper() for p in parts)
    max_m_s3 = max(arb(p["max_m_s3"]).upper() for p in parts)
    eta_s2_hist = [sum(p["eta_s2_hist"][i] for p in parts) for i in range(len(ETA_S2_NUMS))]
    checks_s2 = sum(int(p["checks_s2"]) for p in parts)
    checks_s2o = sum(int(p["checks_s2o"]) for p in parts)
    checks_s3 = sum(int(p["checks_s3"]) for p in parts)

    assert sum(eta_s2_hist) == TILES
    assert checks_s2 == TILES * N_ARCS_S2 == 1_048_576
    assert checks_s2o == TILES * N_ARCS_S2O == 1_048_576
    assert checks_s3 == TILES * N_ARCS_S3 == 4_194_304
    assert checks_s2 + checks_s2o + checks_s3 == 6_291_456

    rho = arb(1) / 20
    exp_fac = (2 / ((arb(N_QUAD) * rho).exp() - 1)).upper()

    # Scale 2 Inner tails
    h2 = arb(s2_raw[22])
    td2 = arb(53) / 100
    x_disk_s2_lo = ((td2 * td2) / h2).lower()
    x_eval_s2 = arb(555) / 100
    r_cauchy_s2 = arb(5) / 100
    ratio_s2 = (x_eval_s2 / x_disk_s2_lo).upper()
    assert ratio_s2 < arb("0.645")
    four_s2 = (max_m_s2 * exp_fac).upper()
    cv_s2 = (max_m_s2 * (ratio_s2 ** (ORDER_S2 + 1)) / (1 - ratio_s2)).upper()
    cd_s2 = (cv_s2 / r_cauchy_s2).upper()

    assert min_q_re > arb("0.565") and min_q_abs > arb("0.565")
    assert min_m_s2 > arb("0.05") and max_m_s2 < arb("11")
    assert x_disk_s2_lo > arb("8.623")
    assert four_s2 < arb("3e-88") and cv_s2 < arb("1e-63") and cd_s2 < arb("2e-62")

    # Scale 2 Outer tails
    v_disk_s2o = arb(1) / 10_000
    v_eval_s2o = arb(1) / 10**11
    r_cauchy_s2o = arb(1) / 10**12
    ratio_s2o = (v_eval_s2o / v_disk_s2o).upper()
    four_s2o_g = (max_m_s2o_g * exp_fac).upper()
    four_s2o_d = (max_m_s2o_d * exp_fac).upper()
    cv_s2o = (max_m_s2o_g * (ratio_s2o ** (ORDER_S2O + 1)) / (1 - ratio_s2o)).upper()
    cd_s2o = (cv_s2o / r_cauchy_s2o).upper()

    assert min_q6_re > arb("0.043") and min_q6_abs > arb("0.043")
    assert min_m_s2o > arb("0.72") and max_m_s2o_g < arb("4") and max_m_s2o_d < arb("1.5")
    assert four_s2o_g < arb("1e-88") and four_s2o_d < arb("4e-89")
    assert cv_s2o < arb("4e-63") and cd_s2o < arb("4e-51")

    # Scale 3 tails
    h3 = arb(s3_raw[14])
    td3 = arb(91) / 1000
    x_disk_s3_lo = ((td3 * td3) / h3).lower()
    x_eval_s3 = arb(305) / 100
    r_cauchy_s3 = arb(5) / 100
    ratio_s3 = (x_eval_s3 / x_disk_s3_lo).upper()
    assert ratio_s3 < arb("0.74")
    four_s3 = (max_m_s3 * exp_fac).upper()
    cv_s3 = (max_m_s3 * (ratio_s3 ** (ORDER_S3 + 1)) / (1 - ratio_s3)).upper()
    cd_s3 = (cv_s3 / r_cauchy_s3).upper()

    assert min_m_s3 > arb("0.25") and max_m_s3 < arb("27")
    assert x_disk_s3_lo > arb("4.134")
    assert four_s3 < arb("7e-88") and cv_s3 < arb("6e-38") and cd_s3 < arb("2e-36")

    rows_s2: list[tuple[str, int, int]] = [
        ("tiles", TILES, 1),
        ("arcs_per_tile", N_ARCS_S2, 1),
        ("total_checks", checks_s2, 1),
        ("rho", 1, 20),
        ("t_disk", 53, 100),
        ("x_eval", 555, 100),
        ("r_cauchy", 1, 20),
        ("taylor_order", ORDER_S2, 1),
        ("n_quad", N_QUAD, 1),
    ]
    for en, cnt in zip(ETA_S2_NUMS, eta_s2_hist, strict=True):
        rows_s2.append((f"eta_{en}_count", cnt, 1))
    rows_s2.extend(
        [
            ("q_re_min", _floor_scaled(min_q_re, SCALE_12), SCALE_12),
            ("q_abs_min", _floor_scaled(min_q_abs, SCALE_12), SCALE_12),
            ("rouche_margin_min", _floor_scaled(min_m_s2, SCALE_12), SCALE_12),
            ("m_int_max", _ceil_scaled(max_m_s2, SCALE_12), SCALE_12),
            ("x_disk_min", _floor_scaled(x_disk_s2_lo, SCALE_12), SCALE_12),
            ("fourier_tail_max", _ceil_scaled(four_s2, SCALE_FOURIER), SCALE_FOURIER),
            ("cauchy_val_max", _ceil_scaled(cv_s2, SCALE_CAUCHY_S2_VAL), SCALE_CAUCHY_S2_VAL),
            ("cauchy_der_max", _ceil_scaled(cd_s2, SCALE_CAUCHY_S2_DER), SCALE_CAUCHY_S2_DER),
        ]
    )

    rows_s2o: list[tuple[str, int, int]] = [
        ("tiles", TILES, 1),
        ("arcs_per_tile", N_ARCS_S2O, 1),
        ("total_checks", checks_s2o, 1),
        ("rho", 1, 20),
        ("eta", ETA_S2O_NUM, 100),
        ("u_disk", 1, 100),
        ("v_disk", 1, 10_000),
        ("v_eval", 1, 10**11),
        ("r_cauchy", 1, 10**12),
        ("taylor_order", ORDER_S2O, 1),
        ("n_quad", N_QUAD, 1),
        ("q6_re_min", _floor_scaled(min_q6_re, SCALE_12), SCALE_12),
        ("q6_abs_min", _floor_scaled(min_q6_abs, SCALE_12), SCALE_12),
        ("rouche_margin_min", _floor_scaled(min_m_s2o, SCALE_12), SCALE_12),
        ("m_int_g_max", _ceil_scaled(max_m_s2o_g, SCALE_12), SCALE_12),
        ("m_int_d_max", _ceil_scaled(max_m_s2o_d, SCALE_12), SCALE_12),
        ("fourier_tail_g_max", _ceil_scaled(four_s2o_g, SCALE_FOURIER), SCALE_FOURIER),
        ("fourier_tail_d_max", _ceil_scaled(four_s2o_d, SCALE_FOURIER), SCALE_FOURIER),
        ("cauchy_val_max", _ceil_scaled(cv_s2o, SCALE_CAUCHY_S2O_VAL), SCALE_CAUCHY_S2O_VAL),
        ("cauchy_der_max", _ceil_scaled(cd_s2o, SCALE_CAUCHY_S2O_DER), SCALE_CAUCHY_S2O_DER),
    ]

    rows_s3: list[tuple[str, int, int]] = [
        ("tiles", TILES, 1),
        ("arcs_per_tile", N_ARCS_S3, 1),
        ("total_checks", checks_s3, 1),
        ("rho", 1, 20),
        ("eta", ETA_S3_NUM, 100),
        ("t_disk", 91, 1000),
        ("x_eval", 305, 100),
        ("r_cauchy", 1, 20),
        ("taylor_order", ORDER_S3, 1),
        ("n_quad", N_QUAD, 1),
        ("q6_re_min", _floor_scaled(min_q6_re, SCALE_12), SCALE_12),
        ("q6_abs_min", _floor_scaled(min_q6_abs, SCALE_12), SCALE_12),
        ("rouche_margin_min", _floor_scaled(min_m_s3, SCALE_12), SCALE_12),
        ("m_int_max", _ceil_scaled(max_m_s3, SCALE_12), SCALE_12),
        ("x_disk_min", _floor_scaled(x_disk_s3_lo, SCALE_12), SCALE_12),
        ("fourier_tail_max", _ceil_scaled(four_s3, SCALE_FOURIER), SCALE_FOURIER),
        ("cauchy_val_max", _ceil_scaled(cv_s3, SCALE_CAUCHY_S3_VAL), SCALE_CAUCHY_S3_VAL),
        ("cauchy_der_max", _ceil_scaled(cd_s3, SCALE_CAUCHY_S3_DER), SCALE_CAUCHY_S3_DER),
    ]

    return {
        "rouche_s2_h6.tsv": rows_s2,
        "rouche_s2_outer_h6.tsv": rows_s2o,
        "rouche_s3_h6.tsv": rows_s3,
    }


def format_rows(rows: list[tuple[str, int, int]]) -> str:
    return "".join(f"{k}\t{n}\t{d}\n" for k, n, d in rows)


def main() -> None:
    parser = argparse.ArgumentParser(description="Certify all 6,291,456 complex-tile Rouche checks.")
    parser.add_argument("--write", action="store_true", help="Write TSV files to data/")
    parser.add_argument("--outdir", type=str, default=None, help="Write TSV files to DIR")
    args = parser.parse_args()

    results = certify_all_rouche()
    if args.write:
        for fname, rows in results.items():
            Path("data", fname).write_text(format_rows(rows), encoding="utf-8")
        print("Wrote 3 Rouche certificates (6,291,456 checks) to data/.", file=sys.stderr)
    elif args.outdir is not None:
        out_p = Path(args.outdir)
        out_p.mkdir(parents=True, exist_ok=True)
        for fname, rows in results.items():
            (out_p / fname).write_text(format_rows(rows), encoding="utf-8")
        print(f"Wrote 3 Rouche certificates (6,291,456 checks) to {out_p}.", file=sys.stderr)
    else:
        for fname, rows in results.items():
            expected = Path("data", fname).read_text(encoding="utf-8")
            actual = format_rows(rows)
            assert actual == expected, f"Mismatch against data/{fname}"
        print(
            "6,291,456 complex-tile Rouche checks verified identically against "
            "data/rouche_s2_h6.tsv, data/rouche_s2_outer_h6.tsv, data/rouche_s3_h6.tsv."
        )


if __name__ == "__main__":
    main()
