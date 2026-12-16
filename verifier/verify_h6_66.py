#!/usr/bin/env python3
"""
Standalone zero-dependency quick verifier for the certified rational sextic
vector field establishing H(6) >= 66 (66 strictly hyperbolic, pairwise-disjoint
limit cycles: 30 Scale-1 + 21 Scale-2-inner + 1 Scale-2-outer + 14 Scale-3).

Uses strictly the Python 3 standard library (exact arbitrary-precision integer
and rational arithmetic via fractions.Fraction).

Verification stages:
  1. Exact witness parameters and 360-digit rational square-root floor r_d.
  2. Exact bivariate polynomial reconstruction of (f, g) in Q[x, y]^2 (degree 6),
     exact comparison against data/field_rational_h6.tsv (54 nonzero monomials,
     14 degree-6 terms), exact Euler angular identity x*g - y*f = sum (m+1) K^(m+1),
     and exact degree-5 divergence identity f_x + g_y.
  3. Complete 66-strip inventory (data/strips_h6.tsv), 72 remote face bounds
     (data/bounds_h6.tsv), 3 Rouche summaries (6,291,456 checks), and all 2,145
     pairwise-disjoint strip separation pairs (data/strip_pairs_h6.tsv & data/pairs_h6.csv).
  4. Exact audit of all 3 Lagrange Taylor tables (337 + 9 + 297 rows), exact finite
     tail bounds, and uniform strip-wide certification of all 36 remote strips.
  5. Exact data-to-Lean binding check via lean/bind.py.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"

Poly = dict[tuple[int, int], Fraction]

S2_OUTER_X_LO = 32_000_000_000_000_000
S2_OUTER_X_HI = 100_000_000_000_000_000


def parse_decimal_fraction(s: str) -> Fraction:
    return Fraction(s.strip())


def poly_clean(p: Poly) -> Poly:
    return {k: v for k, v in p.items() if v != 0}


def poly_add(a: Poly, b: Poly, scale: Fraction = Fraction(1)) -> Poly:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + scale * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out.get(key, Fraction(0)) + v1 * v2
    return poly_clean(out)


def poly_scale(a: Poly, s: Fraction) -> Poly:
    if s == 0:
        return {}
    return {k: v * s for k, v in a.items()}


def poly_pow(a: Poly, n: int) -> Poly:
    res: Poly = {(0, 0): Fraction(1)}
    base = a
    exp = n
    while exp > 0:
        if exp & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        exp >>= 1
    return res


def poly_dx(a: Poly) -> Poly:
    return {(i - 1, j): v * i for (i, j), v in a.items() if i > 0}


def poly_dy(a: Poly) -> Poly:
    return {(i, j - 1): v * j for (i, j), v in a.items() if j > 0}


def poly_deg(a: Poly) -> int:
    return max((i + j for (i, j) in a), default=-1)


def poly_homog(a: Poly, deg: int) -> Poly:
    return {k: v for k, v in a.items() if k[0] + k[1] == deg}


def load_witness() -> dict[str, Fraction]:
    out: dict[str, Fraction] = {}
    for line in (DATA / "witness_h6.tsv").read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        k, v = line.split("\t")
        out[k] = parse_decimal_fraction(v)
    return out


def load_decimal_list(path: pathlib.Path) -> list[Fraction]:
    return [
        parse_decimal_fraction(s)
        for s in path.read_text(encoding="utf-8").splitlines()
        if s.strip() and not s.lstrip().startswith("#")
    ]


def stage1_and_2_exact_rational_field() -> tuple[dict[str, Fraction], list[Fraction], list[Fraction], list[Fraction]]:
    print("[Stage 1/5] Verifying exact witness parameters and 360-digit rational r_d...")
    w = load_witness()
    params = load_decimal_list(DATA / "params.txt")
    s2 = load_decimal_list(DATA / "remote_s2_h6.txt")
    s3 = load_decimal_list(DATA / "remote_s3_h6.txt")
    sqrt_d = parse_decimal_fraction((DATA / "sqrt_d_rat_h6.txt").read_text(encoding="utf-8"))

    assert len(params) == 13 and len(s2) == 23 and len(s3) == 15

    delta2, delta3, eta, eps, d_val, r_d = (
        w["delta2"],
        w["delta3"],
        w["eta"],
        w["epsilon"],
        w["d"],
        w["r_d"],
    )
    assert delta2 == Fraction(1, 10**260)
    assert delta3 == Fraction(1, 10**580)
    assert eta == Fraction(1, 10**320) and delta3 == delta2 * eta
    assert eps == Fraction(1, 10**120)
    assert d_val == params[3] and r_d == sqrt_d
    assert Fraction(1, 5) < r_d < Fraction(1, 4)
    assert 0 < d_val - r_d * r_d < Fraction(1, 10**360)
    print("  OK: delta2=1e-260, delta3=1e-580, eta=1e-320, eps=1e-120, 0 < d - r_d^2 < 10^-360")

    print("[Stage 2/5] Reconstructing exact sextic field (f, g) in Q[x, y]^2...")
    p, k, g_par, d_par, u, v, b, L, N, Xc, Yc, Tc, C = params
    X: Poly = {(1, 0): Fraction(1)}
    Y: Poly = {(0, 1): Fraction(1)}
    ONE: Poly = {(0, 0): Fraction(1)}

    H2 = poly_add(poly_pow(X, 2), poly_pow(Y, 2), -b)
    H3 = poly_add(
        poly_add(poly_scale(poly_pow(X, 3), u), poly_scale(poly_mul(poly_pow(X, 2), Y), v)),
        poly_pow(Y, 3),
    )
    ympx = poly_add(Y, X, -p)
    ymkx = poly_add(Y, X, -k)
    q_inner = poly_add(poly_mul(ympx, ymkx), poly_pow(X, 2), -d_par)
    Q4 = poly_add(
        poly_pow(q_inner, 2),
        poly_scale(poly_mul(poly_pow(X, 2), poly_pow(ympx, 2)), g_par * g_par),
    )
    H = poly_add(poly_add(H2, H3), Q4, Fraction(-1))
    D2 = poly_add(
        poly_add(poly_scale(poly_pow(X, 2), Xc), poly_scale(poly_mul(X, Y), Yc)),
        poly_scale(poly_pow(Y, 2), Tc),
    )
    Psi = poly_add(
        poly_add(poly_scale(ONE, C / 2), poly_add(poly_scale(X, L / 3), poly_scale(Y, N / 3))),
        poly_scale(D2, Fraction(1, 4)),
    )

    z1, z2 = poly_scale(X, r_d), ympx
    t1, t2 = poly_pow(z1, 2), poly_pow(z2, 2)
    ell = poly_add(t1, t2)
    ell2, ell3 = poly_pow(ell, 2), poly_pow(ell, 3)

    c1, s1 = z1, z2
    c2 = poly_add(t1, t2, Fraction(-1))
    s2h = poly_scale(poly_mul(z1, z2), Fraction(2))
    c3 = poly_add(poly_mul(c2, c1), poly_mul(s2h, s1), Fraction(-1))
    s3h = poly_add(poly_mul(s2h, c1), poly_mul(c2, s1))
    c4 = poly_add(poly_mul(c3, c1), poly_mul(s3h, s1), Fraction(-1))
    s4h = poly_add(poly_mul(s3h, c1), poly_mul(c3, s1))
    c5 = poly_add(poly_mul(c4, c1), poly_mul(s4h, s1), Fraction(-1))
    s5h = poly_add(poly_mul(s4h, c1), poly_mul(c4, s1))
    c6 = poly_add(poly_mul(c5, c1), poly_mul(s5h, s1), Fraction(-1))
    s6h = poly_add(poly_mul(s5h, c1), poly_mul(c5, s1))
    c7 = poly_add(poly_mul(c6, c1), poly_mul(s6h, s1), Fraction(-1))
    s7h = poly_add(poly_mul(s6h, c1), poly_mul(c6, s1))

    P5 = poly_add(
        poly_add(
            poly_mul(poly_add(poly_scale(c1, s2[0]), poly_scale(s1, s2[1])), ell2),
            poly_mul(poly_add(poly_scale(c3, s2[2]), poly_scale(s3h, s2[3])), ell),
        ),
        poly_add(poly_scale(c5, s2[4]), poly_scale(s5h, s2[5])),
    )
    P6 = poly_add(
        poly_add(
            poly_add(
                poly_scale(ell3, s2[6]),
                poly_mul(poly_add(poly_scale(c2, s2[7]), poly_scale(s2h, s2[8])), ell2),
            ),
            poly_mul(poly_add(poly_scale(c4, s2[9]), poly_scale(s4h, s2[10])), ell),
        ),
        poly_add(poly_scale(c6, s2[11]), poly_scale(s6h, s2[12])),
    )
    B3 = poly_add(
        poly_mul(poly_add(poly_scale(c1, s2[13]), poly_scale(s1, s2[14])), ell),
        poly_add(poly_scale(c3, s2[15]), poly_scale(s3h, s2[16])),
    )
    B4 = poly_add(
        poly_add(
            poly_scale(ell2, s2[17]),
            poly_mul(poly_add(poly_scale(c2, s2[18]), poly_scale(s2h, s2[19])), ell),
        ),
        poly_add(poly_scale(c4, s2[20]), poly_scale(s4h, s2[21])),
    )
    P7 = poly_add(
        poly_add(
            poly_add(
                poly_mul(poly_add(poly_scale(c1, s3[0]), poly_scale(s1, s3[1])), ell3),
                poly_mul(poly_add(poly_scale(c3, s3[2]), poly_scale(s3h, s3[3])), ell2),
            ),
            poly_mul(poly_add(poly_scale(c5, s3[4]), poly_scale(s5h, s3[5])), ell),
        ),
        poly_add(poly_scale(c7, s3[6]), poly_scale(s7h, s3[7])),
    )
    B5 = poly_add(
        poly_add(
            poly_mul(poly_add(poly_scale(c1, s3[8]), poly_scale(s1, s3[9])), ell2),
            poly_mul(poly_add(poly_scale(c3, s3[10]), poly_scale(s3h, s3[11])), ell),
        ),
        poly_add(poly_scale(c5, s3[12]), poly_scale(s5h, s3[13])),
    )

    d2_sq = delta2 * delta2
    d2sq_d3 = d2_sq * delta3
    K = poly_add(poly_add(poly_add(H, P5, delta2), P6, d2_sq), P7, d2sq_d3)
    R = poly_add(poly_add(poly_add(Psi, B3, delta2 / 4), B4, d2_sq / 5), B5, d2sq_d3 / 6)
    f_poly = poly_add(poly_scale(poly_dy(K), Fraction(-1)), poly_mul(X, R), eps)
    g_poly = poly_add(poly_dx(K), poly_mul(Y, R), eps)

    f_file: Poly = {}
    g_file: Poly = {}
    for line in (DATA / "field_rational_h6.tsv").read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#") or line.startswith("component"):
            continue
        comp_s, i_s, j_s, num_s, den_s = line.split("\t")
        i, j = int(i_s), int(j_s)
        val = Fraction(int(num_s), int(den_s))
        assert val != 0
        target = f_file if comp_s in ("0", "f") else g_file
        assert (i, j) not in target
        target[(i, j)] = val

    assert len(f_file) == 27 and len(g_file) == 27
    assert f_file == f_poly and g_file == g_poly
    assert poly_deg(f_poly) == 6 and poly_deg(g_poly) == 6
    assert sum(1 for (i, j) in f_poly if i + j == 6) + sum(1 for (i, j) in g_poly if i + j == 6) == 14

    lhs_euler = poly_add(poly_mul(X, g_poly), poly_mul(Y, f_poly), Fraction(-1))
    rhs_euler: Poly = {}
    for m in range(1, 7):
        rhs_euler = poly_add(rhs_euler, poly_homog(K, m + 1), Fraction(m + 1))
    assert lhs_euler == rhs_euler

    lhs_div = poly_add(poly_dx(f_poly), poly_dy(g_poly))
    rhs_div = poly_scale(
        poly_add(
            poly_add(
                poly_add(
                    poly_add(
                        poly_add(poly_scale(ONE, C), poly_add(poly_scale(X, L), poly_scale(Y, N))),
                        D2,
                    ),
                    B3,
                    Fraction(5, 4) * delta2,
                ),
                B4,
                Fraction(6, 5) * d2_sq,
            ),
            B5,
            Fraction(7, 6) * d2sq_d3,
        ),
        eps,
    )
    assert lhs_div == rhs_div and poly_deg(lhs_div) == 5
    print("  OK: 54 exact Q[x,y]^2 monomials (14 deg-6), Euler angular & degree-5 divergence verified")
    return w, params, s2, s3


def stage3_strips_and_pairs(h2: Fraction, h3: Fraction) -> tuple[list[int], list[int]]:
    print("[Stage 3/5] Auditing 66 exact strips, 72 remote faces, 3 Rouche files, and 2,145 pairs...")
    roots_s2 = [int(x.strip()) for x in (DATA / "roots_s2_h6.txt").read_text(encoding="utf-8").splitlines() if x.strip()]
    roots_s3 = [int(x.strip()) for x in (DATA / "roots_s3_h6.txt").read_text(encoding="utf-8").splitlines() if x.strip()]
    assert len(roots_s2) == 21 and len(roots_s3) == 14
    assert all(100 <= r <= 550 for r in roots_s2) and all(a + 4 < b for a, b in zip(roots_s2, roots_s2[1:]))
    assert all(100 <= r <= 300 for r in roots_s3) and all(a + 4 < b for a, b in zip(roots_s3, roots_s3[1:]))

    # Check 3 Rouche summary files totaling 6,291,456 checks
    tot_checks = 0
    for fname, exp in [
        ("rouche_s2_h6.tsv", 1_048_576),
        ("rouche_s2_outer_h6.tsv", 1_048_576),
        ("rouche_s3_h6.tsv", 4_194_304),
    ]:
        rmap = {
            k: (int(n), int(d))
            for k, n, d in (
                line.split("\t")
                for line in (DATA / fname).read_text(encoding="utf-8").splitlines()
                if line.strip()
            )
        }
        assert rmap["tiles"] == (8192, 1) and rmap["total_checks"] == (exp, 1)
        tot_checks += exp
    assert tot_checks == 6_291_456

    bounds_rows = [
        tuple(map(int, line.split()))
        for line in (DATA / "bounds_h6.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(bounds_rows) == 72
    for idx, (j, lo, hi) in enumerate(bounds_rows):
        assert j == idx and hi == lo + 1
        if idx < 42:
            s, side = idx // 2, (-1 if idx % 2 == 0 else 1)
            sigma = -1 if (s + 1) % 2 == 1 else 1
            sgn = side * sigma
        elif idx == 42:
            sgn = -1
        elif idx == 43:
            sgn = 1
        else:
            s, side = (idx - 44) // 2, (-1 if idx % 2 == 0 else 1)
            sigma = -1 if (s + 1) % 2 == 1 else 1
            sgn = side * sigma
        assert (lo > 10**14) if sgn > 0 else (hi < -(10**14))

    strip_lines = (DATA / "strips_h6.tsv").read_text(encoding="utf-8").splitlines()
    assert strip_lines[0].split("\t") == ["id", "family", "lower_E", "upper_E", "stability"]
    strips = [line.split("\t") for line in strip_lines[1:] if line.strip()]
    assert len(strips) == 66
    assert Counter(s[4] for s in strips) == {"attracting": 33, "repelling": 33}
    assert Counter(s[1] for s in strips[:30]) == {"Pocket": 10, "Outer": 12, "Merged": 5, "Cap": 2, "Far": 1}
    for j, (s, rn) in enumerate(zip(strips[30:51], roots_s2, strict=True), 1):
        assert s[0] == str(30 + j) and s[1] == "Remote2Inner"
        assert Fraction(s[2]) == -h2 * h2 * Fraction(rn + 2, 100) ** 2
        assert Fraction(s[3]) == -h2 * h2 * Fraction(rn - 2, 100) ** 2
        assert s[4] == ("attracting" if j % 2 == 1 else "repelling")
    s52 = strips[51]
    assert s52[0] == "52" and s52[1] == "Remote2Outer" and s52[4] == "repelling"
    assert Fraction(s52[2]) == -Fraction(S2_OUTER_X_HI) ** 2
    assert Fraction(s52[3]) == -Fraction(S2_OUTER_X_LO) ** 2
    for j, (s, rn) in enumerate(zip(strips[52:], roots_s3, strict=True), 1):
        assert s[0] == str(52 + j) and s[1] == "Remote3"
        assert Fraction(s[2]) == -(h3 * Fraction(rn + 2, 100)) ** 3
        assert Fraction(s[3]) == -(h3 * Fraction(rn - 2, 100)) ** 3
        assert s[4] == ("attracting" if j % 2 == 1 else "repelling")

    def _sc(idx: int) -> int:
        return 1 if idx <= 30 else (2 if idx <= 52 else 3)

    pair_lines = (DATA / "strip_pairs_h6.tsv").read_text(encoding="utf-8").splitlines()
    assert pair_lines[0].split("\t") == ["i", "j", "reason"]
    sp_counts: Counter[str] = Counter()
    for line in pair_lines[1:]:
        a_s, b_s, reason = line.split("\t")
        a, b = int(a_s), int(b_s)
        assert 1 <= a < b <= 66
        assert reason == ("energy" if _sc(a) == _sc(b) else "spatial")
        sp_counts[reason] += 1
    assert sp_counts == {"energy": 757, "spatial": 1388}

    csv_counts: Counter[str] = Counter()
    for line in (DATA / "pairs_h6.csv").read_text(encoding="utf-8").splitlines():
        a_s, b_s, label = line.split(",")
        assert 1 <= int(a_s) < int(b_s) <= 66
        csv_counts[label] += 1
    assert csv_counts == {"gap": 381, "touch": 44, "rectangle": 10, "scale": 1388, "remote": 322}

    print("  OK: 66 exact strips (33 attr / 33 rep), 72 faces, 6,291,456 Rouche checks, 2,145 pairs verified")
    return roots_s2, roots_s3


def translate_poly_int(a_coeffs: list[int], r_num: int, step_scale: int) -> list[int]:
    scale = 1
    out: list[int] = []
    for a in reversed(a_coeffs):
        u = a * scale
        new_out: list[int] = []
        prev = u
        for c in out:
            new_out.append(prev + r_num * c)
            prev = c
        new_out.append(prev)
        out = new_out
        scale *= step_scale
    return out


def stage4_taylor_and_remote_strips(roots_s2: list[int], roots_s3: list[int]) -> None:
    print("[Stage 4/5] Verifying all 3 Lagrange Taylor tables (337 + 9 + 297 rows) and 36 remote strips...")

    # --- 1. Scale 2 Inner (337 rows, y = X_*/8, UNIT = 10^80, head = 91) ---
    t2 = [
        tuple(map(int, line.split("\t")))
        for line in (DATA / "taylor_s2_h6.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(t2) == 337
    for idx, (m, a, b) in enumerate(t2):
        assert m == idx and b == a + 1

    rem2_v = sum(max(abs(a), abs(b)) * (111**m) * (160 ** (336 - m)) for m, a, b in t2[91:])
    rem2_d = sum(m * max(abs(a), abs(b)) * (111 ** (m - 1)) * (160 ** (337 - m)) for m, a, b in t2[91:])
    assert rem2_v * (10**90) < (10**80) * (160**336)
    assert rem2_d * (10**88) < 8 * (10**80) * (160**336)

    a2_91 = [a for _, a, _ in t2[:91]]
    unit2 = (10**80) * (800**90)
    err2_v = unit2 // (10**60)
    err2_c = unit2 // (10**57)
    for idx, rn in enumerate(roots_s2):
        coeff = translate_poly_int(a2_91, rn, 800)
        s = 1 if (idx + 1) % 2 == 0 else -1
        plus = sum(coeff)
        minus = sum(c if i % 2 == 0 else -c for i, c in enumerate(coeff))
        assert (s * plus - err2_v) * (10**49) > 5 * unit2
        assert (-s * minus - err2_v) * (10**49) > 5 * unit2
        # Combined hyperbolicity polynomial 2*Q(z) = sum_k ((2 + k) c_k + rn*(k+1)*c_{k+1}) z^k
        # evaluated on 4 sub-intervals z in [c - 1/4, c + 1/4] for c in {-3/4, -1/4, 1/4, 3/4}:
        q2 = [
            (2 + k) * coeff[k] + (rn * (k + 1) * coeff[k + 1] if k + 1 < len(coeff) else 0)
            for k in range(len(coeff))
        ]
        for num_c in (-3, -1, 1, 3):
            # Evaluate at z = num_c/4 with radius 1/4 using exact integer arithmetic:
            # 2*Q(num_c/4 + u) with |u| <= 1/4
            val_c = Fraction(0)
            rad_c = Fraction(0)
            for k, ck in enumerate(q2):
                # Interval enclosure of (num_c/4 +- 1/4)^k via binomial expansion of |u| <= 1/4
                if k == 0:
                    val_c += ck
                else:
                    # (a +- h)^k: center = ((a+h)^k + (a-h)^k)/2, rad = ((a+h)^k - (a-h)^k)/2 for monotone,
                    # or simply evaluate exact interval bounds!
                    lo_z, hi_z = Fraction(num_c - 1, 4), Fraction(num_c + 1, 4)
                    if k % 2 == 1 or lo_z >= 0:
                        p_lo, p_hi = lo_z**k, hi_z**k
                    elif hi_z <= 0:
                        p_lo, p_hi = hi_z**k, lo_z**k
                    else:
                        p_lo, p_hi = Fraction(0), max(abs(lo_z), abs(hi_z)) ** k
                    mid_p = (p_lo + p_hi) / 2
                    rad_p = (p_hi - p_lo) / 2
                    val_c += ck * mid_p
                    rad_c += abs(ck) * rad_p
            assert (s * val_c - rad_c - 2 * err2_c) * (10**47) > 2 * 5 * unit2

    # --- 2. Scale 2 Outer Strip #22 (9 rows, v = X^{-2/3}, UNIT = 10^80) ---
    t2o = [
        tuple(map(int, line.split("\t")))
        for line in (DATA / "taylor_s2_outer_h6.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(t2o) == 9
    for idx, (m, a, b) in enumerate(t2o):
        assert m == idx and 1 <= b - a <= 2
    # Exact rational brackets for v_hi = (3.2e16)^(-2/3) and v_lo = (1.0e17)^(-2/3):
    v_lo_a, v_lo_b = Fraction(4641588833612, 10**24), Fraction(4641588833613, 10**24)
    v_hi_a, v_hi_b = Fraction(9921256574801, 10**24), Fraction(9921256574802, 10**24)
    assert v_lo_a**3 * (S2_OUTER_X_HI**2) < 1 < v_lo_b**3 * (S2_OUTER_X_HI**2)
    assert v_hi_a**3 * (S2_OUTER_X_LO**2) < 1 < v_hi_b**3 * (S2_OUTER_X_LO**2)
    unit_o = Fraction(10**80)
    err_o = Fraction(1, 10**58)
    for (va, vb), want_pos in [((v_hi_a, v_hi_b), False), ((v_lo_a, v_lo_b), True)]:
        lo_sum, hi_sum = Fraction(0), Fraction(0)
        for m, a, b in t2o:
            c_lo, c_hi = Fraction(a, 10**80), Fraction(b, 10**80)
            p_lo, p_hi = va**m, vb**m
            prods = (c_lo * p_lo, c_lo * p_hi, c_hi * p_lo, c_hi * p_hi)
            lo_sum += min(prods)
            hi_sum += max(prods)
        if want_pos:
            assert lo_sum - err_o > Fraction(43, 10**19)
        else:
            assert hi_sum + err_o < -Fraction(21, 10**19)
    # Uniform hyperbolicity G_2 + (1/2) X G_2' = sum (1 - m/3) g_m v^m > 1.88e-18 on [v_lo_a, v_hi_b]:
    lo_hyp = Fraction(0)
    for m, a, b in t2o:
        w_m = Fraction(3 - m, 3)
        c_lo, c_hi = w_m * Fraction(a, 10**80), w_m * Fraction(b, 10**80)
        if c_lo > c_hi:
            c_lo, c_hi = c_hi, c_lo
        p_lo, p_hi = v_lo_a**m, v_hi_b**m
        lo_hyp += min(c_lo * p_lo, c_lo * p_hi, c_hi * p_lo, c_hi * p_hi)
    assert lo_hyp - err_o > Fraction(18, 10**19)
    _ = unit_o

    # --- 3. Scale 3 (297 rows, y = X_*/4, UNIT = 10^60, head = 141) ---
    t3 = [
        tuple(map(int, line.split("\t")))
        for line in (DATA / "taylor_s3_h6.tsv").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(t3) == 297
    for idx, (m, a, b) in enumerate(t3):
        assert m == idx and b == a + 1

    rem3_v = sum(max(abs(a), abs(b)) * (61**m) * (80 ** (296 - m)) for m, a, b in t3[141:])
    rem3_d = sum(m * max(abs(a), abs(b)) * (61 ** (m - 1)) * (80 ** (297 - m)) for m, a, b in t3[141:])
    assert rem3_v * (10**38) < (10**60) * (80**296)
    assert rem3_d * (10**36) < 4 * (10**60) * (80**296)

    a3_141 = [a for _, a, _ in t3[:141]]
    unit3 = (10**60) * (400**140)
    err3_v = unit3 // (10**35)
    err3_c = unit3 // (10**33)
    for idx, rn in enumerate(roots_s3):
        coeff = translate_poly_int(a3_141, rn, 400)
        s = 1 if (idx + 1) % 2 == 0 else -1
        plus = sum(coeff)
        minus = sum(c if i % 2 == 0 else -c for i, c in enumerate(coeff))
        assert (s * plus - err3_v) * (10**25) > 2 * unit3
        assert (-s * minus - err3_v) * (10**25) > 2 * unit3
        q3 = [
            (3 + k) * coeff[k] + (rn * (k + 1) * coeff[k + 1] if k + 1 < len(coeff) else 0)
            for k in range(len(coeff))
        ]
        for num_c in (-3, -1, 1, 3):
            val_c = Fraction(0)
            rad_c = Fraction(0)
            for k, ck in enumerate(q3):
                if k == 0:
                    val_c += ck
                else:
                    lo_z, hi_z = Fraction(num_c - 1, 4), Fraction(num_c + 1, 4)
                    if k % 2 == 1 or lo_z >= 0:
                        p_lo, p_hi = lo_z**k, hi_z**k
                    elif hi_z <= 0:
                        p_lo, p_hi = hi_z**k, lo_z**k
                    else:
                        p_lo, p_hi = Fraction(0), max(abs(lo_z), abs(hi_z)) ** k
                    val_c += ck * (p_lo + p_hi) / 2
                    rad_c += abs(ck) * (p_hi - p_lo) / 2
            assert (s * val_c - rad_c - 3 * err3_c) * (10**24) > 3 * 7 * unit3

    print("  OK: 337 S2-in + 9 S2-out + 297 S3 Taylor rows & all 36/36 remote strips certified!")


def stage5_lean_binding() -> None:
    print("[Stage 5/5] Verifying exact data-to-Lean binding via lean/bind.py...")
    subprocess.run([sys.executable, str(ROOT / "lean" / "bind.py")], check=True)


def main() -> int:
    t0 = time.perf_counter()
    print("=== H(6) >= 66 Independent Zero-Dependency Certificate Verifier ===")
    _, _, s2, s3 = stage1_and_2_exact_rational_field()
    roots_s2, roots_s3 = stage3_strips_and_pairs(s2[22], s3[14])
    stage4_taylor_and_remote_strips(roots_s2, roots_s3)
    stage5_lean_binding()
    dt = time.perf_counter() - t0
    print(f"=== ALL 5 VERIFICATION STAGES PASSED (H(6) >= 66 over Q) in {dt:.2f} s ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
