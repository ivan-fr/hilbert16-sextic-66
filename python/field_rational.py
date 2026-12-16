"""Exact verification of the purely rational sextic witness over QQ[x, y]."""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

Poly = dict[tuple[int, int], Q]


def rows(name: str) -> list[list[str]]:
    return [
        line.split()
        for line in Path("data", name).read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]


def padd(a: Poly, b: Poly, scale: Q | int = 1) -> Poly:
    s = Q(scale)
    out: defaultdict[tuple[int, int], Q] = defaultdict(Q, a)
    for key, val in b.items():
        out[key] += s * val
        if out[key] == 0:
            del out[key]
    return dict(out)


def pmul(a: Poly, b: Poly) -> Poly:
    out: defaultdict[tuple[int, int], Q] = defaultdict(Q)
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            out[(i1 + i2, j1 + j2)] += v1 * v2
    return {key: val for key, val in out.items() if val != 0}


def pscale(a: Poly, c: Q | int) -> Poly:
    s = Q(c)
    return {} if s == 0 else {key: val * s for key, val in a.items()}


def ppow(a: Poly, n: int) -> Poly:
    res: Poly = {(0, 0): Q(1)}
    base = a
    exp = n
    while exp > 0:
        if exp & 1:
            res = pmul(res, base)
        base = pmul(base, base)
        exp >>= 1
    return res


def pdx(a: Poly) -> Poly:
    return {(i - 1, j): val * i for (i, j), val in a.items() if i > 0}


def pdy(a: Poly) -> Poly:
    return {(i, j - 1): val * j for (i, j), val in a.items() if j > 0}


def phomog(a: Poly, deg: int) -> Poly:
    return {k: v for k, v in a.items() if k[0] + k[1] == deg}


def read_rational_field(table: list[list[str]]) -> tuple[Poly, Poly]:
    data_rows = [
        r for r in table if not r[0].startswith("#") and r[0] != "component"
    ]
    terms: dict[tuple[int, int, int], Q] = {}
    for comp_s, i_s, j_s, num_s, den_s in data_rows:
        comp = 0 if comp_s in ("0", "f") else (1 if comp_s in ("1", "g") else -1)
        i, j = int(i_s), int(j_s)
        idx = (comp, i, j)
        assert idx not in terms and comp in (0, 1)
        assert i >= 0 and j >= 0 and 1 <= i + j <= 6
        val = Q(int(num_s), int(den_s))
        assert val != 0
        terms[idx] = val
    assert len(terms) == 54
    assert sum(1 for (_, i, j) in terms if i + j == 6) == 14
    dx = {(i, j): val for (c, i, j), val in terms.items() if c == 0}
    dy = {(i, j): val for (c, i, j), val in terms.items() if c == 1}
    assert len(dx) == 27 and len(dy) == 27
    assert sum(1 for (i, j) in dx if i + j == 6) == 7
    assert sum(1 for (i, j) in dy if i + j == 6) == 7
    return dx, dy


def check_rational(field_pair: tuple[Poly, Poly], r_str: str | None = None) -> None:
    p, k, g, d, u, v, b, L, N, X, Y, T, C = [Q(t) for t, in rows("params.txt")]
    s2 = [Q(t) for t, in rows("remote_s2_h6.txt")]
    s3 = [Q(t) for t, in rows("remote_s3_h6.txt")]
    assert len(s2) == 23 and len(s3) == 15
    witness = dict(rows("witness_h6.tsv"))
    delta2, delta3, eta, eps, root2 = (
        Q(witness[k_]) for k_ in ("delta2", "delta3", "eta", "epsilon", "d")
    )
    assert (delta2, delta3, eta, eps, root2) == (
        Q(1, 10**260),
        Q(1, 10**580),
        Q(1, 10**320),
        Q(1, 10**120),
        d,
    )
    assert delta3 == delta2 * eta

    sqrt_d_file = Path("data/sqrt_d_rat_h6.txt").read_text(encoding="utf-8").strip()
    assert witness["r_d"] == sqrt_d_file
    if r_str is None:
        r_str = sqrt_d_file
    r_d = Q(r_str)
    # Certify 1/5 < r_d < 1/4 < 1 and 0 < d - r_d^2 < 10^-360.
    assert Q(1, 5) < r_d < Q(1, 4)
    assert Q(4, 100) < d < 1
    assert 0 < d - r_d * r_d < Q(1, 10**360)

    # Exact bivariate reconstruction over Q[x, y] using U_r(x, y) = (r_d x, y - p x).
    px: Poly = {(1, 0): Q(1)}
    py: Poly = {(0, 1): Q(1)}
    one: Poly = {(0, 0): Q(1)}
    z1 = pscale(px, r_d)
    z2 = padd(py, px, -p)
    t1 = ppow(z1, 2)
    t2 = ppow(z2, 2)
    ell = padd(t1, t2)
    ell2 = ppow(ell, 2)
    ell3 = ppow(ell, 3)

    c1, s1 = z1, z2
    c2 = padd(t1, t2, -1)
    s2h = pscale(pmul(z1, z2), 2)
    c3 = padd(pmul(c2, c1), pmul(s2h, s1), -1)
    s3h = padd(pmul(s2h, c1), pmul(c2, s1))
    c4 = padd(pmul(c3, c1), pmul(s3h, s1), -1)
    s4h = padd(pmul(s3h, c1), pmul(c3, s1))
    c5 = padd(pmul(c4, c1), pmul(s4h, s1), -1)
    s5h = padd(pmul(s4h, c1), pmul(c4, s1))
    c6 = padd(pmul(c5, c1), pmul(s5h, s1), -1)
    s6h = padd(pmul(s5h, c1), pmul(c5, s1))
    c7 = padd(pmul(c6, c1), pmul(s6h, s1), -1)
    s7h = padd(pmul(s6h, c1), pmul(c6, s1))

    P5 = padd(
        padd(
            pmul(padd(pscale(c1, s2[0]), pscale(s1, s2[1])), ell2),
            pmul(padd(pscale(c3, s2[2]), pscale(s3h, s2[3])), ell),
        ),
        padd(pscale(c5, s2[4]), pscale(s5h, s2[5])),
    )
    P6 = padd(
        padd(
            padd(
                pscale(ell3, s2[6]),
                pmul(padd(pscale(c2, s2[7]), pscale(s2h, s2[8])), ell2),
            ),
            pmul(padd(pscale(c4, s2[9]), pscale(s4h, s2[10])), ell),
        ),
        padd(pscale(c6, s2[11]), pscale(s6h, s2[12])),
    )
    B3 = padd(
        pmul(padd(pscale(c1, s2[13]), pscale(s1, s2[14])), ell),
        padd(pscale(c3, s2[15]), pscale(s3h, s2[16])),
    )
    B4 = padd(
        padd(
            pscale(ell2, s2[17]),
            pmul(padd(pscale(c2, s2[18]), pscale(s2h, s2[19])), ell),
        ),
        padd(pscale(c4, s2[20]), pscale(s4h, s2[21])),
    )
    P7 = padd(
        padd(
            padd(
                pmul(padd(pscale(c1, s3[0]), pscale(s1, s3[1])), ell3),
                pmul(padd(pscale(c3, s3[2]), pscale(s3h, s3[3])), ell2),
            ),
            pmul(padd(pscale(c5, s3[4]), pscale(s5h, s3[5])), ell),
        ),
        padd(pscale(c7, s3[6]), pscale(s7h, s3[7])),
    )
    B5 = padd(
        padd(
            pmul(padd(pscale(c1, s3[8]), pscale(s1, s3[9])), ell2),
            pmul(padd(pscale(c3, s3[10]), pscale(s3h, s3[11])), ell),
        ),
        padd(pscale(c5, s3[12]), pscale(s5h, s3[13])),
    )

    q_in = padd(pmul(z2, padd(py, px, -k)), {(2, 0): -d})
    H = padd(
        {(2, 0): Q(1), (0, 2): -b, (3, 0): u, (2, 1): v, (0, 3): Q(1)},
        padd(pmul(q_in, q_in), pscale(pmul(ppow(px, 2), ppow(z2, 2)), g * g)),
        -1,
    )
    D2 = {(2, 0): X, (1, 1): Y, (0, 2): T}
    Psi = padd(
        padd(pscale(one, C / 2), {(1, 0): L / 3, (0, 1): N / 3}),
        pscale(D2, Q(1, 4)),
    )
    d2_sq = delta2 * delta2
    d2sq_d3 = d2_sq * delta3
    K = padd(padd(padd(H, P5, delta2), P6, d2_sq), P7, d2sq_d3)
    R_pot = padd(padd(padd(Psi, B3, delta2 / 4), B4, d2_sq / 5), B5, d2sq_d3 / 6)

    exp_dx = padd(pscale(pdy(K), -1), pmul(px, R_pot), eps)
    exp_dy = padd(pdx(K), pmul(py, R_pot), eps)

    dx, dy = field_pair
    assert dx == exp_dx and dy == exp_dy

    # Exact Euler angular identity: x*g - y*f = sum_{m=1}^6 (m+1) K^{(m+1)}
    lhs_euler = padd(pmul(px, dy), pmul(py, dx), -1)
    rhs_euler: Poly = {}
    for m in range(1, 7):
        rhs_euler = padd(rhs_euler, phomog(K, m + 1), m + 1)
    assert lhs_euler == rhs_euler

    # Exact degree-5 divergence identity
    div = padd(pdx(dx), pdy(dy))
    exp_div = pscale(
        padd(
            padd(
                padd(
                    padd(
                        pscale(one, C),
                        {(1, 0): L, (0, 1): N, (2, 0): X, (1, 1): Y, (0, 2): T},
                    ),
                    B3,
                    Q(5, 4) * delta2,
                ),
                B4,
                Q(6, 5) * d2_sq,
            ),
            B5,
            Q(7, 6) * d2sq_d3,
        ),
        eps,
    )
    assert div == exp_div

    # Rational-approximation perturbation budgets across all three scales:
    # |tau| = |r_d / sqrt(d) - 1| = (d - r_d^2) / (sqrt(d)*(r_d + sqrt(d))) < 13 * 10^-360.
    tau = Q(13, 10**360)
    assert (10**5 * delta2 + 10**4 * delta2**2 + 10**4 * eta) / eps + (4000 / eps + 20) * tau < Q("1e-100")
    assert (10**5 * eta + 10**5 * eta**2) / eps + (10**5 / eps + 100) * tau < Q("1e-180")


if __name__ == "__main__":
    check_rational(read_rational_field(rows("field_rational_h6.tsv")))
    print(
        "54 exact rational sextic coefficients over Q (14 degree-6 terms), Euler angular, "
        "degree-5 divergence, and 3-scale rational-perturbation budgets verified."
    )
