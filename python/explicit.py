"""Generate the 2,145-pair separation report from the 66 enlarged energy strips."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

S2_OUTER_X_LO = 32_000_000_000_000_000
S2_OUTER_X_HI = 100_000_000_000_000_000


def read(path: str) -> list[list[str]]:
    return [
        s.split()
        for s in Path(path).read_text(encoding="utf-8").splitlines()
        if s.strip()
    ]


def budgets(delta2: Q, delta3: Q, eta: Q, eps: Q) -> tuple[Q, Q]:
    assert delta2 == Q(1, 10**260) and delta3 == Q(1, 10**580)
    assert eta == Q(1, 10**320) and delta3 == delta2 * eta and eps == Q(1, 10**120)

    p, k, g, d, u, v, b, *other = (Q(z) for z, in read("data/params.txt"))
    s2 = [Q(z) for z, in read("data/remote_s2_h6.txt")]
    s3 = [Q(z) for z, in read("data/remote_s3_h6.txt")]
    assert len(s2) == 23 and len(s3) == 15
    h2, h3 = s2[22], s3[14]

    assert Q(".04") < d < 1 and max(map(abs, [p, k, g, b, *other])) < 1
    assert abs(u) < 2 and abs(v) < 3
    assert sum(map(abs, s2[0:6])) < Q("0.6")
    assert sum(map(abs, s2[6:13])) < Q("0.3")
    assert sum(map(abs, s2[13:17])) < Q("2")
    assert sum(map(abs, s2[17:22])) < Q("1")
    assert sum(map(abs, s3[0:8])) < Q("1.5")
    assert sum(map(abs, s3[8:14])) < Q("16")
    assert Q("0.032") < h2 < Q("0.033")
    assert Q("0.0020") < h3 < Q("0.0021")

    # Scale 1 (fixed collars): lambda = 10^-18 gives largest sextic correction.
    assert 500 * 5 * 202 < 10**6
    for radius, inv in ((10, 10**6), (101, 10**4)):
        hessian = 2 * (12 * 29 * radius**2 + 36 * radius + 4)
        assert hessian * inv**2 < 10**17
    assert 4 * Q("1.1e-19") * 10**17 < 1
    lam_inv = 10**18
    assert (
        (delta2 * lam_inv / eps) * 10**12
        + (delta2**2 * lam_inv**2 / eps) * 10**15
        + (delta2**2 * delta3 * lam_inv**3 / eps) * 10**18
        + (delta2 * lam_inv) * 10**11
    ) < Q("1e-100")

    # Spatial separation between Scale 1, Scale 2 (inner & outer), and Scale 3:
    # Scale 1: |w| <= 101 * 10^18 * 3 < 10^21
    # Scale 2 inner: |z2| in [0.17, 0.55] => |w| in [10^258, 10^261]
    # Scale 2 outer: |z2| in [3.9e5, 8.0e5] => |w| in [10^265, 10^267]
    # Scale 3: |z3| in [0.05, 0.15] => |w| in [10^578, 10^581]
    assert 3 * 101 * 10**18 * delta2 < Q("1e-238") < Q("0.15")
    assert Q("1e6") * eta <= Q("1e-314") < Q("0.05")

    # Rationalization error |tau| < 13 * 10^-360 and cross-scale transfer budgets:
    tau = Q(13, 10**360)
    assert (10**5 * delta2 + 10**4 * delta2**2 + 10**5 * eta) / eps + (4000 / eps + 20) * tau < Q("1e-100")
    assert (10**5 * eta + 10**5 * eta**2) / eps + (10**5 / eps + 100) * tau < Q("1e-180")
    return h2, h3


def family_scale(fam: str) -> int:
    if fam in ("Pocket", "Outer", "Merged", "Cap", "Far"):
        return 1
    if fam in ("Remote2Inner", "Remote2Outer"):
        return 2
    if fam == "Remote3":
        return 3
    raise ValueError(f"Unknown family {fam}")


def classification(left: list, right: list) -> str:
    _, f, a, b, _ = left
    _, g, c, d, _ = right
    assert a < b and c < d
    if family_scale(f) != family_scale(g):
        return "spatial"
    assert b < c or d < a, (left, right)
    return "energy"


def build_strips(logfile: str, h2: Q, h3: Q) -> list[list]:
    levels = read("data/levels.tsv")
    expected: list[list] = []
    for (idx, family, center, width), label in zip(
        read("data/centers.tsv"), read(logfile), strict=True
    ):
        i = len(expected) + 1
        e, r = Q(center), Q(width)
        factor = 10**72 if family == "Far" else 1
        lo, hi = (e - 2 * r) * factor, (e + 2 * r) * factor
        a, b = levels[int(idx) : int(idx) + 2]
        assert a[0] == b[0] == family and Q(a[1]) < lo < hi < Q(b[1])
        mode = "attracting" if b[2] == "-1" else "repelling"
        assert label[:3] == [str(i), family, mode]
        expected.append([str(i), family, lo, hi, mode])
    assert len(expected) == 30

    roots_s2 = [int(x) for x in Path("data/roots_s2_h6.txt").read_text(encoding="utf-8").split()]
    assert len(roots_s2) == 21
    for j, rn in enumerate(roots_s2, 1):
        # Enlarged Scale-2 inner strip X_* in [r_j - 0.02, r_j + 0.02], E = -h2^2 * X_*^2.
        lo = -h2 * h2 * Q(rn + 2, 100) ** 2
        hi = -h2 * h2 * Q(rn - 2, 100) ** 2
        mode = "attracting" if j % 2 == 1 else "repelling"
        expected.append([str(30 + j), "Remote2Inner", lo, hi, mode])

    # Scale-2 outer strip #22 (id 52): X in [3.2e16, 1.0e17], E = -X^2.
    expected.append([
        "52",
        "Remote2Outer",
        -Q(S2_OUTER_X_HI) ** 2,
        -Q(S2_OUTER_X_LO) ** 2,
        "repelling",
    ])

    roots_s3 = [int(x) for x in Path("data/roots_s3_h6.txt").read_text(encoding="utf-8").split()]
    assert len(roots_s3) == 14
    for j, rn in enumerate(roots_s3, 1):
        # Enlarged Scale-3 strip X_* in [r_j - 0.02, r_j + 0.02], E = -(h3 * X_*)^3.
        lo = -(h3 * Q(rn + 2, 100)) ** 3
        hi = -(h3 * Q(rn - 2, 100)) ** 3
        mode = "attracting" if j % 2 == 1 else "repelling"
        expected.append([str(52 + j), "Remote3", lo, hi, mode])

    assert len(expected) == 66
    assert Counter(row[4] for row in expected) == {"attracting": 33, "repelling": 33}
    return expected


def run(logfile: str, write_tables: bool = False) -> None:
    witness = dict(read("data/witness_h6.tsv"))
    delta2, delta3, eta, eps = (
        Q(witness["delta2"]),
        Q(witness["delta3"]),
        Q(witness["eta"]),
        Q(witness["epsilon"]),
    )
    h2, h3 = budgets(delta2, delta3, eta, eps)
    expected = build_strips(logfile, h2, h3)

    if write_tables:
        strip_lines = ["id\tfamily\tlower_E\tupper_E\tstability"] + [
            "\t".join(str(x) for x in row) for row in expected
        ]
        Path("data/strips_h6.tsv").write_text("\n".join(strip_lines) + "\n", encoding="utf-8")
    else:
        assert [[str(x) for x in row] for row in expected] == read("data/strips_h6.tsv")[1:]

    pair_lines = ["i\tj\treason"]
    counts: Counter[str] = Counter()
    for a, b in combinations(expected, 2):
        r = classification(a, b)
        counts[r] += 1
        pair_lines.append(f"{a[0]}\t{b[0]}\t{r}")
    assert counts == {"energy": 757, "spatial": 1388}

    if write_tables:
        Path("data/strip_pairs_h6.tsv").write_text("\n".join(pair_lines) + "\n", encoding="utf-8")
    for line in pair_lines:
        print(line)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[2] == "--write":
        run(sys.argv[1], write_tables=True)
    else:
        run(sys.argv[1])
