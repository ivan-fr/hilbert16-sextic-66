"""Emit one row per unordered pair of the 66 open return brackets (2,145 pairs)."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from .sections import verify_sections

if not __debug__:
    raise RuntimeError("Enable assertions")

S2_OUTER_X_LO = Fraction(32_000_000_000_000_000)
S2_OUTER_X_HI = Fraction(100_000_000_000_000_000)


def scale_of(fam: str) -> int:
    if fam in ("Pocket", "Outer", "Merged", "Cap", "Far"):
        return 1
    if fam in ("Remote2Inner", "Remote2Outer"):
        return 2
    if fam == "Remote3":
        return 3
    raise ValueError(f"Unknown family {fam}")


def classify(a: tuple[str, Fraction, Fraction], b: tuple[str, Fraction, Fraction]) -> str:
    f, l, r = a
    g, s, t = b
    if not (l < r and s < t):
        raise ValueError("Empty bracket")
    sf, sg = scale_of(f), scale_of(g)
    if sf != sg:
        return "scale"
    if sf in (2, 3):
        if r < s or t < l:
            return "remote"
        raise ValueError(f"Overlapping remote brackets {a} {b}")
    overlap = min(r, t) - max(l, s)
    if overlap < 0:
        return "gap"
    if overlap == 0:
        return "touch"
    if {f, g} == {"Pocket", "Outer"} and max(r, t) < 0:
        return "rectangle"
    raise ValueError(f"Unjustified overlap {a} {b}")


def main() -> None:
    bands = verify_sections()
    roots_s2 = [int(x) for x in Path("data/roots_s2_h6.txt").read_text(encoding="utf-8").split()]
    roots_s3 = [int(x) for x in Path("data/roots_s3_h6.txt").read_text(encoding="utf-8").split()]
    assert len(roots_s2) == 21 and len(roots_s3) == 14
    h2 = Fraction(Path("data/remote_s2_h6.txt").read_text(encoding="utf-8").split()[-1])
    h3 = Fraction(Path("data/remote_s3_h6.txt").read_text(encoding="utf-8").split()[-1])
    assert h2 > 0 and h3 > 0

    # Open Scale-2 brackets in X = h2 * X_* (inner) and X in (3.2e16, 1.0e17) (outer).
    bands += [("Remote2Inner", h2 * Fraction(rn - 1, 100), h2 * Fraction(rn + 1, 100)) for rn in roots_s2]
    bands.append(("Remote2Outer", S2_OUTER_X_LO, S2_OUTER_X_HI))
    # Open Scale-3 brackets in X = h3 * X_*.
    bands += [("Remote3", h3 * Fraction(rn - 1, 100), h3 * Fraction(rn + 1, 100)) for rn in roots_s3]
    assert len(bands) == 66

    tally: Counter[str] = Counter()
    for (i, a), (j, b) in combinations(enumerate(bands, 1), 2):
        label = classify(a, b)
        tally[label] += 1
        print(i, j, label, sep=",")
    assert tally == {"gap": 381, "touch": 44, "rectangle": 10, "scale": 1388, "remote": 322}


if __name__ == "__main__":
    main()
