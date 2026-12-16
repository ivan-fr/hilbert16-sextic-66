"""Interval checks on the sections, coefficient bounds and separating rectangle."""

import sys
from fractions import Fraction
from itertools import groupby
from mpmath import iv

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
iv.dps = 75
R = iv.mpf
p, k, g, d, u, v, b, L, N, X, Y, T, C = map(R, open("data/params.txt").read().split())
assert 0 < p < 1 and 0 < k < 1 and 0 < g < 1 and 0 < d < 1 and 0 < b < 1
assert abs(u) < 2 and abs(v) < 3 and all(abs(c) < 1 for c in (L, N, X, Y, T, C))


def H(x, y, w=1):
    return (
        w**2 * (x * x - b * y * y)
        + w * (u * x**3 + v * x * x * y + y**3)
        - ((y - p * x) * (y - k * x) - d * x * x) ** 2
        - (g * x * (y - p * x)) ** 2
    )


def Hy(x, y, w):
    return (
        -2 * b * w * w * y
        + w * (v * x * x + 3 * y * y)
        - 2 * ((y - p * x) * (y - k * x) - d * x * x) * (2 * y - (p + k) * x)
        - 2 * g * g * x * x * (y - p * x)
    )


def boxes(a, z):
    for i in range(512):
        yield a + (z - a) * R([i, i + 1]) / 512


def verify_sections():
    r = R(".04")
    for y in boxes(R(0), R(".12")):
        assert H(-r, y) > 0 and H(r, y) > 0
    for x in boxes(-r, r):
        assert H(x, R(".12")) > 0
    assert (abs(u) * r + ((p * k - d) ** 2 + (g * p) ** 2) * r * r) < 1
    print("Pocket boundary separates negative levels", file=sys.stderr)

    bounds = [
        ("Pocket", "-8e-6", "-7.8125e-9", ".05", ".07", 1),
        ("Outer", "-1", "-7.8125e-9", ".85", "1.5", -1),
        ("Merged", "2e-9", "1e-4", ".85", "1.5", -1),
        ("Cap", "37.6", "110", "15", "16", -1),
        ("Far", "-1e73", "-1e71", ".5", "4", -1),
    ]
    assert Fraction(bounds[0][4]) < Fraction(".12") < Fraction(bounds[1][3])
    groups = groupby(map(str.split, open("data/levels.tsv")), lambda row: row[0])
    bands = []
    for (name, low, high, a, z, direction), (family, rows) in zip(
        bounds, groups, strict=True
    ):
        assert name == family
        hs, signs = zip(*[(Fraction(h), int(s)) for _, h, s in rows])
        assert hs[0] == Fraction(low) and hs[-1] == Fraction(high)
        assert all(i < j for i, j in zip(hs, hs[1:]))
        assert all(i * j == -1 for i, j in zip(signs, signs[1:]))
        bands.extend((name, lo, hi) for lo, hi in zip(hs, hs[1:]))
        x = R(10 if name == "Cap" else 0)
        w = R("1e-18" if name == "Far" else "1")
        endpoints = [H(x, R(a), w), H(x, R(z), w)][::direction]
        assert endpoints[0] < R(low) * w**4 and endpoints[1] > R(high) * w**4
        for y in boxes(R(a), R(z)):
            assert direction * Hy(x, y, w) > 0
        print(name, len(hs) - 1, file=sys.stderr)
    assert len(bands) == 30
    return bands


if __name__ == "__main__":
    verify_sections()
