"""Validate the closed curves and integral signs with outward-rounded Arb balls."""

import gzip
from itertools import groupby
from flint import arb, arb_poly, ctx

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
ctx.prec = 480
p, k, g, d, u, v, b, L, N, X, Y, T, C = map(arb, open("data/params.txt").read().split())
delta, rho = arb("1e-95"), arb("1e-68")
sections = {
    "Pocket": (".05", ".07"),
    "Outer": (".85", "1.5"),
    "Merged": (".85", "1.5"),
    "Cap": ("15", "16"),
    "Far": (".5", "4"),
}


def energy(x, y, w):
    a = y - p * x
    q = a * (y - k * x) - d * x * x
    return (
        w * w * (x * x - b * y * y)
        + w * (x * x * (u * x + v * y) + y * y * y)
        - q * q
        - (g * x * a) ** 2
    )


def transverse(x, y, w, vertical):
    a = y - p * x
    q = a * (y - k * x) - d * x * x
    if vertical:
        return (
            2 * w * w * x
            + w * x * (3 * u * x + 2 * v * y)
            + 2 * q * (p * (y - k * x) + k * a + 2 * d * x)
            - 2 * g * g * x * a * (a - p * x)
        )
    return (
        -2 * b * w * w * y
        + w * (v * x * x + 3 * y * y)
        - 2 * q * (a + y - k * x)
        - 2 * g * g * x * x * a
    )


def potential(x, y, w):
    return sum(
        c * x ** (i + 1) * y ** (j + 1) / ((i + 1) * (j + 1)) for i, j, c in density(w)
    )


def density(w):
    return [
        (0, 0, C * w * w),
        (1, 0, L * w),
        (0, 1, N * w),
        (2, 0, X),
        (1, 1, Y),
        (0, 2, T),
    ]


def graph(a, b1, previous, w, h, delta=delta, rho=rho):
    vertical, x0, y0, coefs = a
    # Select one common exact vertex for both incident arcs by bracketing.
    dx, dy = (delta, 0) if previous else (0, delta)
    assert (energy(x0 - dx, y0 - dy, w) - h) * (energy(x0 + dx, y0 + dy, w) - h) < 0
    start, finish = (y0, b1[2]) if vertical else (x0, b1[1])
    half = (finish - start) / 2
    assert abs(half) > delta
    t = arb_poly([(start + finish) / 2, half])
    z = arb_poly(coefs)
    assert sum(map(abs, t.coeffs())) < 100 and sum(map(abs, coefs)) < 100
    for s, pt in [(-1, a), (1, b1)]:
        assert abs(z(s) - pt[2 - vertical]) < rho / 2
    x, y = (z, t) if vertical else (t, z)
    grad = transverse(x, y, w, vertical)
    assert half * grad[0] * (1 if vertical else -1) > 0
    gap = abs(grad[0]) - sum(map(abs, grad.coeffs()[1:]))
    assert gap > arb("1e-10")
    assert sum(map(abs, (energy(x, y, w) - h).coeffs())) < gap * rho / 4
    return x, y, half


def panel(a, b1, previous, w, h):
    vertical, x0, y0, _ = a
    x, y, half = graph(a, b1, previous, w, h)
    # Integrate V_y dy directly, or use dV - V_x dx.
    f = arb_poly()
    for i, j, c in density(w):
        if vertical:
            f += x ** (i + 1) * y**j * (c / (i + 1))
        else:
            f -= x**i * y ** (j + 1) * (c / (j + 1))
    value = half * sum(2 * c / (i + 1) for i, c in enumerate(f.coeffs()) if i % 2 == 0)
    if not vertical:
        value += potential(b1[1], b1[2], w) - potential(x0, y0, w)
    return value + arb(0, arb("1e-57"))


def decode(line):
    row = list(map(int, line.split()))
    assert len(row) in (68, 100) and row[1] in (0, 1)
    x, y, *poly = [arb(n) / 10**115 for n in row[2:]]
    return row[1], x, y, poly


def main():
    with (
        gzip.open("data/arcs.txt.gz", "rt") as stream,
        open("data/levels.tsv") as levels,
    ):
        groups = groupby(stream, lambda line: int(line.split(" ", 1)[0]))
        for idx, (level, (key, lines)) in enumerate(zip(levels, groups, strict=True)):
            assert idx == key
            name, height, sign = level.split()
            arcs = list(map(decode, lines))
            w = arb("1e-18") if name == "Far" else arb(1)
            lo, hi = map(arb, sections[name])
            _, x, y, _ = arcs[0]
            assert x == (10 if name == "Cap" else 0) and lo + delta < y < hi - delta
            total = sum(
                panel(
                    pt,
                    arcs[(i + 1) % len(arcs)],
                    arcs[i - 1][0] if i else 0,
                    w,
                    arb(height) * w**4,
                )
                for i, pt in enumerate(arcs)
            )
            print(name, height, len(arcs), total.str(14), flush=True)
            assert len(arcs) <= 500
            assert int(sign) in (-1, 1) and int(sign) * total > arb("1e-45")
        assert idx == 34


if __name__ == "__main__":
    main()
