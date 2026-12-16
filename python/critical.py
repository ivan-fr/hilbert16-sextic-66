"""Enumerate every possible critical point via t=y/x and exact elimination."""

from fractions import Fraction
from flint import fmpq, fmpq_poly, ctx, arb

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
ctx.prec = 420


def rational(s):
    f = Fraction(s)
    return fmpq(f.numerator, f.denominator)


p, k, g, d, u, v, b, *_ = map(rational, open("data/params.txt").read().split())
t = fmpq_poly([0, 1])
parts = [
    1 - b * t**2,
    u + v * t + t**3,
    -(((t - p) * (t - k) - d) ** 2) - g**2 * (t - p) ** 2,
]
# At x=0, H_x=2(p+k)y^3. Else take H_x/x and H_y/x.
assert p + k != 0
row_y = [f.derivative() for f in parts]
row_x = [n * f - t * dy for n, (f, dy) in enumerate(zip(parts, row_y), 2)]


def minor(i):
    j = (i + 1) % 3
    return row_x[i] * row_y[j] - row_x[j] * row_y[i]


den, num, square = minor(1), minor(2), minor(0)
eq = num**2 - den * square
assert eq.degree() == 8 and eq.gcd(den).degree() == 0
roots = eq.complex_roots()
assert len(roots) == 8


def evaluate(f, z):
    return sum(arb(c) * z**i for i, c in enumerate(f.coeffs()))


real = 0
for disk, mult in roots:
    assert mult == 1
    if abs(disk.imag) > 0:
        continue
    assert disk.imag.is_zero()
    real += 1
    s = disk.real
    x = evaluate(num, s) / evaluate(den, s)
    y = x * s
    height = sum(evaluate(f, s) * x**j for j, f in enumerate(parts, 2))
    print("critical height", height.str(15))
    if height < 0:
        assert -1 < height < arb("-8e-6") and abs(x) < arb(".04") and 0 < y < arb(".12")
    else:
        assert arb(".0001") < height < arb("37.6") or height > 110
assert real == 6
