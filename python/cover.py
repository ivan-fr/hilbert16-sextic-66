"""Finite bounds for transverse barriers on every scaled test oval."""

from fractions import Fraction as Q
from pathlib import Path
from flint import arb as R, ctx
from .sections import verify_sections

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
ctx.prec = 180
p, k, g, d, u, v, b, *_ = map(R, Path("data/params.txt").read_text().split())


def cover(far):
    """Cover the tilted square in x,z=y-px, pruning by gradient or energy."""
    w = R("1e-18") if far else R(1)

    def energy(x, z):
        y = z + p * x
        q = z * z + (p - k) * x * z - d * x * x
        return (
            w * w * (x * x - b * y * y)
            + w * (u * x**3 + v * x * x * y + y**3)
            - q * q
            - (g * x * z) ** 2
        )

    # All selected components are inside: the section is inside and no
    # height of interest can reach any of the four edges.
    for i in range(-1024, 1024):
        t = R(2 * i + 1, 1) / 2
        for edge in (R(-1024), R(1024)):
            assert energy(edge, t) < -11 and energy(t, edge) < -11

    def visit(a, c, r, depth):
        x, z = R(a, r), R(c, r)
        y = z + p * x
        q = z * z + (p - k) * x * z - d * x * x
        gx = (
            2 * w * w * (x - b * p * y)
            + w * ((3 * u + v * p) * x * x + 2 * v * x * y + 3 * p * y * y)
            - 2 * q * ((p - k) * z - 2 * d * x)
            - 2 * g * g * x * z * z
        )
        gz = (
            -2 * b * w * w * y
            + w * (v * x * x + 3 * y * y)
            - 2 * q * (2 * z + (p - k) * x)
            - 2 * g * g * x * x * z
        )
        # Either transformed component is at most twice the gradient norm.
        limit = R("2e-6") if abs(x) < 10 and abs(y) < 10 else R("2e-4")
        if abs(gx) > limit or abs(gz) > limit:
            return 1
        h = energy(x, z)
        if far:
            if h < -11 or h > R("-.09"):
                return 1
        else:
            if (
                h < -2
                or h > 111
                or -R("1e-9") < h < R("1e-9")
                or R(".00011") < h < R("37.59")
            ):
                return 1
            # Inside the rectangle only the Pocket band is needed.
            if h < -R("9e-6") and abs(x) < R(".04") and 0 < y < R(".12"):
                return 1
        if depth >= 100:
            raise ArithmeticError((x, y, h, gx, gz))
        half = r / 2
        return sum(
            visit(a + i, c + j, half, depth + 1)
            for i in (-half, half)
            for j in (-half, half)
        )

    return visit(0, 0, R(1024), 0)


if __name__ == "__main__":
    verify_sections()
    for far in [False, True]:
        print("Far" if far else "Fixed", cover(far), "leaves")
