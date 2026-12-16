"""Interval Picard-Fuchs bounds on 30 local energy strips."""

import gzip
from itertools import groupby
from pathlib import Path
from flint import arb as R, arb_mat as Matrix, arb_poly, ctx
from . import verify as v

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def monomials(degree):
    return [(n - j, j) for n in range(degree + 1) for j in range(n + 1)]


basis = monomials(4)
eye = Matrix([[int(a == b) for b in basis] for a in basis])


def reduction(w):
    """Solve H m = B m + U H_x + V H_y. Return B and coefficients of div(U,V)."""
    p, k, g, d = v.p, v.k, v.g, v.d
    a = p + k
    r = p * k - d
    H = {
        (2, 0): w * w,
        (0, 2): -v.b * w * w,
        (3, 0): w * v.u,
        (2, 1): v.v * w,
        (0, 3): w,
        (4, 0): -r * r - g * g * p * p,
        (3, 1): 2 * (a * r + g * g * p),
        (2, 2): -a * a - 2 * r - g * g,
        (1, 3): 2 * a,
        (0, 4): R(-1),
    }
    # Columns consist of nine remainder monomials, 21 multiples of
    # H_x and 15 of H_y. A certified invertible matrix suffices.
    rows = monomials(8)
    columns = [(0, i, j) for i, j in basis if max(i, j) <= 2]
    columns.extend((1, i, j) for i, j in monomials(5))
    columns.extend((2, i, j) for i, j in monomials(5) if i < 3)
    assert len(rows) == len(columns) == 45
    lhs = Matrix(45, 45)
    rhs = Matrix(45, 15)
    remainder = Matrix(45, 15)
    divergence = Matrix(45, 15)
    for col, (kind, i, j) in enumerate(columns):
        if kind == 0:
            lhs[rows.index((i, j)), col] = 1
            remainder[col, basis.index((i, j))] = 1
            continue
        dx, dy = int(kind == 1), int(kind == 2)
        for (u, t), coef in H.items():
            n = u * dx + t * dy
            if n:
                lhs[rows.index((i + u - dx, j + t - dy)), col] = n * coef
        factor = i * dx + j * dy
        if factor:
            divergence[col, basis.index((i - dx, j - dy))] = factor
    for col, (i, j) in enumerate(basis):
        for (u, t), coef in H.items():
            rhs[rows.index((i + u, j + t)), col] = coef
    sol = lhs.solve(rhs).transpose()
    return sol * remainder, sol * divergence


def powers(poly):
    values = [arb_poly([1])]
    for _ in range(5):
        values.append(values[-1] * poly)
    return values


def initial(arcs, w, h):
    """Signed area moments of the certified contour, with its traversal count."""
    assert 1 <= len(arcs) <= 500
    out = [R(0) for _ in basis]
    for n, a in enumerate(arcs):
        b = arcs[(n + 1) % len(arcs)]
        x, y, half = v.graph(
            a, b, arcs[n - 1][0] if n else 0, w, h, R("1e-102"), R("1e-79")
        )
        X, Y = powers(x), powers(y)
        for j, (r, s) in enumerate(basis):
            if a[0]:
                prim = (X[r + 1] * Y[s]).integral()
                val = half * (prim(1) - prim(-1)) / (r + 1)
            else:
                prim = (X[r] * Y[s + 1]).integral()
                jump = b[1] ** (r + 1) * b[2] ** (s + 1) - a[1] ** (r + 1) * a[2] ** (
                    s + 1
                )
                val = (jump / (r + 1) - half * (prim(1) - prim(-1))) / (s + 1)
            out[j] += val
    return Matrix([[a + R(0, len(arcs) * R("1e-68"))] for a in out])


def norm(A):
    return sum(map(abs, A.entries()))


def certify(h, width, initial_values, system, w, sign):
    B, C = system
    U = (eye * h - B).inv() * width
    V = U * C
    # For |z|<=1 the recurrence contracts in the entrywise 1-norm.
    q = norm(U) + norm(V)
    assert q < R(".05"), q
    density = dict(((i, j), c) for i, j, c in v.density(w))
    row = Matrix([[density.get(m, 0) for m in basis]])
    vec = initial_values
    constant = (row * vec)[0, 0]
    slope = R(0)
    for n in range(1, 51):
        vec = ((V - U * (n - 1)) * vec) * (R(1) / n)
        coeff = (row * vec)[0, 0]
        if n == 1:
            slope = sign * coeff
        else:
            slope -= n * abs(coeff)
    # Tail of sum n |row a_n| for n > 50.
    slope -= norm(row) * norm(vec) * q * (51 / (1 - q) + q / (1 - q) ** 2)
    assert slope > width * R("1e-39"), slope
    assert slope - abs(constant) > R("1e-58"), (constant, slope)
    return slope / width, slope - abs(constant)


def main():
    ctx.prec = 560
    levels = [row.split() for row in Path("data/levels.tsv").read_text().splitlines()]
    targets = [i for i in range(len(levels) - 1) if levels[i][0] == levels[i + 1][0]]
    assert len(targets) == 30
    systems = {far: reduction(R("1e-18") if far else R(1)) for far in [False, True]}
    with (
        gzip.open("data/centers.txt.gz", "rt") as stream,
        open("data/centers.tsv") as centers,
    ):
        groups = groupby(stream, lambda line: int(line.split(" ", 1)[0]))
        for index, (i, line, (idx, rows)) in enumerate(
            zip(targets, centers, groups, strict=True)
        ):
            key, fam, center, radius = line.split()
            assert int(key) == i and idx == index and levels[i][0] == fam
            sign = int(levels[i + 1][2])
            assert sign in (-1, 1) and int(levels[i][2]) == -sign
            far = fam == "Far"
            w = R("1e-18") if far else R(1)
            h, width = R(center), R(radius)
            assert R("1e-24") < width < R("1.1e-19")
            assert (
                R(levels[i][1]) * w**4
                < h - 2 * width
                < h + 2 * width
                < R(levels[i + 1][1]) * w**4
            )
            arcs = list(map(v.decode, rows))
            _, x, y, _ = arcs[0]
            lo, hi = map(R, v.sections[fam])
            assert x == (10 if fam == "Cap" else 0) and lo + v.delta < y < hi - v.delta
            values = initial(arcs, w, h)
            slope, margin = certify(h, width, values, systems[far], w, sign)
            print(
                index + 1,
                fam,
                "attracting" if sign < 0 else "repelling",
                slope.str(8),
                margin.str(8),
                flush=True,
            )


if __name__ == "__main__":
    main()
