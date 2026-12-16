"""Interval quadrature of all 72 remote sextic strip faces (mpmath.iv, 460-bit):
  - Faces  0..41: 21 Scale-2 inner strips (left & right faces)
  - Faces 42..43:  1 Scale-2 outer strip #22 (X = 3.2e16 and X = 1.0e17)
  - Faces 44..71: 14 Scale-3 strips (left & right faces)

Run from the repository root:
    python python/remote.py --write
    python python/remote.py | diff -u data/bounds_h6.tsv -
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import sys
from mpmath import iv, mp

if not __debug__:
    raise RuntimeError("Enable assertions")

mp.dps = 115
iv.prec = 460
R = iv.mpf
N = 4096
N_HALF = N // 2
SCALE = 10**64

S2_OUTER_X_LO = "32000000000000000"
S2_OUTER_X_HI = "100000000000000000"


def read(name: str) -> list:
    return [R(v) for v in Path("data", name).read_text(encoding="utf-8").split()]


def read_roots(name: str, count: int) -> list[int]:
    roots = [int(v) for v in Path("data", name).read_text(encoding="utf-8").split()]
    assert len(roots) == count
    return roots


def nodes(params: list, s2: list, s3: list):
    p, k, g, d, _, _, _, _, _, X, Y, T, _ = params
    assert len(s2) == 23 and len(s3) == 15
    p5c, p6c, b3c, b4c, h2 = s2[0:6], s2[6:13], s2[13:17], s2[17:22], s2[22]
    p7c, b5c, h3 = s3[0:8], s3[8:14], s3[14]
    assert R("0.032") < h2 < R("0.033")
    assert R("0.0020") < h3 < R("0.0021")
    root = iv.sqrt(d)

    dth = iv.pi / N_HALF
    s0, c0 = iv.sin(dth), iv.cos(dth)
    tab = [(s0, c0)]
    for _ in range(1, 11):
        s0, c0 = 2 * s0 * c0, c0 * c0 - s0 * s0
        tab.append((s0, c0))

    for i in range(N_HALF):
        s1, c1 = R(0), R(1)
        for bit in range(11):
            if i & (1 << bit):
                sb, cb = tab[bit]
                s1, c1 = s1 * cb + c1 * sb, c1 * cb - s1 * sb
        s2a, c2a = 2 * s1 * c1, c1 * c1 - s1 * s1
        s3a, c3a = s2a * c1 + c2a * s1, c2a * c1 - s2a * s1
        s4a, c4a = 2 * s2a * c2a, c2a * c2a - s2a * s2a
        s5a, c5a = s4a * c1 + c4a * s1, c4a * c1 - s4a * s1
        s6a, c6a = 2 * s3a * c3a, c3a * c3a - s3a * s3a
        s7a, c7a = s6a * c1 + c6a * s1, c6a * c1 - s6a * s1
        x = c1 / root
        y = s1 + p * x
        q = ((y - p * x) * (y - k * x) - d * x * x) ** 2 + (g * x * (y - p * x)) ** 2
        D2 = X * x * x + Y * x * y + T * y * y
        P5 = p5c[0] * c1 + p5c[1] * s1 + p5c[2] * c3a + p5c[3] * s3a + p5c[4] * c5a + p5c[5] * s5a
        P6 = (
            p6c[0]
            + p6c[1] * c2a
            + p6c[2] * s2a
            + p6c[3] * c4a
            + p6c[4] * s4a
            + p6c[5] * c6a
            + p6c[6] * s6a
        )
        B3 = b3c[0] * c1 + b3c[1] * s1 + b3c[2] * c3a + b3c[3] * s3a
        B4 = b4c[0] + b4c[1] * c2a + b4c[2] * s2a + b4c[3] * c4a + b4c[4] * s4a
        P7 = (
            p7c[0] * c1
            + p7c[1] * s1
            + p7c[2] * c3a
            + p7c[3] * s3a
            + p7c[4] * c5a
            + p7c[5] * s5a
            + p7c[6] * c7a
            + p7c[7] * s7a
        )
        B5 = b5c[0] * c1 + b5c[1] * s1 + b5c[2] * c3a + b5c[3] * s3a + b5c[4] * c5a + b5c[5] * s5a
        yield q, D2, P5, P6, B3, B4, P7, B5


def radius_s2_in(q, a, b):
    Q, A, B = mp.mpf(q.mid), mp.mpf(a.mid), mp.mpf(b.mid)
    x = mp.power(Q, mp.mpf("-0.25"))
    for _ in range(12):
        x2 = x * x
        x3 = x2 * x
        x4 = x2 * x2
        x -= (x4 * (Q - A * x - B * x2) - 1) / (x3 * (4 * Q - 5 * A * x - 6 * B * x2))
    z = R(mp.nstr(x, 105)) + R(["-1e-90", "1e-90"])
    assert 0 < z and z < R("1.8") and 4 * q - 5 * a * z - 6 * b * z * z > 0
    assert z.a**4 * (q - a * z.a - b * z.a**2) < 1
    assert z.b**4 * (q - a * z.b - b * z.b**2) > 1
    return z


def radius_s2_out(q6, uP5, u2q):
    Q6, A, B = mp.mpf(q6.mid), mp.mpf(uP5.mid), mp.mpf(u2q.mid)
    x = mp.power(Q6, mp.mpf(-1) / 6)
    for _ in range(12):
        x3 = x * x * x
        x4 = x3 * x
        x -= (x4 * (B - A * x + Q6 * x * x) - 1) / (x3 * (4 * B - 5 * A * x + 6 * Q6 * x * x))
    z = R(mp.nstr(x, 105)) + R(["-1e-90", "1e-90"])
    assert 0 < z and z < R("3.0") and 4 * u2q - 5 * uP5 * z + 6 * q6 * z * z > 0
    assert z.a**4 * (u2q - uP5 * z.a + q6 * z.a**2) < 1
    assert z.b**4 * (u2q - uP5 * z.b + q6 * z.b**2) > 1
    return z


def radius_s3(q6, a):
    Q6, A = mp.mpf(q6.mid), mp.mpf(a.mid)
    x = mp.power(Q6, mp.mpf(-1) / 6)
    for _ in range(12):
        x5 = x**5
        x6 = x5 * x
        x -= (x6 * (Q6 - A * x) - 1) / (x5 * (6 * Q6 - 7 * A * x))
    z = R(mp.nstr(x, 105)) + R(["-1e-90", "1e-90"])
    assert 0 < z and z < R("3.0") and 6 * q6 - 7 * a * z > 0
    assert z.a**6 * (q6 - a * z.a) < 1
    assert z.b**6 * (q6 - a * z.b) > 1
    return z


def expected_sign(face_idx: int) -> int:
    if face_idx < 42:
        s = face_idx // 2
        side = -1 if face_idx % 2 == 0 else 1
        sigma = -1 if (s + 1) % 2 == 1 else 1
        return side * sigma
    if face_idx == 42:
        return -1  # X = 3.2e16 -> G_2 < 0
    if face_idx == 43:
        return 1   # X = 1.0e17 -> G_2 > 0
    s = (face_idx - 44) // 2
    side = -1 if face_idx % 2 == 0 else 1
    sigma = -1 if (s + 1) % 2 == 1 else 1
    return side * sigma


def check_row(face_idx: int, enclosure, row: tuple[int, int, int]) -> None:
    index, lo, hi = row
    assert face_idx == index and hi == lo + 1
    sgn = expected_sign(face_idx)
    assert (lo > 10**14 if sgn > 0 else hi < -(10**14))
    assert lo < enclosure * SCALE and enclosure * SCALE < hi


def _worker(face_jobs: list[tuple[int, str, int, int]]) -> list[tuple[int, int, int]]:
    mp.dps = 115
    iv.prec = 460
    s2 = read("remote_s2_h6.txt")
    s3 = read("remote_s3_h6.txt")
    h2, h3 = s2[22], s3[14]
    grid = list(nodes(read("params.txt"), s2, s3))
    assert len(grid) == N_HALF
    err = R(["-1e-85", "1e-85"])
    out: list[tuple[int, int, int]] = []

    for face_idx, domain, rn, side in face_jobs:
        acc = R(0)
        if domain == "S2_in":
            t = iv.sqrt(h2 * R(rn + side) / 100)
            t2 = t * t
            for q, D2, P5, P6, B3, B4, _, _ in grid:
                tP5 = t * P5
                t2P6 = t2 * P6
                for sgn in (1, -1):
                    a = tP5 if sgn == 1 else -tP5
                    b3s = B3 if sgn == 1 else -B3
                    r = radius_s2_in(q, a, t2P6)
                    r2 = r * r
                    r4 = r2 * r2
                    tr = t * r
                    acc += r4 * (D2 / 4 + tr * b3s / 4 + tr * tr * B4 / 5)
        elif domain == "S2_out":
            X_val = R(S2_OUTER_X_LO if side == -1 else S2_OUTER_X_HI)
            u = X_val ** (R(-1) / 3)
            u2 = u * u
            for q, D2, P5, P6, B3, B4, _, _ in grid:
                q6 = -P6
                uP5 = u * P5
                u2q = u2 * q
                for sgn in (1, -1):
                    a = uP5 if sgn == 1 else -uP5
                    b3s = B3 if sgn == 1 else -B3
                    r = radius_s2_out(q6, a, u2q)
                    r2 = r * r
                    r4 = r2 * r2
                    acc += r4 * (u2 * D2 / 4 + u * r * b3s / 4 + r2 * B4 / 5)
        else:
            t = iv.sqrt(h3 * R(rn + side) / 100)
            for _, _, _, P6, _, B4, P7, B5 in grid:
                q6 = -P6
                tP7 = t * P7
                for sgn in (1, -1):
                    a = tP7 if sgn == 1 else -tP7
                    b5s = B5 if sgn == 1 else -B5
                    r = radius_s3(q6, a)
                    r6 = (r * r) ** 3
                    acc += r6 * (B4 / 5 + t * r * b5s / 6)

        value = acc / N + err
        scaled = value * SCALE
        lo = int(mp.floor(scaled.a))
        hi = int(mp.ceil(scaled.b))
        assert hi == lo + 1, f"Face {face_idx} width exceeded 1 ULP: [{lo}, {hi}]"
        check_row(face_idx, value, (face_idx, lo, hi))
        out.append((face_idx, lo, hi))
    return out


def main() -> None:
    write_mode = sys.argv[1:] == ["--write"]
    roots_s2 = read_roots("roots_s2_h6.txt", 21)
    roots_s3 = read_roots("roots_s3_h6.txt", 14)
    assert N > 204 * 20 and 7**102 - 1 > 60 * 10**82

    jobs: list[tuple[int, str, int, int]] = []
    fid = 0
    for rn in roots_s2:
        for side in (-1, 1):
            jobs.append((fid, "S2_in", rn, side))
            fid += 1
    for side in (-1, 1):
        jobs.append((fid, "S2_out", 0, side))
        fid += 1
    for rn in roots_s3:
        for side in (-1, 1):
            jobs.append((fid, "S3", rn, side))
            fid += 1
    assert len(jobs) == 72

    workers = min(4, os.cpu_count() or 1)
    buckets = [jobs[w::workers] for w in range(workers)]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            parts = list(pool.map(_worker, buckets))
    else:
        parts = [_worker(jobs)]
    computed = sorted((row for part in parts for row in part), key=lambda r: r[0])
    assert len(computed) == 72

    lines = [f"{i}\t{lo}\t{hi}" for i, lo, hi in computed]
    if write_mode:
        Path("data/bounds_h6.tsv").write_text("\n".join(lines) + "\n", encoding="utf-8")
        print("Wrote data/bounds_h6.tsv (72 remote strip faces).", file=sys.stderr)
    else:
        expected = [
            tuple(map(int, row.split()))
            for row in Path("data/bounds_h6.tsv").read_text(encoding="utf-8").splitlines()
            if row.strip()
        ]
        assert computed == expected, "Mismatch against data/bounds_h6.tsv"
    for line in lines:
        print(line)


if __name__ == "__main__":
    main()
