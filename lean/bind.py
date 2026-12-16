"""Generate Lean integer input modules from exact data/, or verify zero drift."""

from __future__ import annotations

from fractions import Fraction
from itertools import groupby
from pathlib import Path
import sys


def scaled(s: str, digits: int) -> int:
    n = Fraction(s) * (10**digits)
    if n.denominator != 1:
        raise ValueError(f"Non-terminating value at scale 10^{digits}: {s}")
    return int(n)


def emit(name: str, typ: str, values: list) -> str:
    return (
        f"def {name} : List ({typ}) := [\n  "
        + ",\n  ".join(map(str, values))
        + "\n]\n"
    )


def rows(data: Path, name: str) -> list[list[str]]:
    return [
        line.split()
        for line in (data / name).read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]


def main() -> int:
    write_mode = sys.argv[1:] == ["--write"]
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("Usage: python3 lean/bind.py [--write]")

    lean_dir = Path(__file__).resolve().parent
    data = lean_dir.parent / "data"
    families = ("Pocket", "Outer", "Merged", "Cap", "Far")

    # 1. Input.lean: levels, params, remoteS2, remoteS3, rootsS2, rootsS3, bounds (72 remote faces)
    level_rows = rows(data, "levels.tsv")
    groups = []
    for expected, (name, group) in zip(
        families, groupby(level_rows, lambda row: row[0]), strict=True
    ):
        if name != expected:
            raise ValueError(f"Unexpected family {name}")
        pairs = [(scaled(h, 18), int(sign)) for _, h, sign in group]
        groups.append(f"  -- {name}\n  {pairs}")

    params_raw = (data / "params.txt").read_text(encoding="utf-8").split()
    remote_s2_raw = (data / "remote_s2_h6.txt").read_text(encoding="utf-8").split()
    remote_s3_raw = (data / "remote_s3_h6.txt").read_text(encoding="utf-8").split()
    roots_s2_raw = [int(x) for x in (data / "roots_s2_h6.txt").read_text(encoding="utf-8").split()]
    roots_s3_raw = [int(x) for x in (data / "roots_s3_h6.txt").read_text(encoding="utf-8").split()]
    bounds_raw = [tuple(map(int, r)) for r in rows(data, "bounds_h6.tsv")]

    assert len(params_raw) == 13
    assert len(remote_s2_raw) == 23 and len(remote_s3_raw) == 15
    assert len(roots_s2_raw) == 21 and len(roots_s3_raw) == 14
    assert len(bounds_raw) == 72

    input_src = (
        "def levels : List (List (Int × Int)) := [\n"
        + ",\n".join(groups)
        + "\n]\n"
        + f"def params : List Int := {[scaled(s, 90) for s in params_raw]}\n"
        + f"def remoteS2 : List Int := {[scaled(s, 100) for s in remote_s2_raw]}\n"
        + f"def remoteS3 : List Int := {[scaled(s, 100) for s in remote_s3_raw]}\n"
        + f"def rootsS2 : List Int := {roots_s2_raw}\n"
        + f"def rootsS3 : List Int := {roots_s3_raw}\n"
        + emit("bounds", "Nat × Int × Int", bounds_raw)
    )

    # 2. FixedData.lean: scales, taylorS2, taylorS2Outer, taylorS3, centers, published (66 strips),
    #    roucheS2, roucheS2Outer, roucheS3
    witness_rows = rows(data, "witness_h6.tsv")
    assert [k for k, _ in witness_rows] == ["delta2", "delta3", "eta", "epsilon", "d", "r_d"]
    assert witness_rows[4][1] == params_raw[3]

    taylor_s2_raw = [tuple(map(int, r)) for r in rows(data, "taylor_s2_h6.tsv")]
    taylor_s2o_raw = [tuple(map(int, r)) for r in rows(data, "taylor_s2_outer_h6.tsv")]
    taylor_s3_raw = [tuple(map(int, r)) for r in rows(data, "taylor_s3_h6.tsv")]
    assert len(taylor_s2_raw) == 337 and len(taylor_s2o_raw) == 9 and len(taylor_s3_raw) == 297

    centers_raw = [
        (int(i), families.index(n), scaled(h, 90), scaled(r, 90))
        for i, n, h, r in rows(data, "centers.tsv")
    ]
    assert len(centers_raw) == 30

    strips_raw = rows(data, "strips_h6.tsv")
    assert strips_raw[0] == ["id", "family", "lower_E", "upper_E", "stability"]
    all_fams = families + ("Remote2Inner", "Remote2Outer", "Remote3")
    published_raw = [
        (
            int(i),
            all_fams.index(n),
            scaled(a, 306),
            scaled(b, 306),
            {"attracting": -1, "repelling": 1}[s],
        )
        for i, n, a, b, s in strips_raw[1:]
    ]
    assert len(published_raw) == 66

    exp_s2_keys = [
        "tiles", "arcs_per_tile", "total_checks", "rho", "t_disk", "x_eval",
        "r_cauchy", "taylor_order", "n_quad",
        "eta_22_count", "eta_28_count", "eta_36_count", "eta_43_count",
        "eta_50_count", "eta_57_count",
        "q_re_min", "q_abs_min", "rouche_margin_min", "m_int_max",
        "x_disk_min", "fourier_tail_max", "cauchy_val_max", "cauchy_der_max",
    ]
    rs2_rows = rows(data, "rouche_s2_h6.tsv")
    assert [r[0] for r in rs2_rows] == exp_s2_keys
    rs2_raw = [(int(n), int(d)) for _, n, d in rs2_rows]

    exp_s2o_keys = [
        "tiles", "arcs_per_tile", "total_checks", "rho", "eta", "u_disk",
        "v_disk", "v_eval", "r_cauchy", "taylor_order", "n_quad",
        "q6_re_min", "q6_abs_min", "rouche_margin_min",
        "m_int_g_max", "m_int_d_max", "fourier_tail_g_max", "fourier_tail_d_max",
        "cauchy_val_max", "cauchy_der_max",
    ]
    rs2o_rows = rows(data, "rouche_s2_outer_h6.tsv")
    assert [r[0] for r in rs2o_rows] == exp_s2o_keys
    rs2o_raw = [(int(n), int(d)) for _, n, d in rs2o_rows]

    exp_s3_keys = [
        "tiles", "arcs_per_tile", "total_checks", "rho", "eta", "t_disk",
        "x_eval", "r_cauchy", "taylor_order", "n_quad",
        "q6_re_min", "q6_abs_min", "rouche_margin_min", "m_int_max",
        "x_disk_min", "fourier_tail_max", "cauchy_val_max", "cauchy_der_max",
    ]
    rs3_rows = rows(data, "rouche_s3_h6.tsv")
    assert [r[0] for r in rs3_rows] == exp_s3_keys
    rs3_raw = [(int(n), int(d)) for _, n, d in rs3_rows]

    fixed_src = (
        emit("scales", "Int", [scaled(v, 580) for _, v in witness_rows[:4]])
        + emit("taylorS2", "Nat × Int × Int", taylor_s2_raw)
        + emit("taylorS2Outer", "Nat × Int × Int", taylor_s2o_raw)
        + emit("taylorS3", "Nat × Int × Int", taylor_s3_raw)
        + emit("centers", "Nat × Nat × Int × Int", centers_raw)
        + emit("published", "Nat × Nat × Int × Int × Int", published_raw)
        + emit("roucheS2", "Int × Int", rs2_raw)
        + emit("roucheS2Outer", "Int × Int", rs2o_raw)
        + emit("roucheS3", "Int × Int", rs3_raw)
    )

    # 3. RationalData.lean: sqrtDRat (* 10^361) and 54 rationalTerms (* Mq = 60 * 10^3730)
    sqrt_d_str = (data / "sqrt_d_rat_h6.txt").read_text(encoding="utf-8").strip()
    assert witness_rows[5][1] == sqrt_d_str
    sqrt_d_int = scaled(sqrt_d_str, 361)

    mq = 60 * (10**3730)
    rat_rows = [r for r in rows(data, "field_rational_h6.tsv") if r[0] != "component"]
    assert len(rat_rows) == 54
    rat_terms = []
    for comp_s, i_s, j_s, num_s, den_s in rat_rows:
        comp = 0 if comp_s in ("0", "f") else 1
        num, den = int(num_s), int(den_s)
        if (num * mq) % den != 0:
            raise ValueError(f"Denominator does not divide Mq: {den}")
        rat_terms.append((comp, int(i_s), int(j_s), (num * mq) // den))

    rat_src = f"def sqrtDRat : Int := {sqrt_d_int}\n" + emit(
        "rationalTerms", "Nat × Nat × Nat × Int", rat_terms
    )

    targets = [
        (lean_dir / "Input.lean", input_src, "Input.lean"),
        (lean_dir / "FixedData.lean", fixed_src, "FixedData.lean"),
        (lean_dir / "RationalData.lean", rat_src, "RationalData.lean"),
    ]
    for path, content, label in targets:
        if write_mode:
            path.write_text(content, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != content:
            raise SystemExit(f"Lean data mismatch in {label}; run python3 lean/bind.py --write")
    print(
        f"Lean data binding {'written' if write_mode else 'verified'}: "
        "Input.lean, FixedData.lean, RationalData.lean"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
