# Certified Lower Bound for Hilbert's 16th Problem in Degree 6: $H(6) \ge 66$ over $\mathbb{Q}$

**Author**: Ivan Bešević (Independent Researcher, ORCID `0009-0004-4124-1465`)

This repository contains the complete, self-contained, triple-independent verification stack, exact rational certificates, Lean 4.36.0 kernel proof, and AMS LaTeX manuscript establishing:

> **Theorem ($H(6) \ge 66$ over $\mathbb{Q}$).** There exists an explicit purely rational planar sextic polynomial vector field $(f, g) \in \mathbb{Q}[x, y]^2$ ($\deg f = \deg g = 6$, `54` nonzero rational monomials, `14` degree-6 terms) possessing at least **66 strictly hyperbolic, pairwise-disjoint limit cycles** (**33 attracting** and **33 repelling**), decomposed across three strictly separated asymptotic scales as **`30 + (21 + 1) + 14 = 66`**.

## Record Progression ($d = 2, \dots, 6$)

| Degree $d$ | Benchmark | Field | Certified Lower Bound | Gain vs. Classical |
| :---: | :--- | :---: | :---: | :--- |
| 2 | Chen–Wang (1979); Shi (1980) | Q | 4 | — |
| 3 | Li–Liu–Yang (2009) | R | 13 | — |
| 3 | Gerko (2026); Bešević (2026) | Q | 30 | +17 vs. 13 (+130.8%) |
| 4 | Prohens–Torregrosa (2019) | R | 28 | — |
| 4 | Bešević (`hilbert16-quartic-40`) | Q | 40 | +12 vs. 28 (+42.9%) |
| 5 | Li–Liu–Yang (2009) | R | 37 | — |
| 5 | Bešević (`hilbert16-quintic-52`) | Q | 52 (30 + 22) | +15 vs. 37 (+40.5%) |
| 6 | Classical real-field benchmark | R | 53 | — |
| **6** | **This work (`hilbert16-sextic-66`)** | **Q** | **66 (30 + 22 + 14)** | **+13 vs. 53 (+24.5%); +14 vs. 52** |

---

## Three-Scale Construction Overview

With exact rational asymptotic scales (`data/witness_h6.tsv`)
- $\delta_2 = 10^{-260}$, $\delta_3 = 10^{-580}$ ($\eta = \delta_3 / \delta_2 = 10^{-320}$), $\varepsilon = 10^{-120}$,
- exact 360-digit rational floor $r_d \in \mathbb{Q}$ (`data/sqrt_d_rat_h6.txt`, $0 < d - r_d^2 < 10^{-360}$, $|\tau| \le 7.687 \times 10^{-361}$), and $U_r(x, y) = (r_d x, y - px)$,

the degree-7 rational Hamiltonian $K \in \mathbb{Q}[x, y]$ and degree-5 rational radial potential $R \in \mathbb{Q}[x, y]$ are
$$K(w) = H(w) + \delta_2 P_5(U_r w) + \delta_2^2 P_6(U_r w) + \delta_2^2 \delta_3 P_7(U_r w),$$
$$R(w) = \Psi(w) + \frac{\delta_2}{4} B_3(U_r w) + \frac{\delta_2^2}{5} B_4(U_r w) + \frac{\delta_2^2 \delta_3}{6} B_5(U_r w),$$
giving $\dot{x} = f(x, y) = -\partial_y K + \varepsilon x R$ and $\dot{y} = g(x, y) = \partial_x K + \varepsilon y R$ (`data/field_rational_h6.tsv`, `54` nonzero rational monomials).

| Scale / Collar | Cycles | Attr. / Rep. | Interval Boxes | Pointwise $\|\alpha - \alpha_0\|$ | Raw Disp. Err. (incl. $M_B b_{\mathrm{drift}}$) | Safety Margin |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Scale 1 ($|\xi|_\infty \le 101$) | 30 | 15 / 15 | fixed-30 | $\le 1.37 \times 10^{-113}$ | $\le 8.01 \times 10^{-82}$ | $> 23$ orders |
| Scale 2 Inner ($|z|_\infty \le 1.3$) | 21 | 11 / 10 | 131,072 | $\le 5.79 \times 10^{-139}$ | $\le 3.01 \times 10^{-114}$ | $> 64$ orders |
| Scale 2 Outer ($|z|_\infty \le 10^6$) | 1 | 0 / 1 | 32,768 | $\le 3.43 \times 10^{-127}$ | $\le 1.23 \times 10^{-79}$ | $> 95$ orders |
| Scale 3 ($|z|_\infty \le 0.5$) | 14 | 7 / 7 | 131,072 | $\le 5.04 \times 10^{-201}$ | $\le 3.86 \times 10^{-113}$ | $> 81$ orders |
| **Total** | **66** | **33 / 33** | **294,912** | **$< 10^{-112} \ll 10^{-100}$** | **exact closure included** | **$> 23$ ($> 64$ remote)** |

---

## Triple-Independent Verification & Exact Reproduction

### 0. Data Integrity & Zero-Dependency Quick Check (< 0.2 s)
```bash
shasum -a 256 -c data/SHA256SUMS
python3 verifier/verify_h6_66.py
```

### 1. Python / Arb (`python-flint`) + `mpmath` Stack
```bash
python3 -m pip install -r python/requirements.txt
python3 python/sections.py
python3 python/critical.py
python3 -m unittest discover -s tests
python3 python/field_rational.py
python3 python/verify.py
python3 -m python.cover
python3 -m python.hyperbolic | tee signs.txt
python3 python/rouche.py              # 6,291,456 complex-tile Rouche checks
python3 python/transfer.py            # 294,912 collar boxes + global saddle-freeness
python3 python/disk.py                # 3 Taylor tables (337 + 9 + 297) + 36 strips
python3 python/disk.py --faces        # Direct 4096-bit Arb check of all 72 faces
python3 python/remote.py | diff -u data/bounds_h6.tsv -
python3 python/explicit.py signs.txt | diff -u data/strip_pairs_h6.tsv -
python3 -m python.pairs | diff -u data/pairs_h6.csv -
```

### 2. Pure-Stdlib Zero-Float Julia Stack (Julia 1.11+, Zero Packages)
```bash
julia --startup-file=no julia/sections.jl
julia --startup-file=no julia/field_rational.jl
julia --startup-file=no julia/verify.jl
julia --startup-file=no julia/cover.jl
julia --startup-file=no julia/hyperbolic.jl | tee signs.txt
julia -t auto --startup-file=no julia/rouche.jl      # 6,291,456 zero-float Rouche checks
julia -t auto --startup-file=no julia/transfer.jl    # 294,912 zero-float collar boxes
julia -t auto --startup-file=no julia/disk.jl        # 832-bit directed-rounding Taylor tables
julia -t auto --startup-file=no julia/remote.jl | diff -u data/bounds_h6.tsv -
julia --startup-file=no julia/explicit.jl signs.txt | diff -u data/strip_pairs_h6.tsv -
julia --startup-file=no julia/pairs.jl | diff -u data/pairs_h6.csv -
```

### 3. Lean 4.36.0 Kernel Proof (Zero External Dependencies)
```bash
python3 lean/bind.py
cd lean
lake build
lake env lean Audit.lean | diff -u expected.txt -
lake env lean --run ExplicitReport.lean | diff -u ../data/strip_pairs_h6.tsv -
lake env lean --run Report.lean | diff -u ../data/pairs_h6.csv -
```

### 4. Compile AMS Manuscript (Tectonic)
```bash
cd paper
tectonic -X compile Hilbert16_Sextic_66.tex
```

---

## Cross-Checked SHA-256 Digests

| Artifact | Verified Stacks | SHA-256 |
| :--- | :--- | :--- |
| `data/pairs_h6.csv` (2,145 return-bracket pairs) | Python == Julia == Lean | `5ac309a83633a79e2b19b257077bb762130e0fca791b00c7fd8ffe9be2ca5c46` |
| `data/strip_pairs_h6.tsv` (2,145 strip pairs) | Python == Julia == Lean | `a7df80d600d0288616c857b7d64ddfb2b8ce86917d5e202de49aa75e74fecdae` |
| `data/rouche_s2_h6.tsv` (1,048,576 checks) | Python == Julia | `28ba2d9a94ffceef27b08e8452fb43370df56b252b73e66982aaa5df724b13ca` |
| `data/rouche_s2_outer_h6.tsv` (1,048,576 checks) | Python == Julia | `65192c2afebb403818ded525216de91ebcec93cebcec4960915b8ec3d1c3c8ba` |
| `data/rouche_s3_h6.tsv` (4,194,304 checks) | Python == Julia | `957a3bee1fcec662e06801b72e506472c45a496266773cd871d252b8cc8e10e2` |
| `data/bounds_h6.tsv` (72 remote strip faces) | Python (`mpmath`) == Julia | `ab1355826f5b1952059d222af1829cc7e917ac3b440b0aa69e825704062bc35e` |

---

## Scope of Formal Verification (Lean 4.36.0 vs. Interval Certification vs. Analytical Proof)

1. **Lean 4.36.0 Kernel (`lean/`, 25 audited theorems, strictly standard axioms, zero `sorry` / `admit` / `axiom` / `native_decide`)**:
   - Exact 360-digit $r_d$ inequalities ($1/5 < r_d < 1/4$, $0 < d - r_d^2 < 10^{-360}$);
   - Exact 54-monomial rational sextic vector field $(f, g) \in \mathbb{Q}[x, y]^2$ (`14` degree-6 terms), Euler angular identity ($m = 1 \dots 6$), and degree-5 divergence identity;
   - Quartic Bernstein positivity of the Scale-1 separating rectangle;
   - All 3 Lagrange Taylor tables (`337 + 9 + 297` rows) and exact finite remainder bounds;
   - Uniform strip-wide hyperbolicity and opposite boundary face signs for all 36 remote strips (`21` S2-inner + `1` S2-outer + `14` S3), plus all 72 signed remote face bounds;
   - Kernel audit of all 3 bound Rouché summary certificates (`6,291,456` tile-arc checks) and derived Fourier & Cauchy tails;
   - Exact rational transfer inequalities across all 4 collars (`scale1Transfer`, `scale2InnerTransfer`, `scale2OuterTransfer`, `scale3Transfer`);
   - Exact 66-strip inventory (`33` attracting, `33` repelling) and all $\binom{66}{2} = 2{,}145$ pairwise separations (`757` energy + `1,388` spatial; `381` gap + `44` touch + `10` rectangle + `1,388` scale + `322` remote).
2. **Dual Independent Interval Engines (Python/Arb + `mpmath` $\equiv$ Pure-Stdlib Zero-Float Julia)**:
   - All 35 Scale-1 arc levels, Bernstein gradient cover, and 30 Picard–Fuchs hyperbolicity systems;
   - Direct execution of all `6,291,456` complex-tile Rouché inequalities across `[0, pi] x [-0.05i, +0.05i]`;
   - Global saddle-freeness of Scale 2 ($\min(96 q Q_6 - 25 P_5^2) \ge 2.3825 > 0$) and all `294,912` collar interval boxes;
   - Generation of all 3 Taylor tables and direct $N = 4{,}096$ quadrature of all 72 remote strip faces at 448-bit (Julia), 460-bit (`mpmath.iv`), and 4,096-bit (Arb) precision.
3. **Analytical Proofs (`paper/Hilbert16_Sextic_66.pdf`)**:
   - Quantitative return-map persistence and Liouville multiplier transfer (Theorem 3.1), global star-shapedness of Scale-2 ovals (Proposition 3.2), closed-form Scale-3 Lagrange–Bürmann expansion (Proposition 5.1), Rouché's theorem, exponential trapezoidal quadrature bound, Cauchy tail estimate, and the intermediate value theorem.

## License

MIT License (see `LICENSE`).
