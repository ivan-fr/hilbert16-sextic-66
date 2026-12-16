# Independent exact rational verification over Q (zero sqrt(d), zero floating point):
# exact 54-monomial bivariate reconstruction, Euler angular identity, and degree-5 divergence.
include("decimal.jl")

const Poly = Dict{Tuple{Int, Int}, Rational{BigInt}}

function padd(a::Poly, b::Poly, scale::Rational{BigInt} = big(1) // 1)::Poly
    out = copy(a)
    for (k, v) in b
        nv = get(out, k, big(0) // 1) + scale * v
        if iszero(nv)
            delete!(out, k)
        else
            out[k] = nv
        end
    end
    return out
end

function pmul(a::Poly, b::Poly)::Poly
    out = Poly()
    for ((i1, j1), v1) in a, ((i2, j2), v2) in b
        key = (i1 + i2, j1 + j2)
        out[key] = get(out, key, big(0) // 1) + v1 * v2
    end
    filter!(kv -> !iszero(kv.second), out)
    return out
end

pscale(a::Poly, s::Rational{BigInt}) = iszero(s) ? Poly() : Poly(k => s * v for (k, v) in a)
pscale(a::Poly, s::Integer) = pscale(a, big(s) // 1)

function ppow(a::Poly, n::Int)::Poly
    res = Poly((0, 0) => big(1) // 1)
    base = a
    e = n
    while e > 0
        if (e & 1) != 0
            res = pmul(res, base)
        end
        e >>= 1
        if e > 0
            base = pmul(base, base)
        end
    end
    return res
end

pdx(a::Poly) = Poly((i - 1, j) => v * i for ((i, j), v) in a if i > 0)
pdy(a::Poly) = Poly((i, j - 1) => v * j for ((i, j), v) in a if j > 0)
phomog(a::Poly, d::Int) = Poly(k => v for (k, v) in a if k[1] + k[2] == d)

function verify_rational_field()
    p, k, g, d, u, v, b, L, N, X, Y, T, C = decimal.(readlines("data/params.txt"))
    s2 = decimal.(readlines("data/remote_s2_h6.txt"))
    s3 = decimal.(readlines("data/remote_s3_h6.txt"))
    @assert length(s2) == 23 && length(s3) == 15

    witness = Dict(first(r) => last(r) for r in split.(readlines("data/witness_h6.tsv")) if !isempty(r))
    δ2 = decimal(witness["delta2"])
    δ3 = decimal(witness["delta3"])
    η = decimal(witness["eta"])
    ε = decimal(witness["epsilon"])
    rad = decimal(witness["d"])
    @assert (δ2, δ3, η, ε, rad) == (decimal("1e-260"), decimal("1e-580"), decimal("1e-320"), decimal("1e-120"), d)
    @assert δ3 == δ2 * η

    r_str = strip(read("data/sqrt_d_rat_h6.txt", String))
    @assert witness["r_d"] == r_str
    r_d = decimal(r_str)
    @assert 1 // 5 < r_d < 1 // 4
    @assert 4 // 100 < d < 1
    @assert 0 < d - r_d^2 < decimal("1e-360")

    raw_rows = [
        split(s) for s in readlines("data/field_rational_h6.tsv")
        if !isempty(strip(s)) && !startswith(strip(s), "#") && !startswith(strip(s), "component")
    ]
    f_file, g_file = Poly(), Poly()
    for (cs, is_, js, ns, ds) in raw_rows
        i, j = parse(Int, is_), parse(Int, js)
        @assert i >= 0 && j >= 0 && 1 <= i + j <= 6
        val = parse(BigInt, ns) // parse(BigInt, ds)
        @assert !iszero(val)
        target = (cs == "f" || cs == "0") ? f_file : g_file
        @assert !haskey(target, (i, j))
        target[(i, j)] = val
    end
    @assert length(f_file) == 27 && length(g_file) == 27
    @assert count(((i, j),) -> i + j == 6, keys(f_file)) == 7
    @assert count(((i, j),) -> i + j == 6, keys(g_file)) == 7

    px = Poly((1, 0) => big(1) // 1)
    py = Poly((0, 1) => big(1) // 1)
    onep = Poly((0, 0) => big(1) // 1)

    z1 = pscale(px, r_d)
    z2 = padd(py, px, -p)
    t1 = ppow(z1, 2)
    t2 = ppow(z2, 2)
    ell = padd(t1, t2)
    ell2 = ppow(ell, 2)
    ell3 = ppow(ell, 3)

    c1, s1 = z1, z2
    c2 = padd(t1, t2, -big(1) // 1)
    s2h = pscale(pmul(z1, z2), 2)
    c3 = padd(pmul(c2, c1), pmul(s2h, s1), -big(1) // 1)
    s3h = padd(pmul(s2h, c1), pmul(c2, s1))
    c4 = padd(pmul(c3, c1), pmul(s3h, s1), -big(1) // 1)
    s4h = padd(pmul(s3h, c1), pmul(c3, s1))
    c5 = padd(pmul(c4, c1), pmul(s4h, s1), -big(1) // 1)
    s5h = padd(pmul(s4h, c1), pmul(c4, s1))
    c6 = padd(pmul(c5, c1), pmul(s5h, s1), -big(1) // 1)
    s6h = padd(pmul(s5h, c1), pmul(c5, s1))
    c7 = padd(pmul(c6, c1), pmul(s6h, s1), -big(1) // 1)
    s7h = padd(pmul(s6h, c1), pmul(c6, s1))

    P5 = padd(
        padd(pmul(padd(pscale(c1, s2[1]), pscale(s1, s2[2])), ell2),
             pmul(padd(pscale(c3, s2[3]), pscale(s3h, s2[4])), ell)),
        padd(pscale(c5, s2[5]), pscale(s5h, s2[6])),
    )
    P6 = padd(
        padd(padd(pscale(ell3, s2[7]), pmul(padd(pscale(c2, s2[8]), pscale(s2h, s2[9])), ell2)),
             pmul(padd(pscale(c4, s2[10]), pscale(s4h, s2[11])), ell)),
        padd(pscale(c6, s2[12]), pscale(s6h, s2[13])),
    )
    B3 = padd(pmul(padd(pscale(c1, s2[14]), pscale(s1, s2[15])), ell),
              padd(pscale(c3, s2[16]), pscale(s3h, s2[17])))
    B4 = padd(padd(pscale(ell2, s2[18]), pmul(padd(pscale(c2, s2[19]), pscale(s2h, s2[20])), ell)),
              padd(pscale(c4, s2[21]), pscale(s4h, s2[22])))
    P7 = padd(
        padd(padd(pmul(padd(pscale(c1, s3[1]), pscale(s1, s3[2])), ell3),
                  pmul(padd(pscale(c3, s3[3]), pscale(s3h, s3[4])), ell2)),
             pmul(padd(pscale(c5, s3[5]), pscale(s5h, s3[6])), ell)),
        padd(pscale(c7, s3[7]), pscale(s7h, s3[8])),
    )
    B5 = padd(
        padd(pmul(padd(pscale(c1, s3[9]), pscale(s1, s3[10])), ell2),
             pmul(padd(pscale(c3, s3[11]), pscale(s3h, s3[12])), ell)),
        padd(pscale(c5, s3[13]), pscale(s5h, s3[14])),
    )

    q_in = padd(pmul(z2, padd(py, px, -k)), Poly((2, 0) => -d))
    H = padd(
        Poly((2, 0) => big(1) // 1, (0, 2) => -b, (3, 0) => u, (2, 1) => v, (0, 3) => big(1) // 1),
        padd(pmul(q_in, q_in), pscale(pmul(ppow(px, 2), ppow(z2, 2)), g^2)),
        -big(1) // 1,
    )
    D2 = Poly((2, 0) => X, (1, 1) => Y, (0, 2) => T)
    Psi = padd(padd(pscale(onep, C // 2), Poly((1, 0) => L // 3, (0, 1) => N // 3)), pscale(D2, big(1) // 4))

    d2_sq = δ2^2
    d2sq_d3 = d2_sq * δ3
    K = padd(padd(padd(H, P5, δ2), P6, d2_sq), P7, d2sq_d3)
    R_pot = padd(padd(padd(Psi, B3, δ2 // 4), B4, d2_sq // 5), B5, d2sq_d3 // 6)

    f_exp = padd(pscale(pdy(K), -1), pmul(px, R_pot), ε)
    g_exp = padd(pdx(K), pmul(py, R_pot), ε)
    @assert f_file == f_exp && g_file == g_exp

    lhs_euler = padd(pmul(px, g_exp), pmul(py, f_exp), -big(1) // 1)
    rhs_euler = Poly()
    for m in 1:6
        rhs_euler = padd(rhs_euler, phomog(K, m + 1), big(m + 1) // 1)
    end
    @assert lhs_euler == rhs_euler

    div_act = padd(pdx(f_exp), pdy(g_exp))
    div_exp = pscale(
        padd(
            padd(
                padd(
                    padd(pscale(onep, C), Poly((1, 0) => L, (0, 1) => N, (2, 0) => X, (1, 1) => Y, (0, 2) => T)),
                    B3, (big(5) // 4) * δ2,
                ),
                B4, (big(6) // 5) * d2_sq,
            ),
            B5, (big(7) // 6) * d2sq_d3,
        ),
        ε,
    )
    @assert div_act == div_exp

    println("Exact rational sextic witness (54 terms over Q, 14 deg-6), Euler angular & degree-5 divergence verified.")
    flush(stdout)
end

abspath(PROGRAM_FILE) == (@__FILE__) && verify_rational_field()
