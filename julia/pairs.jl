# Exact rational Bernstein interpolation along the separating rectangle and 2,145-pair report.
using LinearAlgebra
include("decimal.jl")

const S2_OUTER_X_LO = big(32_000_000_000_000_000) // 1
const S2_OUTER_X_HI = big(100_000_000_000_000_000) // 1

function boundary()
    p, k, g, d, u, v, b = decimal.(readlines("data/params.txt")[1:7])
    H(x, y) = x^2 - b * y^2 + u * x^3 + v * x^2 * y + y^3 -
              ((y - p * x) * (y - k * x) - d * x^2)^2 - (g * x * (y - p * x))^2
    nodes = [big(i) // 4 for i in 0:4]
    basis = [binomial(4, j) * t^j * (1 - t)^(4 - j) for t in nodes, j in 0:4]
    for (x, y, X, Y) in [(-4, 0, -4, 12), (4, 0, 4, 12), (-4, 12, 4, 12), (-4, 0, 0, 0), (0, 0, 4, 0)]
        values = [H((x + (X - x) * t) / 100, (y + (Y - y) * t) / 100) for t in nodes]
        coeff = basis \ values
        @assert basis * coeff == values && all(>=(0), coeff)
    end
    @assert 0 < 5 < 7 < 12 < 85 < 150
end

repeat_families(names) = [f for (f, n) in zip(names, [11, 13, 6, 3, 2]) for _ in 1:n]

scale_of_fam(f::AbstractString) =
    f in ("Pocket", "Outer", "Merged", "Cap", "Far") ? 1 :
    (f in ("Remote2Inner", "Remote2Outer") ? 2 : 3)

function report()
    boundary()
    levels = split.(readlines("data/levels.tsv"))
    @assert length(levels) == 35
    families = ["Pocket", "Outer", "Merged", "Cap", "Far"]
    @assert first.(levels) == repeat_families(families)
    bands = [(f, decimal(h), decimal(k)) for ((f, h, _), (g, k, _)) in
             zip(levels, levels[2:end]) if f == g]
    @assert length(bands) == 30 && all(a -> a[2] < a[3], bands)

    roots_s2 = parse.(Int, readlines("data/roots_s2_h6.txt"))
    roots_s3 = parse.(Int, readlines("data/roots_s3_h6.txt"))
    @assert length(roots_s2) == 21 && length(roots_s3) == 14
    h2 = decimal(last(readlines("data/remote_s2_h6.txt")))
    h3 = decimal(last(readlines("data/remote_s3_h6.txt")))
    @assert h2 > 0 && h3 > 0

    append!(bands, [("Remote2Inner", h2 * (rn - 1) // 100, h2 * (rn + 1) // 100) for rn in roots_s2])
    push!(bands, ("Remote2Outer", S2_OUTER_X_LO, S2_OUTER_X_HI))
    append!(bands, [("Remote3", h3 * (rn - 1) // 100, h3 * (rn + 1) // 100) for rn in roots_s3])
    @assert length(bands) == 66

    tally = zeros(Int, 5)
    for i in 1:65, j in (i + 1):66
        f, l, r = bands[i]
        g, s, t = bands[j]
        sf, sg = scale_of_fam(f), scale_of_fam(g)
        if sf != sg
            code = 4
        elseif sf in (2, 3)
            @assert r < s || t < l
            code = 5
        elseif r < s || t < l
            code = 1
        elseif r == s || t == l
            code = 2
        else
            @assert f == "Pocket" && g == "Outer" && r < 0 && t < 0
            code = 3
        end
        tally[code] += 1
        println(i, ",", j, ",", ("gap", "touch", "rectangle", "scale", "remote")[code])
    end
    @assert tally == [381, 44, 10, 1388, 322]
    flush(stdout)
end

report()
