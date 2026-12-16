# Independent pure-stdlib Julia verification of all 66 strips and 2,145 pairwise separations.
include("decimal.jl")

const S2_OUTER_X_LO = big(32_000_000_000_000_000)
const S2_OUTER_X_HI = big(100_000_000_000_000_000)

function frac(t)
    a = split(t, '/')
    @assert 1 <= length(a) <= 2
    parse(BigInt, a[1]) // (length(a) == 1 ? big(1) : parse(BigInt, a[2]))
end

function check_limits()
    w = Dict(first(r) => last(r) for r in split.(readlines("data/witness_h6.tsv")) if !isempty(r))
    δ2, δ3, η, ε, d = decimal(w["delta2"]), decimal(w["delta3"]), decimal(w["eta"]), decimal(w["epsilon"]), decimal(w["d"])
    s2 = decimal.(readlines("data/remote_s2_h6.txt"))
    s3 = decimal.(readlines("data/remote_s3_h6.txt"))
    @assert length(s2) == 23 && length(s3) == 15
    h2, h3 = s2[23], s3[15]
    ten(n) = (big(10) // 1)^n
    @assert δ2 == ten(-260) && δ3 == ten(-580) && η == ten(-320) && ε == ten(-120) && d > 4 * ten(-2)
    @assert 32 * ten(-3) < h2 < 33 * ten(-3)
    @assert 20 * ten(-4) < h3 < 21 * ten(-4)
    @assert sum(abs, s2[1:6]) < 6 // 10
    @assert sum(abs, s2[7:13]) < 3 // 10
    @assert sum(abs, s2[14:17]) < 2
    @assert sum(abs, s2[18:22]) < 1
    @assert sum(abs, s3[1:8]) < 3 // 2
    @assert sum(abs, s3[9:14]) < 16

    # Scale-1 and 3-scale spatial separation & perturbation budgets
    @assert 500 * 5 * 202 < ten(6)
    @assert 3 * 101 * ten(18) * δ2 < ten(-238) < 15 // 100
    @assert ten(6) * η <= ten(-314) < 5 // 100
    tau = 13 * ten(-360)
    @assert (ten(5) * δ2 + ten(4) * δ2^2 + ten(5) * η) / ε + (4000 / ε + 20) * tau < ten(-100)
    @assert (ten(5) * η + ten(5) * η^2) / ε + (ten(5) / ε + 100) * tau < ten(-180)
    return h2, h3
end

scale_of_id(i::Int) = i <= 30 ? 1 : (i <= 52 ? 2 : 3)

function report()
    h2, h3 = check_limits()
    labels = split.(readlines(only(ARGS)))
    rows = split.(readlines("data/strips_h6.tsv")[2:end])
    centers = split.(readlines("data/centers.tsv"))
    roots_s2 = parse.(Int, readlines("data/roots_s2_h6.txt"))
    roots_s3 = parse.(Int, readlines("data/roots_s3_h6.txt"))
    @assert length(rows) == 66 && length(labels) == length(centers) == 30
    @assert length(roots_s2) == 21 && length(roots_s3) == 14
    @assert count(r -> r[5] == "repelling", rows) == 33
    @assert count(r -> r[5] == "attracting", rows) == 33
    for (i, (idx, f, a, b, s)) in enumerate(rows)
        @assert parse(Int, idx) == i && frac(a) < frac(b)
        if i <= 30
            _, n, e, r = centers[i]
            @assert f == n && labels[i][1:3] == [idx, f, s]
            m = f == "Far" ? big(10)^72 : big(1)
            @assert frac(a) + frac(b) == 2 * m * decimal(e)
            @assert frac(b) - frac(a) == 4 * m * decimal(r)
        elseif i <= 51
            j = i - 30
            rn = roots_s2[j]
            @assert f == "Remote2Inner" && s == (isodd(j) ? "attracting" : "repelling")
            @assert frac(a) == -(h2 * (rn + 2) // 100)^2 && frac(b) == -(h2 * (rn - 2) // 100)^2
        elseif i == 52
            @assert f == "Remote2Outer" && s == "repelling"
            @assert frac(a) == -S2_OUTER_X_HI^2 && frac(b) == -S2_OUTER_X_LO^2
        else
            j = i - 52
            rn = roots_s3[j]
            @assert f == "Remote3" && s == (isodd(j) ? "attracting" : "repelling")
            @assert frac(a) == -(h3 * (rn + 2) // 100)^3 && frac(b) == -(h3 * (rn - 2) // 100)^3
        end
    end
    println("i\tj\treason")
    n_energy = 0
    n_spatial = 0
    for i in 1:65, j in (i + 1):66
        if scale_of_id(i) != scale_of_id(j)
            label = "spatial"
            n_spatial += 1
        else
            @assert frac(rows[i][4]) < frac(rows[j][3]) || frac(rows[j][4]) < frac(rows[i][3])
            label = "energy"
            n_energy += 1
        end
        println(i, "\t", j, "\t", label)
    end
    @assert n_energy == 757 && n_spatial == 1388
    flush(stdout)
end

report()
