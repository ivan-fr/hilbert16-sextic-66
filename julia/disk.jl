# Independent pure-stdlib directed-rounding integer verification of all 3 Lagrange-Burmann
# Taylor tables (337 S2-inner + 9 S2-outer + 297 S3 rows) and all 36 remote strips.
# Zero external packages, zero floating point, zero transcendental functions.
const SERIES_BITS = 832
include("remote.jl")

const MPZ = Base.GMP.MPZ
const ORDER_S2 = 336
const ORDER_S2O = 8
const ORDER_S3 = 296
const SCALE80 = big(10)^80
const SCALE60 = big(10)^60

@inline function cdiv_2exp!(out::BigInt, x::BigInt, shift::Int)
    MPZ.neg!(out, x)
    MPZ.fdiv_q_2exp!(out, shift)
    MPZ.neg!(out)
    return out
end

function mul_iv_scale!(
    rlo::BigInt, rhi::BigInt,
    alo::BigInt, ahi::BigInt,
    xlo::BigInt, xhi::BigInt,
    mult::Int, shift::Int,
    t1::BigInt, t2::BigInt, t3::BigInt, t4::BigInt
)
    if alo >= 0
        if xlo >= 0
            MPZ.mul!(t1, alo, xlo); MPZ.mul!(t2, ahi, xhi)
        elseif xhi <= 0
            MPZ.mul!(t1, ahi, xlo); MPZ.mul!(t2, alo, xhi)
        else
            MPZ.mul!(t1, ahi, xlo); MPZ.mul!(t2, ahi, xhi)
        end
    elseif ahi <= 0
        if xlo >= 0
            MPZ.mul!(t1, alo, xhi); MPZ.mul!(t2, ahi, xlo)
        elseif xhi <= 0
            MPZ.mul!(t1, ahi, xhi); MPZ.mul!(t2, alo, xlo)
        else
            MPZ.mul!(t1, alo, xhi); MPZ.mul!(t2, alo, xlo)
        end
    else
        MPZ.mul!(t1, alo, xlo)
        MPZ.mul!(t2, alo, xhi)
        MPZ.mul!(t3, ahi, xlo)
        MPZ.mul!(t4, ahi, xhi)
        if t2 < t1; MPZ.set!(t1, t2); end
        if t3 < t1; MPZ.set!(t1, t3); end
        if t4 < t1; MPZ.set!(t1, t4); end
        MPZ.mul!(t2, alo, xlo)
        MPZ.mul!(t3, alo, xhi)
        if t3 > t2; MPZ.set!(t2, t3); end
        MPZ.mul!(t3, ahi, xlo)
        if t3 > t2; MPZ.set!(t2, t3); end
        if t4 > t2; MPZ.set!(t2, t4); end
    end
    if mult != 1
        MPZ.mul_si!(t1, mult)
        MPZ.mul_si!(t2, mult)
    end
    MPZ.fdiv_q_2exp!(rlo, t1, shift)
    cdiv_2exp!(rhi, t2, shift)
    return nothing
end

function compute_all_series()
    s2 = box.(decimal.(readlines("data/remote_s2_h6.txt")))
    s3 = box.(decimal.(readlines("data/remote_s3_h6.txt")))
    @assert length(s2) == 23 && length(s3) == 15
    h2, h3 = s2[23], s3[15]
    grid = sample(s2, s3)
    @assert length(grid) == N_HALF

    c54 = box(5 // 4)
    c65 = box(6 // 5)
    k_big = [big(k) for k in 1:(2 * ORDER_S2 + 2)]

    nchunks = max(1, Threads.nthreads())
    chunk_size = cld(N_HALF, nchunks)
    p_s2 = [fill(ZERO, ORDER_S2 + 1) for _ in 1:nchunks]
    p_s2o = [fill(ZERO, ORDER_S2O + 1) for _ in 1:nchunks]
    p_s3 = [fill(ZERO, ORDER_S3 + 1) for _ in 1:nchunks]

    Threads.@threads for cid in 1:nchunks
        i0 = (cid - 1) * chunk_size + 1
        i1 = min(cid * chunk_size, N_HALF)
        loc_s2 = p_s2[cid]
        loc_s2o = p_s2o[cid]
        loc_s3 = p_s3[cid]
        if i0 <= i1
            slo = [big(0) for _ in 1:(2 * ORDER_S2 + 1)]
            shi = [big(0) for _ in 1:(2 * ORDER_S2 + 1)]
            t1, t2, t3, t4 = big(0), big(0), big(0), big(0)
            p1lo, p1hi, p2lo, p2hi = big(0), big(0), big(0), big(0)
            sumlo, sumhi = big(0), big(0)

            deg_u = 2 * ORDER_S2O
            wo = Vector{Box}(undef, deg_u + 1)
            w2o = Vector{Box}(undef, deg_u + 1)
            w4o = Vector{Box}(undef, deg_u + 1)
            w5o = Vector{Box}(undef, deg_u + 1)
            w6o = Vector{Box}(undef, deg_u + 1)

            for idx in i0:i1
                q, D2, P5, P6, B3, B4, P7, B5 = grid[idx]
                @assert q.lo > 0
                iq = inv_pos(q)
                r0_2 = root(iq)
                a = P5 * iq
                b = P6 * iq
                c_b3 = c54 * B3
                c_b4 = c65 * B4
                r0_pow = iq

                # 1. Scale 2 Inner Lagrange-Burmann
                for m in 0:ORDER_S2
                    km = 2 * m
                    MPZ.set!(slo[1], S); MPZ.set!(shi[1], S)
                    if km >= 1
                        MPZ.mul_si!(t1, a.lo, m + 2); MPZ.fdiv_q_2exp!(slo[2], t1, 1)
                        MPZ.mul_si!(t2, a.hi, m + 2); cdiv_2exp!(shi[2], t2, 1)
                    end
                    @inbounds for k in 2:km
                        mul_iv_scale!(p1lo, p1hi, a.lo, a.hi, slo[k], shi[k], 2 * k + m, B_BITS + 1, t1, t2, t3, t4)
                        mul_iv_scale!(p2lo, p2hi, b.lo, b.hi, slo[k - 1], shi[k - 1], k + m, B_BITS, t1, t2, t3, t4)
                        MPZ.add!(sumlo, p1lo, p2lo); MPZ.add!(sumhi, p1hi, p2hi)
                        MPZ.fdiv_q!(slo[k + 1], sumlo, k_big[k])
                        MPZ.cdiv_q!(shi[k + 1], sumhi, k_big[k])
                    end
                    s_km = Box(copy(slo[km + 1]), copy(shi[km + 1]))
                    val = D2 * s_km
                    if m >= 1
                        s_km1 = Box(copy(slo[km]), copy(shi[km]))
                        s_km2 = Box(copy(slo[km - 1]), copy(shi[km - 1]))
                        val = val + c_b3 * s_km1 + c_b4 * s_km2
                    end
                    loc_s2[m + 1] = loc_s2[m + 1] + (r0_pow / (2 * m + 4)) * val
                    if m < ORDER_S2
                        r0_pow = r0_pow * r0_2
                    end
                end

                # 2. Scale 2 Outer (w^6 - u a1 w^5 + u^2 a2 w^4 = 1 up to u^16)
                q6 = -P6
                iq6 = inv_pos(q6)
                q6_m16 = inv_pos(cbrt_box(root(q6)))
                q6_m13 = q6_m16 * q6_m16
                q6_m23 = q6_m13 * q6_m13
                q6_m56 = q6_m23 * q6_m16
                a1 = P5 * q6_m56
                a2 = q * q6_m23

                wo[1] = UNIT; w2o[1] = UNIT; w4o[1] = UNIT; w5o[1] = UNIT; w6o[1] = UNIT
                for k in 1:deg_u
                    w2_ex = ZERO
                    for j in 1:(k - 1)
                        w2_ex = w2_ex + wo[j + 1] * wo[k - j + 1]
                    end
                    w4_ex = ZERO
                    for j in 1:(k - 1)
                        w4_ex = w4_ex + w2o[j + 1] * w2o[k - j + 1]
                    end
                    w4_ex = w4_ex + w2_ex + w2_ex
                    w6_ex = ZERO
                    for j in 1:(k - 1)
                        w6_ex = w6_ex + w4o[j + 1] * w2o[k - j + 1]
                    end
                    w6_ex = w6_ex + w4_ex + w2_ex
                    rhs = a1 * w5o[k] - (k >= 2 ? a2 * w4o[k - 1] : ZERO) - w6_ex
                    wk = rhs / 6
                    wo[k + 1] = wk
                    w2o[k + 1] = w2_ex + wk + wk
                    w4o[k + 1] = w4_ex + box(4) * wk
                    s5 = ZERO
                    for j in 0:k
                        s5 = s5 + w4o[j + 1] * wo[k - j + 1]
                    end
                    w5o[k + 1] = s5
                    w6o[k + 1] = w6_ex + box(6) * wk
                end
                co_b4 = (iq6 * B4) / 5
                co_b3 = (q6_m56 * B3) / 4
                co_d2 = (q6_m23 * D2) / 4
                for m in 0:ORDER_S2O
                    k = 2 * m
                    v_o = co_b4 * w6o[k + 1]
                    if k >= 1; v_o = v_o + co_b3 * w5o[k]; end
                    if k >= 2; v_o = v_o + co_d2 * w4o[k - 1]; end
                    loc_s2o[m + 1] = loc_s2o[m + 1] + v_o
                end

                # 3. Scale 3 closed-form Lagrange-Burmann (combined O(1) step_all = q6^(-1/3) * 12*h3 * a3^2)
                a3 = P7 * iq6
                a3_2 = a3 * a3
                c_b4_s3 = B4 / 5
                c_b5_s3 = B5 / 6
                loc_s3[1] = loc_s3[1] + iq6 * c_b4_s3
                step_r = q6_m13 * (box(12) * h3)
                step_all = step_r * a3_2
                term_s3 = (iq6 * step_r) * (c_b4_s3 * a3_2 + c_b5_s3 * a3)
                for m in 1:ORDER_S3
                    loc_s3[m + 1] = loc_s3[m + 1] + term_s3
                    if m < ORDER_S3
                        term_s3 = term_s3 * step_all
                    end
                end
            end
        end
    end

    out_s2 = fill(ZERO, ORDER_S2 + 1)
    out_s2o = fill(ZERO, ORDER_S2O + 1)
    out_s3 = fill(ZERO, ORDER_S3 + 1)
    for cid in 1:nchunks
        for m in 1:(ORDER_S2 + 1); out_s2[m] = out_s2[m] + p_s2[cid][m]; end
        for m in 1:(ORDER_S2O + 1); out_s2o[m] = out_s2o[m] + p_s2o[cid][m]; end
        for m in 1:(ORDER_S3 + 1); out_s3[m] = out_s3[m] + p_s3[cid][m]; end
    end

    # Scale 2 Inner: y = X_*/8, UNIT = 10^80
    tab_s2 = Vector{Tuple{BigInt, BigInt}}(undef, ORDER_S2 + 1)
    hs2 = box(8) * h2
    hs2_pow = UNIT
    for m in 0:ORDER_S2
        z = (out_s2[m + 1] / N_HALF) * hs2_pow
        lo = fld(z.lo * SCALE80, S)
        hi = cld(z.hi * SCALE80, S)
        @assert hi == lo + 1 "S2 row $m width $(hi - lo)"
        tab_s2[m + 1] = (lo, hi)
        hs2_pow = hs2_pow * hs2
    end

    # Scale 2 Outer: v = X^{-2/3}, UNIT = 10^80
    tab_s2o = Vector{Tuple{BigInt, BigInt}}(undef, ORDER_S2O + 1)
    for m in 0:ORDER_S2O
        z = out_s2o[m + 1] / N_HALF
        lo = fld(z.lo * SCALE80, S)
        hi = cld(z.hi * SCALE80, S)
        if hi == lo; hi = lo + 1; end
        @assert 1 <= hi - lo <= 2 "S2 outer row $m width $(hi - lo)"
        tab_s2o[m + 1] = (lo, hi)
    end

    # Scale 3: y = X_*/4, UNIT = 10^60, beta_m / 3^m (since 3 * 4 * h3 was folded into step_r)
    tab_s3 = Vector{Tuple{BigInt, BigInt}}(undef, ORDER_S3 + 1)
    pow3 = big(1)
    for m in 0:ORDER_S3
        beta_rat = big(1) // 1
        if m >= 1
            beta_rat = big(3) // (3 + m)
            for j in 1:(2 * m)
                beta_rat *= (7 * m - 3 * (j - 1)) // (3 * j)
            end
            pow3 *= 3
        end
        z = (out_s3[m + 1] * box(beta_rat // pow3)) / N_HALF
        lo = fld(z.lo * SCALE60, S)
        hi = cld(z.hi * SCALE60, S)
        @assert hi == lo + 1 "S3 row $m width $(hi - lo)"
        tab_s3[m + 1] = (lo, hi)
    end

    return tab_s2, tab_s2o, tab_s3
end

function format_tab(tab::Vector{Tuple{BigInt, BigInt}})
    io = IOBuffer()
    for (idx, (lo, hi)) in enumerate(tab)
        println(io, idx - 1, "\t", lo, "\t", hi)
    end
    return String(take!(io))
end

function main()
    tab_s2, tab_s2o, tab_s3 = compute_all_series()
    outputs = [
        ("taylor_s2_h6.tsv", format_tab(tab_s2)),
        ("taylor_s2_outer_h6.tsv", format_tab(tab_s2o)),
        ("taylor_s3_h6.tsv", format_tab(tab_s3)),
    ]
    if length(ARGS) == 2 && ARGS[1] == "--outdir"
        outdir = ARGS[2]
        mkpath(outdir)
        for (fname, txt) in outputs
            write(joinpath(outdir, fname), txt)
        end
        println("Wrote 3 zero-float Taylor tables (337 + 9 + 297 rows) to ", outdir)
    else
        for (fname, txt) in outputs
            expected = read(joinpath("data", fname), String)
            @assert txt == expected "Taylor mismatch against data/$fname"
        end
        println("All 3 zero-float directed-rounding Taylor tables (337 + 9 + 297 rows) verified identically against data/.")
    end
    flush(stdout)
end

if abspath(PROGRAM_FILE) == (@__FILE__)
    main()
end
