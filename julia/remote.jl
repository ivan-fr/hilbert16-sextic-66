# Directed dyadic arithmetic for all 72 remote sextic strip faces
# (42 Scale-2 inner + 2 Scale-2 outer + 28 Scale-3).
# Zero external packages, zero floating point, zero transcendental functions.
include("decimal.jl")

const B_BITS = isdefined(@__MODULE__, :SERIES_BITS) ? SERIES_BITS : 448
const S = big(1) << B_BITS
const S2 = S * S
const N = 4096
const N_HALF = N ÷ 2
const SCALE64 = big(10)^64

const S2_OUTER_X_LO = big(32_000_000_000_000_000)
const S2_OUTER_X_HI = big(100_000_000_000_000_000)

struct Box
    lo::BigInt
    hi::BigInt
    function Box(a, b)
        @assert a <= b
        new(a, b)
    end
end

box(x) = Box(floor(BigInt, S * x), ceil(BigInt, S * x))
Base.:+(x::Box, y::Box) = Box(x.lo + y.lo, x.hi + y.hi)
Base.:-(x::Box, y::Box) = Box(x.lo - y.hi, x.hi - y.lo)
Base.:-(x::Box) = Box(-x.hi, -x.lo)

function Base.:*(x::Box, y::Box)
    z = (x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi)
    Box(minimum(z) >> B_BITS, ((maximum(z) - 1) >> B_BITS) + 1)
end

function Base.:/(x::Box, n::Int)
    @assert n > 0
    Box(fld(x.lo, n), cld(x.hi, n))
end

function inv_pos(x::Box)
    @assert x.lo > 0
    Box(fld(S2, x.hi), cld(S2, x.lo))
end

function root(x::Box)
    @assert x.lo >= 0
    Box(isqrt(x.lo << B_BITS), isqrt(x.hi << B_BITS) + 1)
end

function icbrt(n::BigInt)
    @assert n >= 0
    iszero(n) && return big(0)
    k = cld(ndigits(n, base = 2), 3)
    x = big(1) << k
    while true
        x2 = x * x
        nx = (2 * x + n ÷ x2) ÷ 3
        if nx >= x
            break
        end
        x = nx
    end
    while (x + 1)^3 <= n
        x += 1
    end
    while x^3 > n
        x -= 1
    end
    return x
end

function cbrt_box(x::Box)
    @assert x.lo >= 0
    lo = icbrt(x.lo << (2 * B_BITS))
    hi = icbrt(x.hi << (2 * B_BITS))
    if hi^3 < (x.hi << (2 * B_BITS))
        hi += 1
    end
    return Box(lo, hi)
end

mag(x::Box) = max(abs(x.lo), abs(x.hi))

const UNIT = box(1)
const ZERO = box(0)
const B4 = box(4)
const B5 = box(5)
const B6 = box(6)
const B7 = box(7)

function sample(s2, s3)
    vals = decimal.(readlines("data/params.txt"))
    @assert length(vals) == 13
    p, k, g, d = vals[1:4]
    X, Y, T = vals[10:12]
    ds = root(box(d))
    invroot = inv_pos(ds)
    a = box(p - k) * invroot
    q0 = box(((p - k)^2 / d + g^2 / d - 4) / 8)
    q1 = -a / 2
    XX = (X + Y * p + T * p^2) / d
    D0, D1, D2 = box((XX + T) / 2), box((XX - T) / 2), box((Y + 2 * T * p) / 2) * invroot

    # Ten halvings from pi/2 give cos(pi/2048), sin(pi/2048) via exact integer isqrt.
    u0 = ZERO
    for _ in 1:10
        u0 = root((UNIT + u0) / 2)
    end
    v0 = root(UNIT - u0 * u0)

    tab = Vector{Tuple{Box, Box}}(undef, 11)
    uc, vs = u0, v0
    for b in 1:11
        tab[b] = (uc, vs)
        uc, vs = uc * uc - vs * vs, uc * vs + vs * uc
    end
    @assert uc.lo <= -S <= uc.hi && vs.lo <= 0 <= vs.hi

    out = Vector{NTuple{8, Box}}(undef, N_HALF)
    for idx in 0:(N_HALF - 1)
        c1, s1 = UNIT, ZERO
        for bit in 0:10
            if (idx & (1 << bit)) != 0
                cb, sb = tab[bit + 1]
                c1, s1 = c1 * cb - s1 * sb, s1 * cb + c1 * sb
            end
        end
        c2, s2a = c1 * c1 - s1 * s1, c1 * s1 + s1 * c1
        c3, s3a = c1 * c2 - s1 * s2a, c1 * s2a + s1 * c2
        c4, s4a = c2 * c2 - s2a * s2a, c2 * s2a + s2a * c2
        c5, s5a = c1 * c4 - s1 * s4a, c1 * s4a + s1 * c4
        c6, s6a = c3 * c3 - s3a * s3a, c3 * s3a + s3a * c3
        c7, s7a = c1 * c6 - s1 * s6a, c1 * s6a + s1 * c6
        q = UNIT + q0 * (UNIT - c4) + q1 * s4a
        D = D0 + D1 * c2 + D2 * s2a
        P5 = s2[1] * c1 + s2[2] * s1 + s2[3] * c3 + s2[4] * s3a + s2[5] * c5 + s2[6] * s5a
        P6 = s2[7] + s2[8] * c2 + s2[9] * s2a + s2[10] * c4 + s2[11] * s4a + s2[12] * c6 + s2[13] * s6a
        B3 = s2[14] * c1 + s2[15] * s1 + s2[16] * c3 + s2[17] * s3a
        B4 = s2[18] + s2[19] * c2 + s2[20] * s2a + s2[21] * c4 + s2[22] * s4a
        P7 = s3[1] * c1 + s3[2] * s1 + s3[3] * c3 + s3[4] * s3a + s3[5] * c5 + s3[6] * s5a + s3[7] * c7 + s3[8] * s7a
        B5 = s3[9] * c1 + s3[10] * s1 + s3[11] * c3 + s3[12] * s3a + s3[13] * c5 + s3[14] * s5a
        out[idx + 1] = (q, D, P5, P6, B3, B4, P7, B5)
    end
    return out
end

const RAD_PAD = S >> 300

function radius_s2_in(q::Box, a::Box, b::Box)
    qm = (q.lo + q.hi) >> 1
    am = (a.lo + a.hi) >> 1
    bm = (b.lo + b.hi) >> 1
    m = isqrt(isqrt((S^5) ÷ qm))
    for _ in 1:10
        m2 = (m * m) >> B_BITS
        m3 = (m2 * m) >> B_BITS
        m4 = (m2 * m2) >> B_BITS
        f = ((m4 * (qm - ((am * m) >> B_BITS) - ((bm * m2) >> B_BITS))) >> B_BITS) - S
        df = (m3 * (4 * qm - ((5 * am * m) >> B_BITS) - ((6 * bm * m2) >> B_BITS))) >> B_BITS
        m -= (f << B_BITS) ÷ df
    end
    l = m - RAD_PAD; u = m + RAD_PAD
    @assert 0 < l < u && 5 * u < 9 * S
    r = Box(l, u)
    @assert (B4 * q - B5 * a * r - B6 * b * (r * r)).lo > 0
    rl = Box(l, l); ru = Box(u, u)
    rl2 = rl * rl; ru2 = ru * ru
    @assert ((rl2 * rl2) * (q - a * rl - b * rl2)).hi < S
    @assert ((ru2 * ru2) * (q - a * ru - b * ru2)).lo > S
    return r
end

function radius_s2_out(q6::Box, uP5::Box, u2q::Box)
    q6m = (q6.lo + q6.hi) >> 1
    am = (uP5.lo + uP5.hi) >> 1
    bm = (u2q.lo + u2q.hi) >> 1
    m = icbrt(isqrt((S^7) ÷ q6m) << (2 * B_BITS))
    # Approximate start m ~ q6^(-1/6) in fixed point S:
    inv_q6_m = (S2) ÷ q6m
    m = icbrt(isqrt(inv_q6_m << B_BITS) << (2 * B_BITS))
    for _ in 1:12
        m2 = (m * m) >> B_BITS
        m3 = (m2 * m) >> B_BITS
        m4 = (m2 * m2) >> B_BITS
        f = ((m4 * (bm - ((am * m) >> B_BITS) + ((q6m * m2) >> B_BITS))) >> B_BITS) - S
        df = (m3 * (4 * bm - ((5 * am * m) >> B_BITS) + ((6 * q6m * m2) >> B_BITS))) >> B_BITS
        m -= (f << B_BITS) ÷ df
    end
    l = m - RAD_PAD; u = m + RAD_PAD
    @assert 0 < l < u && u < 3 * S
    r = Box(l, u)
    @assert (B4 * u2q - B5 * uP5 * r + B6 * q6 * (r * r)).lo > 0
    rl = Box(l, l); ru = Box(u, u)
    rl2 = rl * rl; ru2 = ru * ru
    @assert ((rl2 * rl2) * (u2q - uP5 * rl + q6 * rl2)).hi < S
    @assert ((ru2 * ru2) * (u2q - uP5 * ru + q6 * ru2)).lo > S
    return r
end

function radius_s3(q6::Box, a::Box)
    q6m = (q6.lo + q6.hi) >> 1
    am = (a.lo + a.hi) >> 1
    inv_q6_m = S2 ÷ q6m
    m = icbrt(isqrt(inv_q6_m << B_BITS) << (2 * B_BITS))
    for _ in 1:12
        m2 = (m * m) >> B_BITS
        m4 = (m2 * m2) >> B_BITS
        m5 = (m4 * m) >> B_BITS
        m6 = (m5 * m) >> B_BITS
        f = ((m6 * (q6m - ((am * m) >> B_BITS))) >> B_BITS) - S
        df = (m5 * (6 * q6m - ((7 * am * m) >> B_BITS))) >> B_BITS
        m -= (f << B_BITS) ÷ df
    end
    l = m - RAD_PAD; u = m + RAD_PAD
    @assert 0 < l < u && u < 3 * S
    r = Box(l, u)
    @assert (B6 * q6 - B7 * a * r).lo > 0
    rl = Box(l, l); ru = Box(u, u)
    rl2 = rl * rl; rl6 = rl2 * rl2 * rl2
    ru2 = ru * ru; ru6 = ru2 * ru2 * ru2
    @assert (rl6 * (q6 - a * rl)).hi < S
    @assert (ru6 * (q6 - a * ru)).lo > S
    return r
end

function main()
    s2 = box.(decimal.(readlines("data/remote_s2_h6.txt")))
    s3 = box.(decimal.(readlines("data/remote_s3_h6.txt")))
    @assert length(s2) == 23 && length(s3) == 15
    h2, h3 = s2[23], s3[15]
    roots_s2 = parse.(Int, readlines("data/roots_s2_h6.txt"))
    roots_s3 = parse.(Int, readlines("data/roots_s3_h6.txt"))
    @assert length(roots_s2) == 21 && length(roots_s3) == 14
    grid = sample(s2, s3)
    table = readlines("data/bounds_h6.tsv")
    @assert length(table) == 72 && N > 204 * 20 && big(7)^102 - 1 > 60 * big(10)^82

    jobs = Tuple{Int, Int, Int, Int}[]  # (face_idx, domain 1/2/3, param, side)
    fid = 0
    for rn in roots_s2, side in (-1, 1)
        push!(jobs, (fid, 1, rn, side)); fid += 1
    end
    for side in (-1, 1)
        push!(jobs, (fid, 2, 0, side)); fid += 1
    end
    for rn in roots_s3, side in (-1, 1)
        push!(jobs, (fid, 3, rn, side)); fid += 1
    end
    @assert length(jobs) == 72

    results = Vector{Tuple{Int, BigInt, BigInt}}(undef, 72)
    err = cld(S, big(10)^85)

    Threads.@threads for job_idx in 1:72
        face_idx, dom, rn, side = jobs[job_idx]
        total = ZERO
        if dom == 1
            t = root((h2 * box(rn + side)) / 100)
            t2 = t * t
            for (q, D, P5, P6, B3, B4, _, _) in grid
                tP5 = t * P5
                t2P6 = t2 * P6
                for sgn in (1, -1)
                    a = sgn == 1 ? tP5 : -tP5
                    b3s = sgn == 1 ? B3 : -B3
                    r = radius_s2_in(q, a, t2P6)
                    r2 = r * r; r4 = r2 * r2; tr = t * r
                    total = total + r4 * (D / 4 + (tr * b3s) / 4 + ((tr * tr) * B4) / 5)
                end
            end
        elseif dom == 2
            X_val = side == -1 ? S2_OUTER_X_LO : S2_OUTER_X_HI
            u = inv_pos(cbrt_box(box(X_val)))
            u2 = u * u
            for (q, D, P5, P6, B3, B4, _, _) in grid
                q6 = -P6
                uP5 = u * P5
                u2q = u2 * q
                for sgn in (1, -1)
                    a = sgn == 1 ? uP5 : -uP5
                    b3s = sgn == 1 ? B3 : -B3
                    r = radius_s2_out(q6, a, u2q)
                    r2 = r * r; r4 = r2 * r2
                    total = total + r4 * ((u2 * D) / 4 + (u * r * b3s) / 4 + (r2 * B4) / 5)
                end
            end
        else
            t = root((h3 * box(rn + side)) / 100)
            for (_, _, _, P6, _, B4, P7, B5) in grid
                q6 = -P6
                tP7 = t * P7
                for sgn in (1, -1)
                    a = sgn == 1 ? tP7 : -tP7
                    b5s = sgn == 1 ? B5 : -B5
                    r = radius_s3(q6, a)
                    r2 = r * r; r6 = r2 * r2 * r2
                    total = total + r6 * (B4 / 5 + (t * r * b5s) / 6)
                end
            end
        end

        integral = total / N
        lo = fld((integral.lo - err) * SCALE64, S)
        hi = cld((integral.hi + err) * SCALE64, S)
        @assert hi == lo + 1
        results[job_idx] = (face_idx, lo, hi)
    end

    for (k, (face_idx, lo, hi)) in enumerate(results)
        @assert [face_idx, lo, hi] == parse.(BigInt, split(table[k])) "Face mismatch at $face_idx"
        println(face_idx, "\t", lo, "\t", hi)
    end
    flush(stdout)
end

if abspath(PROGRAM_FILE) == (@__FILE__)
    main()
end
