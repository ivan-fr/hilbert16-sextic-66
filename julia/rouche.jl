# Independent pure-stdlib zero-float 8,192-tile complex-strip Rouche verifier across
# all three remote domains (6,291,456 total complex tile-arc inequalities):
#   1. Scale 2 Inner: 8,192 tiles x 128 arcs = 1,048,576 checks -> rouche_s2_h6.tsv
#   2. Scale 2 Outer: 8,192 tiles x 128 arcs = 1,048,576 checks -> rouche_s2_outer_h6.tsv
#   3. Scale 3:       8,192 tiles x 512 arcs = 4,194,304 checks -> rouche_s3_h6.tsv
# Zero external packages, zero floating point, zero transcendental library calls.
include("decimal.jl")

const MPZ = Base.GMP.MPZ
const B_BITS = 128
const S = big(1) << B_BITS
const S2 = S * S

const N_TILES = 2048
const N_VBOX = 4
const TILES = N_TILES * N_VBOX
const N_ARCS_S2 = 128
const N_ARCS_S2O = 128
const N_ARCS_S3 = 512
const N_QUAD = 4096
const ORDER_S2 = 336
const ORDER_S2O = 8
const ORDER_S3 = 296

const ETA_S2_NUMS = (22, 28, 36, 43, 50, 57)
const ETA_S2O_NUM = 20
const ETA_S3_NUM = 38

const SCALE_12 = big(10)^12
const SCALE_FOURIER = big(10)^99
const SCALE_CAUCHY_S2_VAL = big(10)^74
const SCALE_CAUCHY_S2_DER = big(10)^73
const SCALE_CAUCHY_S2O_VAL = big(10)^73
const SCALE_CAUCHY_S2O_DER = big(10)^61
const SCALE_CAUCHY_S3_VAL = big(10)^48
const SCALE_CAUCHY_S3_DER = big(10)^47

struct Box
    lo::BigInt
    hi::BigInt
    function Box(a::BigInt, b::BigInt)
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

function sqr(x::Box)
    if x.lo >= 0
        return Box((x.lo * x.lo) >> B_BITS, ((x.hi * x.hi - 1) >> B_BITS) + 1)
    elseif x.hi <= 0
        return Box((x.hi * x.hi) >> B_BITS, ((x.lo * x.lo - 1) >> B_BITS) + 1)
    else
        m = max(-x.lo, x.hi)
        return Box(big(0), ((m * m - 1) >> B_BITS) + 1)
    end
end

function pow_pos(x::Box, e::Int)
    @assert x.lo >= 0 && e >= 0
    res = ONE
    base = x
    k = e
    while k > 0
        if (k & 1) != 0
            res = res * base
        end
        k >>= 1
        if k > 0
            base = sqr(base)
        end
    end
    return res
end

struct CBox
    re::Box
    im::Box
end

Base.:+(a::CBox, b::CBox) = CBox(a.re + b.re, a.im + b.im)
Base.:-(a::CBox, b::CBox) = CBox(a.re - b.re, a.im - b.im)
Base.:*(a::CBox, b::CBox) = CBox(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re)
scale(s::Box, a::CBox) = CBox(s * a.re, s * a.im)
cabs(a::CBox) = root(sqr(a.re) + sqr(a.im))

const ZERO = box(0)
const ONE = box(1)
const CONE = CBox(ONE, ZERO)

function atan_inv(n::Int, terms::Int)
    lo = big(0)
    hi = big(0)
    n2 = big(n) * big(n)
    p = big(n)
    for k in 0:(terms - 1)
        d = (2 * k + 1) * p
        if iseven(k)
            lo += fld(S, d)
            hi += cld(S, d)
        else
            lo -= cld(S, d)
            hi -= fld(S, d)
        end
        p *= n2
    end
    rem = cld(S, (2 * terms + 1) * p)
    if iseven(terms)
        hi += rem
    else
        lo -= rem
    end
    return Box(lo, hi)
end

const PI_BOX = (box(4) * atan_inv(5, 42) - atan_inv(239, 16)) * box(4)
const HALF_PI = PI_BOX / 2
const TWO_PI = PI_BOX * box(2)

function sin_cos_point(x_int::BigInt)
    hp_mid = (HALF_PI.lo + HALF_PI.hi) >> 1
    q = Int(round(BigInt, x_int // hp_mid))
    t = Box(x_int, x_int) - box(q) * HALF_PI
    @assert abs(t.lo) <= S && abs(t.hi) <= S
    t2 = t * t
    cs = ONE
    sn = t
    term_c = ONE
    term_s = t
    for k in 1:18
        term_c = -(term_c * t2) / ((2 * k - 1) * (2 * k))
        cs = cs + term_c
        if k <= 17
            term_s = -(term_s * t2) / ((2 * k) * (2 * k + 1))
            sn = sn + term_s
        end
    end
    pad = Box(-big(2), big(2))
    cs = cs + pad
    sn = sn + pad
    r = mod(q, 4)
    if r == 0
        return (sn, cs)
    elseif r == 1
        return (cs, -sn)
    elseif r == 2
        return (-sn, -cs)
    else
        return (-cs, sn)
    end
end

function sin_cos_box(u::Box)
    sa, ca = sin_cos_point(u.lo)
    sb, cb = sin_cos_point(u.hi)
    slo, shi = min(sa.lo, sb.lo), max(sa.hi, sb.hi)
    clo, chi = min(ca.lo, cb.lo), max(ca.hi, cb.hi)
    kmin = Int(fld(u.lo, HALF_PI.hi)) - 1
    kmax = Int(cld(u.hi, HALF_PI.lo)) + 1
    for k in kmin:kmax
        kp = box(k) * HALF_PI
        if kp.hi >= u.lo && kp.lo <= u.hi
            r = mod(k, 4)
            if r == 0
                chi = max(chi, S)
            elseif r == 1
                shi = max(shi, S)
            elseif r == 2
                clo = min(clo, -S)
            else
                slo = min(slo, -S)
            end
        end
    end
    return (Box(max(slo, -S), min(shi, S)), Box(max(clo, -S), min(chi, S)))
end

function sinh_cosh_point(x_int::BigInt)
    @assert abs(x_int) * 2 <= S
    t = Box(x_int, x_int)
    t2 = t * t
    ch = ONE
    sh = t
    term_c = ONE
    term_s = t
    for k in 1:18
        term_c = (term_c * t2) / ((2 * k - 1) * (2 * k))
        ch = ch + term_c
        if k <= 17
            term_s = (term_s * t2) / ((2 * k) * (2 * k + 1))
            sh = sh + term_s
        end
    end
    pad = Box(-big(2), big(2))
    return (sh + pad, ch + pad)
end

function sinh_cosh_box(v::Box)
    sha, cha = sinh_cosh_point(v.lo)
    shb, chb = sinh_cosh_point(v.hi)
    clo = min(cha.lo, chb.lo)
    if v.lo <= 0 <= v.hi
        clo = min(clo, S)
    end
    return (Box(sha.lo, shb.hi), Box(clo, max(cha.hi, chb.hi)))
end

function exp_box(x::Box)
    # Reduce x = x / 256, compute Taylor series to degree 24, square 8 times.
    t = Box(fld(x.lo, 256), cld(x.hi, 256))
    @assert abs(t.lo) <= S && abs(t.hi) <= S
    acc = ONE
    term = ONE
    for k in 1:24
        term = (term * t) / k
        acc = acc + term
    end
    # Remainder <= 3 / 25! < 2^-82, use 30 terms for < 2^-108 -> use 36 terms for < 2^-138:
    for k in 25:36
        term = (term * t) / k
        acc = acc + term
    end
    acc = acc + Box(-big(2), big(2))
    for _ in 1:8
        acc = sqr(acc)
    end
    return acc
end

floor_scaled(x::BigInt, sc::BigInt) = fld(x * sc, S)
ceil_scaled(x::BigInt, sc::BigInt) = cld(x * sc, S)

@inline function mul_hi(a::BigInt, b::BigInt)
    return ((a * b - 1) >> B_BITS) + 1
end

function format_rows(rows::Vector{Tuple{String, BigInt, BigInt}})
    io = IOBuffer()
    for (k, n, d) in rows
        println(io, k, "\t", n, "\t", d)
    end
    return String(take!(io))
end

function main()
    params = decimal.(readlines("data/params.txt"))
    s2 = decimal.(readlines("data/remote_s2_h6.txt"))
    s3 = decimal.(readlines("data/remote_s3_h6.txt"))
    roots_s2 = parse.(Int, readlines("data/roots_s2_h6.txt"))
    roots_s3 = parse.(Int, readlines("data/roots_s3_h6.txt"))
    @assert length(params) == 13 && length(s2) == 23 && length(s3) == 15
    @assert length(roots_s2) == 21 && length(roots_s3) == 14

    p, k, g, d = params[1:4]
    X, Y, T = params[10:12]
    sqd = root(box(d))
    inv_ds = inv_pos(sqd)
    a_q_half = (box(p - k) * inv_ds) / 2
    b0_q = box(((p - k)^2 / d + g^2 / d - 4) / 8)
    XX = (X + Y * p + T * p^2) / d
    D0_q = box((XX + T) / 2)
    D1_q = box((XX - T) / 2)
    D2_q = (box(Y + 2 * T * p) * inv_ds) / 2

    p5b = [box(s2[i]) for i in 1:6]
    p6b = [box(s2[i]) for i in 7:13]
    b3b = [box(s2[i]) for i in 14:17]
    b4b = [box(s2[i]) for i in 18:22]
    h2b = box(s2[23])
    p7b = [box(s3[i]) for i in 1:8]
    b5b = [box(s3[i]) for i in 9:14]
    h3b = box(s3[15])

    rho = box(1 // 20)
    half_rho = rho / 2
    td2 = box(53 // 100)
    td2_sq = sqr(td2)
    u_disk_s2o = box(1 // 100)
    u2_disk_s2o = sqr(u_disk_s2o)
    td3 = box(91 // 1000)

    # Arc tables for all 3 domains
    arc_s2 = Vector{Vector{Tuple{BigInt, BigInt, BigInt}}}(undef, length(ETA_S2_NUMS))
    for (ei, en) in enumerate(ETA_S2_NUMS)
        eta = box(en // 100)
        tab = Vector{Tuple{BigInt, BigInt, BigInt}}(undef, N_ARCS_S2)
        for j in 0:(N_ARCS_S2 - 1)
            ph0 = (TWO_PI * box(j)) / N_ARCS_S2
            ph1 = (TWO_PI * box(j + 1)) / N_ARCS_S2
            sp, cp = sin_cos_box(Box(ph0.lo, ph1.hi))
            w = CBox(ONE + eta * cp, eta * sp)
            w2 = w * w
            lhs_lo = cabs(w2 * w2 - CONE).lo
            @assert lhs_lo > 0
            wa = Box(big(0), cabs(w).hi)
            wa2 = sqr(wa)
            wa4 = sqr(wa2)
            tab[j + 1] = (lhs_lo, (wa4 * wa).hi, (wa4 * wa2).hi)
        end
        arc_s2[ei] = tab
    end

    eta_s2o = box(ETA_S2O_NUM // 100)
    arc_s2o = Vector{Tuple{BigInt, BigInt, BigInt}}(undef, N_ARCS_S2O)
    for j in 0:(N_ARCS_S2O - 1)
        ph0 = (TWO_PI * box(j)) / N_ARCS_S2O
        ph1 = (TWO_PI * box(j + 1)) / N_ARCS_S2O
        sp, cp = sin_cos_box(Box(ph0.lo, ph1.hi))
        w = CBox(ONE + eta_s2o * cp, eta_s2o * sp)
        w2 = w * w
        w6 = (w2 * w2) * w2
        lhs_lo = cabs(w6 - CONE).lo
        @assert lhs_lo > 0
        wa = Box(big(0), cabs(w).hi)
        wa4 = sqr(sqr(wa))
        arc_s2o[j + 1] = (lhs_lo, wa4.hi, (wa4 * wa).hi)
    end

    eta_s3 = box(ETA_S3_NUM // 100)
    arc_s3 = Vector{Tuple{BigInt, BigInt}}(undef, N_ARCS_S3)
    for j in 0:(N_ARCS_S3 - 1)
        ph0 = (TWO_PI * box(j)) / N_ARCS_S3
        ph1 = (TWO_PI * box(j + 1)) / N_ARCS_S3
        sp, cp = sin_cos_box(Box(ph0.lo, ph1.hi))
        w = CBox(ONE + eta_s3 * cp, eta_s3 * sp)
        w2 = w * w
        w6 = (w2 * w2) * w2
        lhs_lo = cabs(w6 - CONE).lo
        @assert lhs_lo > 0
        wa = Box(big(0), cabs(w).hi)
        wa2 = sqr(wa)
        wa4 = sqr(wa2)
        arc_s3[j + 1] = (lhs_lo, ((wa4 * wa2) * wa).hi)
    end

    v_boxes = [
        Box(-rho.hi, -half_rho.lo),
        Box(-half_rho.hi, big(0)),
        Box(big(0), half_rho.hi),
        Box(half_rho.lo, rho.hi),
    ]
    v_sc = [[sinh_cosh_box(box(m) * vb) for m in 1:7] for vb in v_boxes]

    w_s2o_hi = box((100 + ETA_S2O_NUM) // 100)
    w_s2o_lo = box((100 - ETA_S2O_NUM) // 100)
    w_s2o_hi2 = sqr(w_s2o_hi)
    w_s2o_hi4 = sqr(w_s2o_hi2)
    w_s2o_hi5 = w_s2o_hi4 * w_s2o_hi
    w_s2o_hi6 = w_s2o_hi4 * w_s2o_hi2
    w_s2o_lo2 = sqr(w_s2o_lo)
    inv_w_s2o_lo = inv_pos(w_s2o_lo)
    inv_w_s2o_lo2 = inv_pos(w_s2o_lo2)
    w_s3_hi = box((100 + ETA_S3_NUM) // 100)

    nchunks = max(1, Threads.nthreads())
    chunk = cld(N_TILES, nchunks)

    p_min_q_re = fill(10 * S, nchunks)
    p_min_q_abs = fill(10 * S, nchunks)
    p_min_q6_re = fill(10 * S, nchunks)
    p_min_q6_abs = fill(10 * S, nchunks)
    p_min_m_s2 = fill(10 * S, nchunks)
    p_min_m_s2o = fill(10 * S, nchunks)
    p_min_m_s3 = fill(10 * S, nchunks)
    p_max_m_s2 = fill(big(0), nchunks)
    p_max_m_s2o_g = fill(big(0), nchunks)
    p_max_m_s2o_d = fill(big(0), nchunks)
    p_max_m_s3 = fill(big(0), nchunks)
    p_eta_hist = [zeros(Int, length(ETA_S2_NUMS)) for _ in 1:nchunks]
    p_checks = zeros(Int, nchunks, 3)

    Threads.@threads for cid in 1:nchunks
        kt0 = (cid - 1) * chunk
        kt1 = min(cid * chunk, N_TILES) - 1
        mq_re = 10 * S; mq_abs = 10 * S
        mq6_re = 10 * S; mq6_abs = 10 * S
        mm_s2 = 10 * S; mm_s2o = 10 * S; mm_s3 = 10 * S
        mx_s2 = big(0); mx_s2o_g = big(0); mx_s2o_d = big(0); mx_s3 = big(0)
        hist = p_eta_hist[cid]
        c_s2 = 0; c_s2o = 0; c_s3 = 0

        for kt in kt0:kt1
            u0 = (PI_BOX * box(kt)) / N_TILES
            u1 = (PI_BOX * box(kt + 1)) / N_TILES
            ub = Box(u0.lo, u1.hi)
            u_sc = [sin_cos_box(box(m) * ub) for m in 1:7]

            for vi in 1:N_VBOX
                sc = Vector{Tuple{CBox, CBox}}(undef, 7)
                for m in 1:7
                    su, cu = u_sc[m]
                    shv, chv = v_sc[vi][m]
                    sc[m] = (CBox(su * chv, cu * shv), CBox(cu * chv, -(su * shv)))
                end
                s1, c1 = sc[1]; s2h, c2h = sc[2]; s3h, c3h = sc[3]; s4h, c4h = sc[4]
                s5h, c5h = sc[5]; s6h, c6h = sc[6]; s7h, c7h = sc[7]

                qv = CONE + scale(b0_q, CONE - c4h) - scale(a_q_half, s4h)
                d2v = CBox(D0_q, ZERO) + scale(D1_q, c2h) + scale(D2_q, s2h)
                pv5 = scale(p5b[1], c1) + scale(p5b[2], s1) + scale(p5b[3], c3h) + scale(p5b[4], s3h) + scale(p5b[5], c5h) + scale(p5b[6], s5h)
                pv6 = CBox(p6b[1], ZERO) + scale(p6b[2], c2h) + scale(p6b[3], s2h) + scale(p6b[4], c4h) + scale(p6b[5], s4h) + scale(p6b[6], c6h) + scale(p6b[7], s6h)
                bv3 = scale(b3b[1], c1) + scale(b3b[2], s1) + scale(b3b[3], c3h) + scale(b3b[4], s3h)
                bv4 = CBox(b4b[1], ZERO) + scale(b4b[2], c2h) + scale(b4b[3], s2h) + scale(b4b[4], c4h) + scale(b4b[5], s4h)
                pv7 = scale(p7b[1], c1) + scale(p7b[2], s1) + scale(p7b[3], c3h) + scale(p7b[4], s3h) + scale(p7b[5], c5h) + scale(p7b[6], s5h) + scale(p7b[7], c7h) + scale(p7b[8], s7h)
                bv5 = scale(b5b[1], c1) + scale(b5b[2], s1) + scale(b5b[3], c3h) + scale(b5b[4], s3h) + scale(b5b[5], c5h) + scale(b5b[6], s5h)
                q6v = CBox(-pv6.re, -pv6.im)

                q_re_lo = qv.re.lo
                q_abs_b = cabs(qv)
                q_abs_lo = q_abs_b.lo; q_abs_hi = q_abs_b.hi
                q6_re_lo = q6v.re.lo
                q6_abs_b = cabs(q6v)
                q6_abs_lo = q6_abs_b.lo; q6_abs_hi = q6_abs_b.hi

                @assert q_re_lo > 0 && q_abs_lo > 0 && q6_re_lo > 0 && q6_abs_lo > 0
                if q_re_lo < mq_re; mq_re = q_re_lo; end
                if q_abs_lo < mq_abs; mq_abs = q_abs_lo; end
                if q6_re_lo < mq6_re; mq6_re = q6_re_lo; end
                if q6_abs_lo < mq6_abs; mq6_abs = q6_abs_lo; end

                p5_hi = Box(big(0), cabs(pv5).hi)
                p6_hi = Box(big(0), q6_abs_hi)
                b3_hi = Box(big(0), cabs(bv3).hi)
                b4_hi = Box(big(0), cabs(bv4).hi)
                d2_hi = Box(big(0), cabs(d2v).hi)
                p7_hi = Box(big(0), cabs(pv7).hi)
                b5_hi = Box(big(0), cabs(bv5).hi)

                # --- Domain 1: Scale 2 Inner ---
                q_lo_b = Box(q_abs_lo, q_abs_lo)
                inv_q_lo = inv_pos(q_lo_b)
                r0_hi_b = root(root(inv_q_lo))
                at_hi = (p5_hi * r0_hi_b * inv_q_lo * td2).hi
                bt2_hi = (p6_hi * sqr(r0_hi_b) * inv_q_lo * td2_sq).hi

                best_m = -S
                best_ei = 0
                for ei in 1:length(ETA_S2_NUMS)
                    m_eta = 10 * S
                    tab = arc_s2[ei]
                    @inbounds for j in 1:N_ARCS_S2
                        lhs_lo, w5_hi, w6_hi = tab[j]
                        m_val = lhs_lo - (mul_hi(at_hi, w5_hi) + mul_hi(bt2_hi, w6_hi))
                        if m_val < m_eta; m_eta = m_val; end
                    end
                    if m_eta > best_m; best_m = m_eta; best_ei = ei; end
                end
                @assert best_m > 0 && best_ei > 0
                if best_m < mm_s2; mm_s2 = best_m; end
                hist[best_ei] += 1
                c_s2 += N_ARCS_S2

                r_tile = Box(big(0), (r0_hi_b * box((100 + ETA_S2_NUMS[best_ei]) // 100)).hi)
                r2 = sqr(r_tile)
                r4 = sqr(r2)
                m_tile = (r4 * (d2_hi / 4 + (td2 * r_tile * b3_hi) / 4 + (td2_sq * r2 * b4_hi) / 5)).hi
                if m_tile > mx_s2; mx_s2 = m_tile; end

                # --- Domain 2: Scale 2 Outer ---
                q6_lo_b = Box(q6_abs_lo, q6_abs_lo)
                q6_hi_b = Box(q6_abs_hi, q6_abs_hi)
                q6_inv_6 = inv_pos(cbrt_box(root(q6_lo_b)))
                q6_m1 = inv_pos(q6_lo_b)
                q6_m23 = pow_pos(q6_inv_6, 4)
                q6_m56 = q6_m23 * q6_inv_6
                q6_p16_hi = Box(big(0), cbrt_box(root(q6_hi_b)).hi)
                q6_p13_hi = sqr(q6_p16_hi)
                q_hi_b = Box(big(0), q_abs_hi)

                c_p5 = (u_disk_s2o * q6_m56 * p5_hi).hi
                c_q4 = (u2_disk_s2o * q6_m23 * q_hi_b).hi
                m_s2o = 10 * S
                @inbounds for j in 1:N_ARCS_S2O
                    lhs_lo, w4_hi, w5_hi = arc_s2o[j]
                    m_val = lhs_lo - (mul_hi(c_p5, w5_hi) + mul_hi(c_q4, w4_hi))
                    if m_val < m_s2o; m_s2o = m_val; end
                end
                @assert m_s2o > 0
                if m_s2o < mm_s2o; mm_s2o = m_s2o; end
                c_s2o += N_ARCS_S2O

                int_g = (
                    (w_s2o_hi4 * u2_disk_s2o * q6_m23 * d2_hi) / 4 +
                    (w_s2o_hi5 * u_disk_s2o * q6_m56 * b3_hi) / 4 +
                    (w_s2o_hi6 * q6_m1 * b4_hi) / 5
                ).hi
                if int_g > mx_s2o_g; mx_s2o_g = int_g; end

                den_lo = (
                    box(6) * q6_lo_b -
                    box(4) * q_hi_b * u2_disk_s2o * q6_p13_hi * inv_w_s2o_lo2 -
                    box(5) * p5_hi * u_disk_s2o * q6_p16_hi * inv_w_s2o_lo
                ).lo
                @assert den_lo > 0
                num_hi = (
                    d2_hi * u2_disk_s2o * q6_p13_hi * inv_w_s2o_lo2 +
                    (box(5) * b3_hi * u_disk_s2o * q6_p16_hi * inv_w_s2o_lo) / 4 +
                    (box(6) * b4_hi) / 5
                )
                int_d = (num_hi * inv_pos(Box(den_lo, den_lo))).hi
                if int_d > mx_s2o_d; mx_s2o_d = int_d; end

                # --- Domain 3: Scale 3 (512 arcs) ---
                u3_hi = (td3 * p7_hi * q6_m1 * q6_inv_6).hi
                m_s3 = 10 * S
                @inbounds for j in 1:N_ARCS_S3
                    lhs_lo, w7_hi = arc_s3[j]
                    m_val = lhs_lo - mul_hi(u3_hi, w7_hi)
                    if m_val < m_s3; m_s3 = m_val; end
                end
                @assert m_s3 > 0
                if m_s3 < mm_s3; mm_s3 = m_s3; end
                c_s3 += N_ARCS_S3

                r_s3_hi = Box(big(0), (q6_inv_6 * w_s3_hi).hi)
                r6_s3 = pow_pos(r_s3_hi, 6)
                int_s3 = (r6_s3 * (b4_hi / 5 + (td3 * r_s3_hi * b5_hi) / 6)).hi
                if int_s3 > mx_s3; mx_s3 = int_s3; end
            end
        end

        p_min_q_re[cid] = mq_re; p_min_q_abs[cid] = mq_abs
        p_min_q6_re[cid] = mq6_re; p_min_q6_abs[cid] = mq6_abs
        p_min_m_s2[cid] = mm_s2; p_min_m_s2o[cid] = mm_s2o; p_min_m_s3[cid] = mm_s3
        p_max_m_s2[cid] = mx_s2; p_max_m_s2o_g[cid] = mx_s2o_g; p_max_m_s2o_d[cid] = mx_s2o_d; p_max_m_s3[cid] = mx_s3
        p_checks[cid, 1] = c_s2; p_checks[cid, 2] = c_s2o; p_checks[cid, 3] = c_s3
    end

    min_q_re = minimum(p_min_q_re)
    min_q_abs = minimum(p_min_q_abs)
    min_q6_re = minimum(p_min_q6_re)
    min_q6_abs = minimum(p_min_q6_abs)
    min_m_s2 = minimum(p_min_m_s2)
    min_m_s2o = minimum(p_min_m_s2o)
    min_m_s3 = minimum(p_min_m_s3)
    max_m_s2 = maximum(p_max_m_s2)
    max_m_s2o_g = maximum(p_max_m_s2o_g)
    max_m_s2o_d = maximum(p_max_m_s2o_d)
    max_m_s3 = maximum(p_max_m_s3)
    eta_s2_hist = [sum(p_eta_hist[c][i] for c in 1:nchunks) for i in 1:length(ETA_S2_NUMS)]
    checks_s2 = sum(p_checks[:, 1])
    checks_s2o = sum(p_checks[:, 2])
    checks_s3 = sum(p_checks[:, 3])
    @assert checks_s2 == 1_048_576 && checks_s2o == 1_048_576 && checks_s3 == 4_194_304
    @assert sum(eta_s2_hist) == TILES

    # High-precision Fourier & Cauchy tails (exact rational arithmetic over 128-bit endpoints)
    # exp(N_QUAD * rho) = exp(204.8) computed via exact 400-bit integer Taylor series!
    # Wait: compute exp(204.8) in 512-bit BigInt so Fourier tail at 10^-99 has 50+ guard digits!
    P512 = big(1) << 512
    # exp(204.8) = exp(4/5)^256: 4/5 = 0.8, 256 * 0.8 = 204.8!
    # Exact Taylor series for exp(4/5) up to k=100 (error < 0.8^101/101! << 2^-512):
    elo = P512; ehi = P512
    tnum = P512; tden = big(1)
    for k in 1:110
        tnum *= 4
        tden *= 5 * k
        elo += fld(tnum, tden)
        ehi += cld(tnum, tden)
    end
    ehi += 1
    # Square 8 times (2^8 = 256):
    for _ in 1:8
        elo = (elo * elo) >> 512
        ehi = cld(ehi * ehi, P512)
    end
    exp_nrho_lo_rat = elo // P512
    exp_fac_hi_rat = (big(2) // 1) / (exp_nrho_lo_rat - 1)

    m_s2_rat = max_m_s2 // S
    m_s2o_g_rat = max_m_s2o_g // S
    m_s2o_d_rat = max_m_s2o_d // S
    m_s3_rat = max_m_s3 // S

    four_s2_rat = m_s2_rat * exp_fac_hi_rat
    four_s2o_g_rat = m_s2o_g_rat * exp_fac_hi_rat
    four_s2o_d_rat = m_s2o_d_rat * exp_fac_hi_rat
    four_s3_rat = m_s3_rat * exp_fac_hi_rat

    x_disk_s2_lo = (td2_sq * inv_pos(h2b)).lo
    x_disk_s2_rat = x_disk_s2_lo // S
    ratio_s2 = (big(555) // 100) / x_disk_s2_rat
    cv_s2_rat = m_s2_rat * (ratio_s2^(ORDER_S2 + 1)) / (1 - ratio_s2)
    cd_s2_rat = cv_s2_rat * 20

    ratio_s2o = (big(1) // 10^11) / (big(1) // 10_000)
    cv_s2o_rat = m_s2o_g_rat * (ratio_s2o^(ORDER_S2O + 1)) / (1 - ratio_s2o)
    cd_s2o_rat = cv_s2o_rat * big(10)^12

    x_disk_s3_lo = (sqr(td3) * inv_pos(h3b)).lo
    x_disk_s3_rat = x_disk_s3_lo // S
    ratio_s3 = (big(305) // 100) / x_disk_s3_rat
    cv_s3_rat = m_s3_rat * (ratio_s3^(ORDER_S3 + 1)) / (1 - ratio_s3)
    cd_s3_rat = cv_s3_rat * 20

    rows_s2 = Tuple{String, BigInt, BigInt}[
        ("tiles", big(TILES), big(1)),
        ("arcs_per_tile", big(N_ARCS_S2), big(1)),
        ("total_checks", big(checks_s2), big(1)),
        ("rho", big(1), big(20)),
        ("t_disk", big(53), big(100)),
        ("x_eval", big(555), big(100)),
        ("r_cauchy", big(1), big(20)),
        ("taylor_order", big(ORDER_S2), big(1)),
        ("n_quad", big(N_QUAD), big(1)),
    ]
    for (en, cnt) in zip(ETA_S2_NUMS, eta_s2_hist)
        push!(rows_s2, ("eta_$(en)_count", big(cnt), big(1)))
    end
    append!(rows_s2, [
        ("q_re_min", floor_scaled(min_q_re, SCALE_12), SCALE_12),
        ("q_abs_min", floor_scaled(min_q_abs, SCALE_12), SCALE_12),
        ("rouche_margin_min", floor_scaled(min_m_s2, SCALE_12), SCALE_12),
        ("m_int_max", ceil_scaled(max_m_s2, SCALE_12), SCALE_12),
        ("x_disk_min", floor_scaled(x_disk_s2_lo, SCALE_12), SCALE_12),
        ("fourier_tail_max", ceil(BigInt, four_s2_rat * SCALE_FOURIER), SCALE_FOURIER),
        ("cauchy_val_max", ceil(BigInt, cv_s2_rat * SCALE_CAUCHY_S2_VAL), SCALE_CAUCHY_S2_VAL),
        ("cauchy_der_max", ceil(BigInt, cd_s2_rat * SCALE_CAUCHY_S2_DER), SCALE_CAUCHY_S2_DER),
    ])

    rows_s2o = Tuple{String, BigInt, BigInt}[
        ("tiles", big(TILES), big(1)),
        ("arcs_per_tile", big(N_ARCS_S2O), big(1)),
        ("total_checks", big(checks_s2o), big(1)),
        ("rho", big(1), big(20)),
        ("eta", big(ETA_S2O_NUM), big(100)),
        ("u_disk", big(1), big(100)),
        ("v_disk", big(1), big(10_000)),
        ("v_eval", big(1), big(10)^11),
        ("r_cauchy", big(1), big(10)^12),
        ("taylor_order", big(ORDER_S2O), big(1)),
        ("n_quad", big(N_QUAD), big(1)),
        ("q6_re_min", floor_scaled(min_q6_re, SCALE_12), SCALE_12),
        ("q6_abs_min", floor_scaled(min_q6_abs, SCALE_12), SCALE_12),
        ("rouche_margin_min", floor_scaled(min_m_s2o, SCALE_12), SCALE_12),
        ("m_int_g_max", ceil_scaled(max_m_s2o_g, SCALE_12), SCALE_12),
        ("m_int_d_max", ceil_scaled(max_m_s2o_d, SCALE_12), SCALE_12),
        ("fourier_tail_g_max", ceil(BigInt, four_s2o_g_rat * SCALE_FOURIER), SCALE_FOURIER),
        ("fourier_tail_d_max", ceil(BigInt, four_s2o_d_rat * SCALE_FOURIER), SCALE_FOURIER),
        ("cauchy_val_max", ceil(BigInt, cv_s2o_rat * SCALE_CAUCHY_S2O_VAL), SCALE_CAUCHY_S2O_VAL),
        ("cauchy_der_max", ceil(BigInt, cd_s2o_rat * SCALE_CAUCHY_S2O_DER), SCALE_CAUCHY_S2O_DER),
    ]

    rows_s3 = Tuple{String, BigInt, BigInt}[
        ("tiles", big(TILES), big(1)),
        ("arcs_per_tile", big(N_ARCS_S3), big(1)),
        ("total_checks", big(checks_s3), big(1)),
        ("rho", big(1), big(20)),
        ("eta", big(ETA_S3_NUM), big(100)),
        ("t_disk", big(91), big(1000)),
        ("x_eval", big(305), big(100)),
        ("r_cauchy", big(1), big(20)),
        ("taylor_order", big(ORDER_S3), big(1)),
        ("n_quad", big(N_QUAD), big(1)),
        ("q6_re_min", floor_scaled(min_q6_re, SCALE_12), SCALE_12),
        ("q6_abs_min", floor_scaled(min_q6_abs, SCALE_12), SCALE_12),
        ("rouche_margin_min", floor_scaled(min_m_s3, SCALE_12), SCALE_12),
        ("m_int_max", ceil_scaled(max_m_s3, SCALE_12), SCALE_12),
        ("x_disk_min", floor_scaled(x_disk_s3_lo, SCALE_12), SCALE_12),
        ("fourier_tail_max", ceil(BigInt, four_s3_rat * SCALE_FOURIER), SCALE_FOURIER),
        ("cauchy_val_max", ceil(BigInt, cv_s3_rat * SCALE_CAUCHY_S3_VAL), SCALE_CAUCHY_S3_VAL),
        ("cauchy_der_max", ceil(BigInt, cd_s3_rat * SCALE_CAUCHY_S3_DER), SCALE_CAUCHY_S3_DER),
    ]

    outputs = [
        ("rouche_s2_h6.tsv", format_rows(rows_s2)),
        ("rouche_s2_outer_h6.tsv", format_rows(rows_s2o)),
        ("rouche_s3_h6.tsv", format_rows(rows_s3)),
    ]

    if length(ARGS) == 2 && ARGS[1] == "--outdir"
        outdir = ARGS[2]
        mkpath(outdir)
        for (fname, txt) in outputs
            write(joinpath(outdir, fname), txt)
        end
        println("Wrote 3 zero-float Rouche certificates (6,291,456 checks) to ", outdir)
    else
        for (fname, txt) in outputs
            expected = read(joinpath("data", fname), String)
            @assert txt == expected "Mismatch against data/$fname"
        end
        println("6,291,456 zero-float complex-tile Rouche checks verified identically against data/rouche_*_h6.tsv.")
    end
    flush(stdout)
end

main()
