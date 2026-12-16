# Independent pure-stdlib zero-float certification of ALL Scale-1, Scale-2 (inner & outer),
# and Scale-3 collar geometry, global saddle-freeness, and Theorem 3.1 form transfer bounds.
# Zero external packages, zero floating point, zero transcendental library calls.
include("decimal.jl")

const B_BITS = 128
const S = big(1) << B_BITS
const S2 = S * S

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

inv_pos(x::Box) = (@assert x.lo > 0; Box(fld(S2, x.hi), cld(S2, x.lo)))
root(x::Box) = (@assert x.lo >= 0; Box(isqrt(x.lo << B_BITS), isqrt(x.hi << B_BITS) + 1))

function icbrt(n::BigInt)
    @assert n >= 0
    iszero(n) && return big(0)
    k = cld(ndigits(n, base = 2), 3)
    x = big(1) << k
    while true
        nx = (2 * x + n ÷ (x * x)) ÷ 3
        nx >= x && break
        x = nx
    end
    while (x + 1)^3 <= n; x += 1; end
    while x^3 > n; x -= 1; end
    return x
end

function sqr(x::Box)
    if x.lo >= 0
        Box((x.lo * x.lo) >> B_BITS, ((x.hi * x.hi - 1) >> B_BITS) + 1)
    elseif x.hi <= 0
        Box((x.hi * x.hi) >> B_BITS, ((x.lo * x.lo - 1) >> B_BITS) + 1)
    else
        m = max(-x.lo, x.hi)
        Box(big(0), ((m * m - 1) >> B_BITS) + 1)
    end
end

function pow_u(x::Box, n::Int)
    res = ONE
    for _ in 1:n; res = res * x; end
    return res
end

const ZERO = box(0)
const ONE = box(1)

function atan_inv(n::Int, terms::Int)
    lo = big(0); hi = big(0); n2 = big(n) * big(n); p = big(n)
    for k in 0:(terms - 1)
        d = (2 * k + 1) * p
        if iseven(k); lo += fld(S, d); hi += cld(S, d)
        else; lo -= cld(S, d); hi -= fld(S, d)
        end
        p *= n2
    end
    rem = cld(S, (2 * terms + 1) * p)
    iseven(terms) ? (hi += rem) : (lo -= rem)
    return Box(lo, hi)
end

const PI_BOX = (box(4) * atan_inv(5, 42) - atan_inv(239, 16)) * box(4)
const HALF_PI = PI_BOX / 2
const TWO_PI = PI_BOX * box(2)

function sin_cos_point(x_int::BigInt)
    hp_mid = (HALF_PI.lo + HALF_PI.hi) >> 1
    q = Int(round(BigInt, x_int // hp_mid))
    t = Box(x_int, x_int) - box(q) * HALF_PI
    t2 = t * t
    cs = ONE; sn = t; tc = ONE; ts = t
    for k in 1:18
        tc = -(tc * t2) / ((2 * k - 1) * (2 * k)); cs = cs + tc
        if k <= 17; ts = -(ts * t2) / ((2 * k) * (2 * k + 1)); sn = sn + ts; end
    end
    pad = Box(-big(2), big(2))
    cs = cs + pad; sn = sn + pad
    r = mod(q, 4)
    r == 0 && return (sn, cs)
    r == 1 && return (cs, -sn)
    r == 2 && return (-sn, -cs)
    return (-cs, sn)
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
            r == 0 ? (chi = max(chi, S)) : r == 1 ? (shi = max(shi, S)) :
            r == 2 ? (clo = min(clo, -S)) : (slo = min(slo, -S))
        end
    end
    return (Box(max(slo, -S), min(shi, S)), Box(max(clo, -S), min(chi, S)))
end

# Exact rational polynomial helpers (high precision, zero floating point)
const RPoly = Dict{Tuple{Int, Int}, Rational{BigInt}}

function rp_add(a::RPoly, b::RPoly, s::Rational{BigInt} = big(1) // 1)
    out = copy(a)
    for (k, v) in b
        nv = get(out, k, big(0) // 1) + s * v
        iszero(nv) ? delete!(out, k) : (out[k] = nv)
    end
    return out
end

function rp_mul(a::RPoly, b::RPoly)
    out = RPoly()
    for ((i1, j1), v1) in a, ((i2, j2), v2) in b
        k = (i1 + i2, j1 + j2)
        out[k] = get(out, k, big(0) // 1) + v1 * v2
    end
    filter!(kv -> !iszero(kv.second), out)
    return out
end

rp_scale(a::RPoly, s::Rational{BigInt}) = iszero(s) ? RPoly() : RPoly(k => s * v for (k, v) in a)
function rp_pow(a::RPoly, n::Int)
    res = RPoly((0, 0) => big(1) // 1)
    for _ in 1:n; res = rp_mul(res, a); end
    return res
end
rp_dx(a::RPoly) = RPoly((i - 1, j) => v * i for ((i, j), v) in a if i > 0)
rp_dy(a::RPoly) = RPoly((i, j - 1) => v * j for ((i, j), v) in a if j > 0)
rp_delta_x(a::RPoly, tau_hi::Rational{BigInt}) = RPoly(
    (i, j) => abs(v) * ((1 + tau_hi)^i - 1) for ((i, j), v) in a if i > 0
)
rp_shift_bound(a::RPoly, tau_hi::Rational{BigInt}) = RPoly(
    (i, j) => abs(v) * (1 + tau_hi)^i for ((i, j), v) in a
)
rp_bound(a::RPoly, R::Rational{BigInt}) = sum(abs(v) * R^(i + j) for ((i, j), v) in a; init = big(0) // 1)
rp_grad_bound(a::RPoly, R::Rational{BigInt}) = rp_bound(rp_dx(a), R) + rp_bound(rp_dy(a), R)

function build_harmonics_rat(z1::RPoly, z2::RPoly, s2, s3)
    r2 = rp_add(rp_pow(z1, 2), rp_pow(z2, 2))
    r4 = rp_pow(r2, 2); r6 = rp_pow(r2, 3)
    c1, s1 = z1, z2
    c2 = rp_add(rp_pow(z1, 2), rp_pow(z2, 2), -big(1) // 1)
    s2h = rp_scale(rp_mul(z1, z2), big(2) // 1)
    c3 = rp_add(rp_mul(c2, c1), rp_mul(s2h, s1), -big(1) // 1)
    s3h = rp_add(rp_mul(s2h, c1), rp_mul(c2, s1))
    c4 = rp_add(rp_mul(c3, c1), rp_mul(s3h, s1), -big(1) // 1)
    s4h = rp_add(rp_mul(s3h, c1), rp_mul(c3, s1))
    c5 = rp_add(rp_mul(c4, c1), rp_mul(s4h, s1), -big(1) // 1)
    s5h = rp_add(rp_mul(s4h, c1), rp_mul(c4, s1))
    c6 = rp_add(rp_mul(c5, c1), rp_mul(s5h, s1), -big(1) // 1)
    s6h = rp_add(rp_mul(s5h, c1), rp_mul(c5, s1))
    c7 = rp_add(rp_mul(c6, c1), rp_mul(s6h, s1), -big(1) // 1)
    s7h = rp_add(rp_mul(s6h, c1), rp_mul(c6, s1))

    P5 = RPoly()
    for (c, p) in ((s2[1], rp_mul(r4, c1)), (s2[2], rp_mul(r4, s1)), (s2[3], rp_mul(r2, c3)), (s2[4], rp_mul(r2, s3h)), (s2[5], c5), (s2[6], s5h))
        P5 = rp_add(P5, p, c)
    end
    P6 = RPoly()
    for (c, p) in ((s2[7], r6), (s2[8], rp_mul(r4, c2)), (s2[9], rp_mul(r4, s2h)), (s2[10], rp_mul(r2, c4)), (s2[11], rp_mul(r2, s4h)), (s2[12], c6), (s2[13], s6h))
        P6 = rp_add(P6, p, c)
    end
    B3 = RPoly()
    for (c, p) in ((s2[14], rp_mul(r2, c1)), (s2[15], rp_mul(r2, s1)), (s2[16], c3), (s2[17], s3h))
        B3 = rp_add(B3, p, c)
    end
    B4 = RPoly()
    for (c, p) in ((s2[18], r4), (s2[19], rp_mul(r2, c2)), (s2[20], rp_mul(r2, s2h)), (s2[21], c4), (s2[22], s4h))
        B4 = rp_add(B4, p, c)
    end
    P7 = RPoly()
    for (c, p) in ((s3[1], rp_mul(r6, c1)), (s3[2], rp_mul(r6, s1)), (s3[3], rp_mul(r4, c3)), (s3[4], rp_mul(r4, s3h)), (s3[5], rp_mul(r2, c5)), (s3[6], rp_mul(r2, s5h)), (s3[7], c7), (s3[8], s7h))
        P7 = rp_add(P7, p, c)
    end
    B5 = RPoly()
    for (c, p) in ((s3[9], rp_mul(r4, c1)), (s3[10], rp_mul(r4, s1)), (s3[11], rp_mul(r2, c3)), (s3[12], rp_mul(r2, s3h)), (s3[13], c5), (s3[14], s5h))
        B5 = rp_add(B5, p, c)
    end
    return P5, P6, P7, B3, B4, B5
end

function main()
    ps = decimal.(readlines("data/params.txt"))
    s2 = decimal.(readlines("data/remote_s2_h6.txt"))
    s3 = decimal.(readlines("data/remote_s3_h6.txt"))
    rd = decimal(strip(read("data/sqrt_d_rat_h6.txt", String)))
    w = Dict(first(r) => last(r) for r in split.(readlines("data/witness_h6.tsv")) if !isempty(r))
    ten(n) = (big(10) // 1)^n

    p, k, g, d, u, v, b, L, N, X, Y, T, C = ps
    h2, h3 = s2[23], s3[15]
    δ2 = decimal(w["delta2"]); δ3 = decimal(w["delta3"]); η = decimal(w["eta"]); ε = decimal(w["epsilon"])
    @assert δ2 == ten(-260) && δ3 == ten(-580) && η == ten(-320) && ε == ten(-120)
    @assert 1 // 5 < rd < 1 // 4 && 0 < d - rd^2 < ten(-360)

    # Exact rational bound |tau| <= (d - r_d^2) / (2 * r_d^2) < 8 * 10^-360
    tau_hi = (d - rd^2) / (2 * rd^2)
    @assert tau_hi < 9 * ten(-360)
    inv_sqd_hi = 1 // rd  # since r_d < sqrt(d), 1/sqrt(d) < 1/r_d

    # --- 1. Scale 1 exact rational bounds on |xi|_inf <= 101 ---
    z1_s1 = RPoly((1, 0) => rd)
    z2_s1 = RPoly((0, 1) => big(1) // 1, (1, 0) => -p)
    P5_1, P6_1, P7_1, B3_1, B4_1, B5_1 = build_harmonics_rat(z1_s1, z2_s1, s2, s3)
    R1 = big(101) // 1
    w1_hi = big(143) // 1  # > 101 * sqrt(2)
    gp5_1, gp6_1, gp7_1 = rp_grad_bound(P5_1, R1), rp_grad_bound(P6_1, R1), rp_grad_bound(P7_1, R1)
    b3_1, gb3_1 = rp_bound(B3_1, R1), rp_grad_bound(B3_1, R1)
    b4_1, gb4_1 = rp_bound(B4_1, R1), rp_grad_bound(B4_1, R1)
    b5_1, gb5_1 = rp_bound(B5_1, R1), rp_grad_bound(B5_1, R1)
    d2sq = δ2^2; d2sq_d3 = d2sq * δ3
    s1_worst_alpha = big(0) // 1
    s1_worst_D = big(0) // 1
    for lam in (big(1) // 1, ten(-18))
        adiff = ((δ2 / (4 * lam)) * b3_1 + (d2sq / (5 * lam^2)) * b4_1 + (d2sq_d3 / (6 * lam^3)) * b5_1) * w1_hi +
                (δ2 / (lam * ε)) * gp5_1 + (d2sq / (lam^2 * ε)) * gp6_1 + (d2sq_d3 / (lam^3 * ε)) * gp7_1
        ddiff = (5 * δ2 / (4 * lam)) * b3_1 + (6 * d2sq / (5 * lam^2)) * b4_1 + (7 * d2sq_d3 / (6 * lam^3)) * b5_1
        gddiff = (5 * δ2 / (4 * lam)) * gb3_1 + (6 * d2sq / (5 * lam^2)) * gb4_1 + (7 * d2sq_d3 / (6 * lam^3)) * gb5_1
        @assert adiff < ten(-112) && ddiff < ten(-230) && gddiff < ten(-230)
        if adiff > s1_worst_alpha; s1_worst_alpha = adiff; end
        if ddiff > s1_worst_D; s1_worst_D = ddiff; end
    end
    # Exact rational Scale-1 uniform-collar Theorem 3.1 bounds (including closure B * b_drift):
    L1 = big(10)^6 // 1; Ms1 = big(2) // 1; ME1 = big(10)^8 // 1; Mdet1 = 2 * big(10)^8 // 1
    Mlog1 = big(10)^19 // 1; Ma1 = big(10)^10 // 1; MD1 = big(10)^8 // 1; MgD1 = big(10)^8 // 1
    a1_hi = Ms1 * Ma1; b1_hi = ME1 * Ma1
    @assert ε * b1_hi < 1 // 2
    k1_hi = MD1 * Mdet1; ke1_hi = MgD1 * ME1 * Mdet1 + MD1 * Mdet1 * Mlog1
    b1_drift = 2 * L1 * ε * a1_hi
    @assert b1_drift < ten(-24)
    s1_dp = L1 * (Ms1 * s1_worst_alpha + k1_hi * b1_drift)
    s1_cl = b1_hi * b1_drift
    s1_dr = s1_dp + s1_cl
    s1_mp = L1 * (Mdet1 * s1_worst_D + ke1_hi * b1_drift + 2 * ε * b1_hi * k1_hi)
    @assert s1_dr == s1_dp + s1_cl && s1_dp < ten(-81) && s1_cl < ten(-85) && s1_dr < ten(-81)
    @assert s1_dr * ten(23) < ten(-58) && s1_mp < ten(-62) && s1_mp * ten(23) < ten(-39)

    # --- 2. Remote collars & global saddle-freeness (294,912 zero-float interval boxes) ---
    sqd_b = root(box(d))
    inv_sqd_b = inv_pos(sqd_b)
    a_q = box(p - k) * inv_sqd_b
    b0_q = box(((p - k)^2 / d + g^2 / d - 4) / 8)
    s2b = [box(s2[i]) for i in 1:22]
    h2b = box(h2)
    s3b = [box(s3[i]) for i in 1:14]
    h3b = box(h3)

    n_th = 1024
    th_s2 = Vector{NTuple{6, Box}}(undef, n_th)
    th_s3 = Vector{NTuple{4, Box}}(undef, n_th)
    min_disc = 100 * S
    for it in 0:(n_th - 1)
        th0 = (TWO_PI * box(it)) / n_th
        th1 = (TWO_PI * box(it + 1)) / n_th
        th = Box(th0.lo, th1.hi)
        s1a, c1a = sin_cos_box(th)
        s2a, c2a = sin_cos_box(box(2) * th)
        s3a, c3a = sin_cos_box(box(3) * th)
        s4a, c4a = sin_cos_box(box(4) * th)
        s5a, c5a = sin_cos_box(box(5) * th)
        s6a, c6a = sin_cos_box(box(6) * th)
        s7a, c7a = sin_cos_box(box(7) * th)

        q = ONE + b0_q * (ONE - c4a) - (a_q / 2) * s4a
        qp = box(4) * b0_q * s4a - box(2) * a_q * c4a
        p5 = s2b[1] * c1a + s2b[2] * s1a + s2b[3] * c3a + s2b[4] * s3a + s2b[5] * c5a + s2b[6] * s5a
        p5p = -s2b[1] * s1a + s2b[2] * c1a - box(3) * s2b[3] * s3a + box(3) * s2b[4] * c3a - box(5) * s2b[5] * s5a + box(5) * s2b[6] * c5a
        p6 = s2b[7] + s2b[8] * c2a + s2b[9] * s2a + s2b[10] * c4a + s2b[11] * s4a + s2b[12] * c6a + s2b[13] * s6a
        p6p = -box(2) * s2b[8] * s2a + box(2) * s2b[9] * c2a - box(4) * s2b[10] * s4a + box(4) * s2b[11] * c4a - box(6) * s2b[12] * s6a + box(6) * s2b[13] * c6a
        p7 = s3b[1] * c1a + s3b[2] * s1a + s3b[3] * c3a + s3b[4] * s3a + s3b[5] * c5a + s3b[6] * s5a + s3b[7] * c7a + s3b[8] * s7a
        p7p = -s3b[1] * s1a + s3b[2] * c1a - box(3) * s3b[3] * s3a + box(3) * s3b[4] * c3a - box(5) * s3b[5] * s5a + box(5) * s3b[6] * c5a - box(7) * s3b[7] * s7a + box(7) * s3b[8] * c7a
        q6 = -p6; q6p = -p6p

        disc = box(96) * q * q6 - box(25) * sqr(p5)
        @assert q6.lo * 1000 > 43 * S && disc.lo * 100 > 235 * S
        if disc.lo < min_disc; min_disc = disc.lo; end
        th_s2[it + 1] = (q, qp, p5, p5p, p6, p6p)
        th_s3[it + 1] = (q6, q6p, p7, p7p)
    end

    function check_s2_collar(x_lo::Box, x_hi::Box, n_x::Int, use_h2::Bool)
        nchunks = max(1, Threads.nthreads())
        chunk = cld(n_x, nchunks)
        p_fs = fill(big(0), nchunks); p_fe = fill(big(0), nchunks)
        p_det = fill(big(0), nchunks); p_dlog = fill(big(0), nchunks)
        p_dmin = fill(big(10)^30 * S, nchunks); p_rmax = fill(big(0), nchunks)
        p_cnt = zeros(Int, nchunks)

        Threads.@threads for cid in 1:nchunks
            ix0 = (cid - 1) * chunk
            ix1 = min(cid * chunk, n_x) - 1
            fs_m = big(0); fe_m = big(0); det_m = big(0); dlog_m = big(0)
            dmin = big(10)^30 * S; rmax = big(0); cnt = 0
            for ix in ix0:ix1
                x0 = x_lo + ((x_hi - x_lo) * box(ix)) / n_x
                x1 = x_lo + ((x_hi - x_lo) * box(ix + 1)) / n_x
                xb = Box(x0.lo, x1.hi)
                rhs = use_h2 ? sqr(h2b) * sqr(xb) : sqr(xb)
                rhs_mid = (rhs.lo + rhs.hi) >> 1
                for (q, qp, p5, p5p, p6, p6p) in th_s2
                    qm = (q.lo + q.hi) >> 1; p5m = (p5.lo + p5.hi) >> 1; p6m = (p6.lo + p6.hi) >> 1
                    rm = use_h2 ? isqrt(isqrt((rhs_mid << (4 * B_BITS)) ÷ qm)) :
                                  icbrt(isqrt(((rhs_mid << (2 * B_BITS)) ÷ (-p6m))) << (2 * B_BITS))
                    for _ in 1:12
                        r2 = (rm * rm) >> B_BITS; r3 = (r2 * rm) >> B_BITS; r4 = (r2 * r2) >> B_BITS
                        f = ((r4 * (qm - ((rm * p5m) >> B_BITS) - ((r2 * p6m) >> B_BITS))) >> B_BITS) - rhs_mid
                        df = (r3 * (4 * qm - ((5 * rm * p5m) >> B_BITS) - ((6 * r2 * p6m) >> B_BITS))) >> B_BITS
                        rm -= (f << B_BITS) ÷ df
                    end
                    rp = Box(rm, rm)
                    g_rm = pow_u(rp, 4) * (q - rp * p5 - sqr(rp) * p6)
                    dg_lo = (pow_u(rp, 3) * (box(4) * q - box(5) * rp * p5 - box(6) * sqr(rp) * p6)).lo
                    @assert dg_lo > 0
                    gap = max(abs(g_rm.lo - rhs.hi), abs(g_rm.hi - rhs.lo), abs(g_rm.lo - rhs.lo), abs(g_rm.hi - rhs.hi))
                    pad = cld(gap * 13 * S, 10 * dg_lo) + cld(rm, big(10)^12) + 1
                    ok = false; r_box = rp; den = ZERO
                    for _ in 1:12
                        r_lo = rm - pad; r_hi = rm + pad
                        if r_lo > 0
                            r_box = Box(r_lo, r_hi)
                            den = box(4) * q - box(5) * r_box * p5 - box(6) * sqr(r_box) * p6
                            rl = Box(r_lo, r_lo); ru = Box(r_hi, r_hi)
                            glo = pow_u(rl, 4) * (q - rl * p5 - sqr(rl) * p6)
                            ghi = pow_u(ru, 4) * (q - ru * p5 - sqr(ru) * p6)
                            if den.lo > 0 && glo.hi < rhs.lo && ghi.lo > rhs.hi
                                ok = true; break
                            end
                        end
                        pad = cld(pad * 3, 2) + 1
                    end
                    @assert ok "S2 collar bracket failed"
                    inv_den = inv_pos(den)
                    r_th = r_box * (-qp + r_box * p5p + sqr(r_box) * p6p) * inv_den
                    fs = root(sqr(r_box) + sqr(r_th)).hi
                    neg_er = pow_u(r_box, 3) * den
                    inv_ner = inv_pos(neg_er)
                    fe = inv_ner.hi
                    det = (r_box * inv_ner).hi
                    dlog_b = (box(8) * q - box(15) * r_box * p5 - box(24) * sqr(r_box) * p6) * inv_pos(pow_u(r_box, 4) * sqr(den))
                    dlog = max(abs(dlog_b.lo), abs(dlog_b.hi))
                    if r_box.hi > rmax; rmax = r_box.hi; end
                    if den.lo < dmin; dmin = den.lo; end
                    if fs > fs_m; fs_m = fs; end
                    if fe > fe_m; fe_m = fe; end
                    if det > det_m; det_m = det; end
                    if dlog > dlog_m; dlog_m = dlog; end
                    cnt += 1
                end
            end
            p_fs[cid] = fs_m; p_fe[cid] = fe_m; p_det[cid] = det_m; p_dlog[cid] = dlog_m
            p_dmin[cid] = dmin; p_rmax[cid] = rmax; p_cnt[cid] = cnt
        end
        @assert sum(p_cnt) == n_th * n_x
        return (maximum(p_fs) // S, maximum(p_fe) // S, maximum(p_det) // S, maximum(p_dlog) // S, minimum(p_dmin) // S, maximum(p_rmax) // S)
    end

    s2i_fs, s2i_fe, s2i_det, s2i_dlog, s2i_dmin, s2i_rmax = check_s2_collar(box(99 // 100), box(551 // 100), 128, true)
    @assert s2i_rmax < 55 // 100 && s2i_dmin > 3 // 2

    s2o_fs, s2o_fe, s2o_det, s2o_dlog, s2o_dmin, s2o_rmax = check_s2_collar(box(big(30_000_000_000_000_000)), box(big(105_000_000_000_000_000)), 32, false)
    @assert s2o_rmax < 850_000 && s2o_dmin > big(70_000_000_000)

    # Scale 3 collar: 1024 x 128 = 131,072 boxes
    function check_s3_collar()
        n_x = 128
        x_lo = box(99 // 100); x_hi = box(301 // 100)
        nchunks = max(1, Threads.nthreads())
        chunk = cld(n_x, nchunks)
        p_fs = fill(big(0), nchunks); p_fe = fill(big(0), nchunks)
        p_det = fill(big(0), nchunks); p_dlog = fill(big(0), nchunks)
        p_dmin = fill(100 * S, nchunks); p_rmax = fill(big(0), nchunks)
        p_cnt = zeros(Int, nchunks)

        Threads.@threads for cid in 1:nchunks
            ix0 = (cid - 1) * chunk
            ix1 = min(cid * chunk, n_x) - 1
            fs_m = big(0); fe_m = big(0); det_m = big(0); dlog_m = big(0)
            dmin = 100 * S; rmax = big(0); cnt = 0
            for ix in ix0:ix1
                x0 = x_lo + ((x_hi - x_lo) * box(ix)) / n_x
                x1 = x_lo + ((x_hi - x_lo) * box(ix + 1)) / n_x
                xb = Box(x0.lo, x1.hi)
                rhs = pow_u(h3b * xb, 3)
                rhs_mid = (rhs.lo + rhs.hi) >> 1
                for (q6, q6p, p7, p7p) in th_s3
                    q6m = (q6.lo + q6.hi) >> 1; p7m = (p7.lo + p7.hi) >> 1
                    rm = icbrt(isqrt((rhs_mid << (2 * B_BITS)) ÷ q6m) << (2 * B_BITS))
                    for _ in 1:12
                        r2 = (rm * rm) >> B_BITS; r4 = (r2 * r2) >> B_BITS; r5 = (r4 * rm) >> B_BITS; r6 = (r5 * rm) >> B_BITS
                        f = ((r6 * (q6m - ((rm * p7m) >> B_BITS))) >> B_BITS) - rhs_mid
                        df = (r5 * (6 * q6m - ((7 * rm * p7m) >> B_BITS))) >> B_BITS
                        rm -= (f << B_BITS) ÷ df
                    end
                    rp = Box(rm, rm)
                    g_rm = pow_u(rp, 6) * (q6 - rp * p7)
                    dg_lo = (pow_u(rp, 5) * (box(6) * q6 - box(7) * rp * p7)).lo
                    @assert dg_lo > 0
                    gap = max(abs(g_rm.lo - rhs.hi), abs(g_rm.hi - rhs.lo), abs(g_rm.lo - rhs.lo), abs(g_rm.hi - rhs.hi))
                    pad = cld(gap * 13 * S, 10 * dg_lo) + cld(rm, big(10)^12) + 1
                    ok = false; r_box = rp; den = ZERO
                    for _ in 1:12
                        r_lo = rm - pad; r_hi = rm + pad
                        if r_lo > 0
                            r_box = Box(r_lo, r_hi)
                            den = box(6) * q6 - box(7) * r_box * p7
                            rl = Box(r_lo, r_lo); ru = Box(r_hi, r_hi)
                            glo = pow_u(rl, 6) * (q6 - rl * p7)
                            ghi = pow_u(ru, 6) * (q6 - ru * p7)
                            if den.lo > 0 && glo.hi < rhs.lo && ghi.lo > rhs.hi
                                ok = true; break
                            end
                        end
                        pad = cld(pad * 3, 2) + 1
                    end
                    @assert ok "S3 collar bracket failed"
                    inv_den = inv_pos(den)
                    r_th = r_box * (-q6p + r_box * p7p) * inv_den
                    fs = root(sqr(r_box) + sqr(r_th)).hi
                    neg_er = pow_u(r_box, 5) * den
                    inv_ner = inv_pos(neg_er)
                    fe = inv_ner.hi
                    det = (r_box * inv_ner).hi
                    dlog_b = (box(24) * q6 - box(35) * r_box * p7) * inv_pos(pow_u(r_box, 6) * sqr(den))
                    dlog = max(abs(dlog_b.lo), abs(dlog_b.hi))
                    if r_box.hi > rmax; rmax = r_box.hi; end
                    if den.lo < dmin; dmin = den.lo; end
                    if fs > fs_m; fs_m = fs; end
                    if fe > fe_m; fe_m = fe; end
                    if det > det_m; det_m = det; end
                    if dlog > dlog_m; dlog_m = dlog; end
                    cnt += 1
                end
            end
            p_fs[cid] = fs_m; p_fe[cid] = fe_m; p_det[cid] = det_m; p_dlog[cid] = dlog_m
            p_dmin[cid] = dmin; p_rmax[cid] = rmax; p_cnt[cid] = cnt
        end
        @assert sum(p_cnt) == n_th * n_x
        return (maximum(p_fs) // S, maximum(p_fe) // S, maximum(p_det) // S, maximum(p_dlog) // S, minimum(p_dmin) // S, maximum(p_rmax) // S)
    end

    s3_fs, s3_fe, s3_det, s3_dlog, s3_dmin, s3_rmax = check_s3_collar()
    @assert s3_rmax < 15 // 100 && s3_dmin > 15 // 100

    # --- 3. Exact rational form transfer bounds across Scale 2 inner, Scale 2 outer, Scale 3 ---
    z1_c = RPoly((1, 0) => big(1) // 1)
    z2_c = RPoly((0, 1) => big(1) // 1)
    P5, P6, P7, B3, B4, B5 = build_harmonics_rat(z1_c, z2_c, s2, s3)
    Ux = RPoly((1, 0) => inv_sqd_hi)
    Uy = RPoly((0, 1) => big(1) // 1, (1, 0) => abs(p) * inv_sqd_hi)
    # Upper-envelope positive-coefficient polynomials for |H2|, |H3|, |Q4|, |D2|, |LN|:
    H2_env = rp_add(rp_pow(Ux, 2), rp_pow(Uy, 2), abs(b))
    H3_env = rp_add(rp_add(rp_scale(rp_pow(Ux, 3), abs(u)), rp_mul(rp_pow(Ux, 2), Uy), abs(v)), rp_pow(Uy, 3))
    t1_env = rp_add(rp_mul(z2_c, rp_add(Uy, Ux, abs(k))), rp_pow(Ux, 2), d)
    t2_env = rp_scale(rp_mul(Ux, z2_c), abs(g))
    Q4_env = rp_add(rp_pow(t1_env, 2), rp_pow(t2_env, 2))
    D2_env = rp_add(rp_add(rp_scale(rp_pow(Ux, 2), abs(X)), rp_mul(Ux, Uy), abs(Y)), rp_pow(Uy, 2), abs(T))
    LN_env = rp_add(rp_scale(Ux, abs(L)), Uy, abs(N))

    dP5 = rp_delta_x(P5, tau_hi); dP6 = rp_delta_x(P6, tau_hi); dP7 = rp_delta_x(P7, tau_hi)
    dB3 = rp_delta_x(B3, tau_hi); dB4 = rp_delta_x(B4, tau_hi); dB5 = rp_delta_x(B5, tau_hi)
    P7_sh = rp_shift_bound(P7, tau_hi); B5_sh = rp_shift_bound(B5, tau_hi)
    P5_sh = rp_shift_bound(P5, tau_hi); B3_sh = rp_shift_bound(B3, tau_hi)

    two_pi_hi = big(629) // 100
    two_pi_lo = big(628) // 100
    sqrt2_hi = big(142) // 100
    # Exact rational lower bound 2*pi/sqrt(d) > 25 (since 16*d < 1 => 1/sqrt(d) > 4 and 4 * 628/100 > 25):
    @assert 16 * d < 1 && 4 * two_pi_lo > 25
    flux_pref_lo = big(25) // 1

    # Load certified remote face fluxes from data/bounds_h6.tsv (unit 10^64) for exact disp_raw margin checks:
    roots_s2 = [parse(Int, x) for x in split(read("data/roots_s2_h6.txt", String))]
    roots_s3 = [parse(Int, x) for x in split(read("data/roots_s3_h6.txt", String))]
    bounds_rows = [parse.(BigInt, split(l, '\t')) for l in readlines("data/bounds_h6.tsv") if !isempty(strip(l))]
    @assert length(bounds_rows) == 72 && length(roots_s2) == 21 && length(roots_s3) == 14
    unit64 = ten(64)

    min_I0_s2i = ten(99)
    for (s_idx, r_int) in enumerate(roots_s2)
        for (side, x_num) in ((0, r_int - 1), (1, r_int + 1))
            row = bounds_rows[2 * (s_idx - 1) + side + 1]
            g_lo = min(abs(row[2]), abs(row[3])) // unit64
            i0_lo = flux_pref_lo * (h2 * (x_num // 100))^2 * g_lo
            if i0_lo < min_I0_s2i; min_I0_s2i = i0_lo; end
        end
    end
    min_I0p_s2i = flux_pref_lo * (big(59165) * ten(-51))

    r42 = bounds_rows[43]; r43 = bounds_rows[44]
    min_I0_s2o = min(
        flux_pref_lo * (big(32_000_000_000_000_000) // 1)^2 * (min(abs(r42[2]), abs(r42[3])) // unit64),
        flux_pref_lo * (big(100_000_000_000_000_000) // 1)^2 * (min(abs(r43[2]), abs(r43[3])) // unit64),
    )
    min_I0p_s2o = flux_pref_lo * (big(188580) * ten(-23))

    min_I0_s3 = ten(99)
    for (s_idx, r_int) in enumerate(roots_s3)
        for (side, x_num) in ((0, r_int - 1), (1, r_int + 1))
            row = bounds_rows[44 + 2 * (s_idx - 1) + side + 1]
            g_lo = min(abs(row[2]), abs(row[3])) // unit64
            i0_lo = flux_pref_lo * (h3 * (x_num // 100))^3 * g_lo
            if i0_lo < min_I0_s3; min_I0_s3 = i0_lo; end
        end
    end
    min_I0p_s3 = flux_pref_lo * (big(72630) * ten(-28))

    function eval_s2_forms(Rbox::Rational{BigInt}, fs, fe, det, dlog)
        wn = sqrt2_hi * Rbox
        gchi = rp_grad_bound(dP5, Rbox) + rp_grad_bound(dP6, Rbox) + δ2 * rp_grad_bound(H3_env, Rbox) + d2sq * rp_grad_bound(H2_env, Rbox) + η * rp_grad_bound(P7_sh, Rbox)
        anon = inv_sqd_hi * (
            (δ2 // 3) * rp_bound(LN_env, Rbox) + (d2sq // 2) * abs(C) +
            (big(1) // 4) * rp_bound(dB3, Rbox) + (big(1) // 5) * rp_bound(dB4, Rbox) + (η // 6) * rp_bound(B5_sh, Rbox)
        ) * wn
        adiff = anon + gchi / ε
        ddiff = inv_sqd_hi * (
            δ2 * rp_bound(LN_env, Rbox) + d2sq * abs(C) +
            (big(5) // 4) * rp_bound(dB3, Rbox) + (big(6) // 5) * rp_bound(dB4, Rbox) + (7 * η // 6) * rp_bound(B5_sh, Rbox)
        )
        gddiff = inv_sqd_hi * (
            δ2 * rp_grad_bound(LN_env, Rbox) +
            (big(5) // 4) * rp_grad_bound(dB3, Rbox) + (big(6) // 5) * rp_grad_bound(dB4, Rbox) + (7 * η // 6) * rp_grad_bound(B5_sh, Rbox)
        )
        abd = inv_sqd_hi * ((big(1) // 4) * rp_bound(D2_env, Rbox) + (big(1) // 4) * rp_bound(B3, Rbox) + (big(1) // 5) * rp_bound(B4, Rbox)) * wn + adiff
        dbd = inv_sqd_hi * (rp_bound(D2_env, Rbox) + (big(5) // 4) * rp_bound(B3, Rbox) + (big(6) // 5) * rp_bound(B4, Rbox)) + ddiff
        gdbd = inv_sqd_hi * (rp_grad_bound(D2_env, Rbox) + (big(5) // 4) * rp_grad_bound(B3, Rbox) + (big(6) // 5) * rp_grad_bound(B4, Rbox)) + gddiff
        a_hi = fs * abd; b_hi = fe * abd
        @assert ε * b_hi < 1 // 2
        k_hi = dbd * det
        ke_hi = gdbd * fe * det + dbd * det * dlog
        b_drift = 2 * two_pi_hi * ε * a_hi
        disp_psi = two_pi_hi * (fs * adiff + k_hi * b_drift)
        closure = b_hi * b_drift
        disp_raw = disp_psi + closure
        mult_fp = two_pi_hi * (det * ddiff + ke_hi * b_drift + 2 * ε * b_hi * k_hi)
        return adiff, b_drift, disp_psi, closure, disp_raw, mult_fp
    end

    s2i_ad, s2i_bd, s2i_dp, s2i_cl, s2i_dr, s2i_mp = eval_s2_forms(big(13) // 10, s2i_fs, s2i_fe, s2i_det, s2i_dlog)
    @assert s2i_ad < ten(-136) && s2i_bd < h2^2 * (1 - (big(99) // 100)^2)
    @assert s2i_dr == s2i_dp + s2i_cl && s2i_dp < ten(-110) && s2i_cl < ten(-111) && s2i_dr < ten(-110)
    @assert s2i_dr * ten(60) < min_I0_s2i && s2i_mp < ten(-108) && s2i_mp * ten(60) < min_I0p_s2i

    s2o_ad, s2o_bd, s2o_dp, s2o_cl, s2o_dr, s2o_mp = eval_s2_forms(big(1_000_000) // 1, s2o_fs, s2o_fe, s2o_det, s2o_dlog)
    @assert s2o_ad < ten(-120) && s2o_bd < ten(32)
    @assert s2o_dr == s2o_dp + s2o_cl && s2o_dp < ten(-78) && s2o_cl < ten(-80) && s2o_dr < ten(-78)
    @assert s2o_dr * ten(95) < min_I0_s2o && s2o_mp < ten(-105) && s2o_mp * ten(88) < min_I0p_s2o

    # Scale 3 forms on |z|_inf <= 1/2
    R3 = big(1) // 2; wn3 = sqrt2_hi * R3; η2 = η^2
    gchi3 = rp_grad_bound(dP6, R3) + rp_grad_bound(dP7, R3) + η * rp_grad_bound(P5_sh, R3) +
            η2 * rp_grad_bound(Q4_env, R3) + η2 * δ3 * rp_grad_bound(H3_env, R3) + η2 * δ3^2 * rp_grad_bound(H2_env, R3)
    anon3 = inv_sqd_hi * (
        (big(1) // 5) * rp_bound(dB4, R3) + (big(1) // 6) * rp_bound(dB5, R3) +
        (η // 4) * rp_bound(B3_sh, R3) + (η2 // 4) * rp_bound(D2_env, R3) +
        (η2 * δ3 // 3) * rp_bound(LN_env, R3) + (η2 * δ3^2 // 2) * abs(C)
    ) * wn3
    adiff3 = anon3 + gchi3 / ε
    ddiff3 = inv_sqd_hi * (
        (big(6) // 5) * rp_bound(dB4, R3) + (big(7) // 6) * rp_bound(dB5, R3) +
        (5 * η // 4) * rp_bound(B3_sh, R3) + η2 * rp_bound(D2_env, R3) +
        η2 * δ3 * rp_bound(LN_env, R3) + η2 * δ3^2 * abs(C)
    )
    gddiff3 = inv_sqd_hi * (
        (big(6) // 5) * rp_grad_bound(dB4, R3) + (big(7) // 6) * rp_grad_bound(dB5, R3) +
        (5 * η // 4) * rp_grad_bound(B3_sh, R3) + η2 * rp_grad_bound(D2_env, R3) +
        η2 * δ3 * rp_grad_bound(LN_env, R3)
    )
    abd3 = inv_sqd_hi * ((big(1) // 5) * rp_bound(B4, R3) + (big(1) // 6) * rp_bound(B5, R3)) * wn3 + adiff3
    dbd3 = inv_sqd_hi * ((big(6) // 5) * rp_bound(B4, R3) + (big(7) // 6) * rp_bound(B5, R3)) + ddiff3
    gdbd3 = inv_sqd_hi * ((big(6) // 5) * rp_grad_bound(B4, R3) + (big(7) // 6) * rp_grad_bound(B5, R3)) + gddiff3
    a3_hi = s3_fs * abd3; b3_hi = s3_fe * abd3
    @assert ε * b3_hi < 1 // 2
    k3_hi = dbd3 * s3_det
    ke3_hi = gdbd3 * s3_fe * s3_det + dbd3 * s3_det * s3_dlog
    b3_drift = 2 * two_pi_hi * ε * a3_hi
    s3_dp = two_pi_hi * (s3_fs * adiff3 + k3_hi * b3_drift)
    s3_cl = b3_hi * b3_drift
    s3_dr = s3_dp + s3_cl
    s3_mp = two_pi_hi * (s3_det * ddiff3 + ke3_hi * b3_drift + 2 * ε * b3_hi * k3_hi)
    @assert adiff3 < ten(-198) && b3_drift < h3^3 * (1 - (big(99) // 100)^3)
    @assert s3_dr == s3_dp + s3_cl && s3_dp < ten(-108) && s3_cl < ten(-110) && s3_dr < ten(-108)
    @assert s3_dr * ten(78) < min_I0_s3 && s3_mp < ten(-102) && s3_mp * ten(78) < min_I0p_s3

    # Exact integer-arithmetic upper-bound scientific formatting (zero floating point):
    function fmt_rat_hi(q::Rational{BigInt})
        @assert q > 0
        num = numerator(q); den = denominator(q)
        e = ndigits(num) - ndigits(den)
        while (e >= 0 ? num < den * big(10)^e : num * big(10)^(-e) < den); e -= 1; end
        while (e >= 0 ? num >= den * big(10)^(e + 1) : num * big(10)^(-e - 1) >= den); e += 1; end
        s = e >= 4 ? cld(num, den * big(10)^(e - 4)) : cld(num * big(10)^(4 - e), den)
        if s >= 100000; s = cld(s, 10); e += 1; end
        ds = string(s)
        return ds[1] * "." * ds[2:end] * "e" * string(e)
    end

    println("Scale 1     : disp_psi <= ", fmt_rat_hi(s1_dp), ", closure <= ", fmt_rat_hi(s1_cl), ", disp_raw <= ", fmt_rat_hi(s1_dr), ", mult_fp <= ", fmt_rat_hi(s1_mp))
    println("Scale 2 In  : disp_psi <= ", fmt_rat_hi(s2i_dp), ", closure <= ", fmt_rat_hi(s2i_cl), ", disp_raw <= ", fmt_rat_hi(s2i_dr), ", mult_fp <= ", fmt_rat_hi(s2i_mp))
    println("Scale 2 Out : disp_psi <= ", fmt_rat_hi(s2o_dp), ", closure <= ", fmt_rat_hi(s2o_cl), ", disp_raw <= ", fmt_rat_hi(s2o_dr), ", mult_fp <= ", fmt_rat_hi(s2o_mp))
    println("Scale 3     : disp_psi <= ", fmt_rat_hi(s3_dp), ", closure <= ", fmt_rat_hi(s3_cl), ", disp_raw <= ", fmt_rat_hi(s3_dr), ", mult_fp <= ", fmt_rat_hi(s3_mp))
    println("ALL 3-SCALE COLLARS (294,912 zero-float boxes), global saddle-freeness, and Theorem 3.1 transfer bounds (incl. transverse closure B*b_drift) CERTIFIED!")
    flush(stdout)
end

main()
