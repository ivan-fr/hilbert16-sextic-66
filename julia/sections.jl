# Independent exact rational verification of:
#   1. All five sections (endpoint energies, exact Bernstein monotonicity of H_y,
#      separating rectangle walls/base, and levels.tsv ordering/alternation);
#   2. Complete critical-point elimination (degree-8 eliminant, coprimality with den,
#      exact rational Sturm sequence proving 6 simple real roots + 2 nonreal,
#      and exact rational interval isolation of all 6 critical heights).
# Uses only the Julia standard library (exact BigInt rationals).

include("decimal.jl")

const Q = Rational{BigInt}

# ---------------------------------------------------------------------------
# Univariate polynomials over Q (ascending coefficient vector, trimmed)
# ---------------------------------------------------------------------------

function poly_trim(a::Vector{Q})
    n = length(a)
    while n > 0 && iszero(a[n])
        n -= 1
    end
    n == 0 ? Q[] : a[1:n]
end

poly_deg(a::Vector{Q}) = length(a) - 1

function poly_add(a::Vector{Q}, b::Vector{Q})
    n = max(length(a), length(b))
    c = fill(Q(0), n)
    for i in 1:length(a); c[i] += a[i]; end
    for i in 1:length(b); c[i] += b[i]; end
    poly_trim(c)
end

function poly_sub(a::Vector{Q}, b::Vector{Q})
    n = max(length(a), length(b))
    c = fill(Q(0), n)
    for i in 1:length(a); c[i] += a[i]; end
    for i in 1:length(b); c[i] -= b[i]; end
    poly_trim(c)
end

function poly_mul(a::Vector{Q}, b::Vector{Q})
    (isempty(a) || isempty(b)) && return Q[]
    c = fill(Q(0), length(a) + length(b) - 1)
    for i in eachindex(a), j in eachindex(b)
        c[i + j - 1] += a[i] * b[j]
    end
    poly_trim(c)
end

function poly_deriv(a::Vector{Q})
    length(a) <= 1 && return Q[]
    poly_trim([a[i + 1] * i for i in 1:(length(a) - 1)])
end

function poly_eval(a::Vector{Q}, x::Q)
    val = Q(0)
    for i in length(a):-1:1
        val = val * x + a[i]
    end
    val
end

function poly_rem(a::Vector{Q}, b::Vector{Q})
    @assert !isempty(b)
    r = copy(a)
    db = poly_deg(b)
    lb = b[end]
    while !isempty(r) && poly_deg(r) >= db
        shift = poly_deg(r) - db
        factor = r[end] / lb
        for i in 1:(db + 1)
            r[i + shift] -= factor * b[i]
        end
        r = poly_trim(r)
    end
    r
end

function poly_monic(a::Vector{Q})
    isempty(a) && return a
    l = a[end]
    [c / l for c in a]
end

function poly_gcd(a::Vector{Q}, b::Vector{Q})
    u, v = poly_trim(a), poly_trim(b)
    while !isempty(v)
        u, v = v, poly_rem(u, v)
    end
    poly_monic(u)
end

# Primitive integer scaling keeps Sturm chain coefficients compact without changing signs.
function poly_primitive(a::Vector{Q})
    isempty(a) && return a
    d = foldl(lcm, denominator.(a))
    ints = [numerator(c * d) for c in a]
    g = foldl(gcd, abs.(ints))
    [Q(n ÷ g) for n in ints]
end

function sturm_chain(f::Vector{Q})
    p0 = poly_primitive(f)
    p1 = poly_primitive(poly_deriv(p0))
    chain = Vector{Vector{Q}}([p0, p1])
    while poly_deg(chain[end]) > 0
        r = poly_rem(chain[end - 1], chain[end])
        isempty(r) && break
        push!(chain, poly_primitive([-c for c in r]))
    end
    chain
end

function sign_changes(vals::Vector{Int})
    nz = filter(!iszero, vals)
    count(i -> nz[i] * nz[i + 1] < 0, 1:(length(nz) - 1))
end

sturm_var(chain, x::Q) = sign_changes([Int(sign(poly_eval(p, x))) for p in chain])

function sturm_var_inf(chain, pos::Bool)
    signs = Int[]
    for p in chain
        isempty(p) && continue
        s = Int(sign(p[end]))
        if !pos && isodd(poly_deg(p))
            s = -s
        end
        push!(signs, s)
    end
    sign_changes(signs)
end

# Exact rational interval arithmetic for isolating critical heights.
struct QBox
    lo::Q
    hi::Q
end

qadd(a::QBox, b::QBox) = QBox(a.lo + b.lo, a.hi + b.hi)
qsub(a::QBox, b::QBox) = QBox(a.lo - b.hi, a.hi - b.lo)
function qmul(a::QBox, b::QBox)
    ps = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    QBox(minimum(ps), maximum(ps))
end
function qdiv(a::QBox, b::QBox)
    @assert b.lo > 0 || b.hi < 0
    qmul(a, QBox(inv(b.hi), inv(b.lo)))
end
function qpoly(p::Vector{Q}, x::QBox)
    val = QBox(Q(0), Q(0))
    for i in length(p):-1:1
        val = qadd(qmul(val, x), QBox(p[i], p[i]))
    end
    val
end

# Exact univariate Bernstein positivity on [a, b] for degree <= d (adaptive bisection).
function certify_positive_poly(f, a::Q, b::Q, d::Int, depth::Int = 0)
    @assert depth < 60
    nodes = [Q(i, d) for i in 0:d]
    # Vandermonde-Bernstein matrix B[i,j] = C(d,j) t_i^j (1-t_i)^(d-j)
    B = [Q(binomial(d, j)) * t^j * (1 - t)^(d - j) for t in nodes, j in 0:d]
    vals = [f(a + (b - a) * t) for t in nodes]
    # Solve B * c = vals exactly over Q via Gaussian elimination.
    M = hcat(B, vals)
    n = d + 1
    for col in 1:n
        piv = findfirst(r -> !iszero(M[r, col]), col:n)
        @assert piv !== nothing
        piv += col - 1
        if piv != col
            M[col, :], M[piv, :] = M[piv, :], M[col, :]
        end
        pv = M[col, col]
        for j in col:(n + 1); M[col, j] /= pv; end
        for r in 1:n
            r == col && continue
            fac = M[r, col]
            iszero(fac) && continue
            for j in col:(n + 1); M[r, j] -= fac * M[col, j]; end
        end
    end
    c = M[:, n + 1]
    @assert B * c == vals
    if all(>(0), c)
        return true
    end
    mid = (a + b) / 2
    certify_positive_poly(f, a, mid, d, depth + 1) &&
        certify_positive_poly(f, mid, b, d, depth + 1)
end

function verify_sections_and_critical()
    params = decimal.(readlines("data/params.txt"))
    @assert length(params) == 13
    p, k, g, d, u, v, b, L, N, X, Y, T, C = params
    @assert 0 < p < 1 && 0 < k < 1 && 0 < g < 1 && 0 < d < 1 && 0 < b < 1
    @assert abs(u) < 2 && abs(v) < 3 && all(c -> abs(c) < 1, (L, N, X, Y, T, C))

    H(x, y, w = Q(1)) =
        w^2 * (x^2 - b * y^2) +
        w * (u * x^3 + v * x^2 * y + y^3) -
        ((y - p * x) * (y - k * x) - d * x^2)^2 -
        (g * x * (y - p * x))^2

    Hy(x, y, w = Q(1)) =
        -2 * b * w^2 * y +
        w * (v * x^2 + 3 * y^2) -
        2 * ((y - p * x) * (y - k * x) - d * x^2) * (2 * y - (p + k) * x) -
        2 * g^2 * x^2 * (y - p * x)

    # 1. Separating rectangle [-0.04, 0.04] x [0, 0.12]
    r = decimal(".04")
    roof = decimal(".12")
    @assert certify_positive_poly(y -> H(-r, y), Q(0), roof, 4)
    @assert certify_positive_poly(y -> H(r, y), Q(0), roof, 4)
    @assert certify_positive_poly(x -> H(x, roof), -r, r, 4)
    @assert abs(u) * r + ((p * k - d)^2 + (g * p)^2) * r^2 < 1

    # 2. Five sections: exact endpoint energies, exact Bernstein monotonicity, levels.tsv
    specs = [
        ("Pocket", "-8e-6", "-7.8125e-9", ".05", ".07", 1, 11),
        ("Outer", "-1", "-7.8125e-9", ".85", "1.5", -1, 13),
        ("Merged", "2e-9", "1e-4", ".85", "1.5", -1, 6),
        ("Cap", "37.6", "110", "15", "16", -1, 3),
        ("Far", "-1e73", "-1e71", ".5", "4", -1, 2),
    ]
    @assert decimal(".07") < roof < decimal(".85")
    raw_levels = [split(s) for s in readlines("data/levels.tsv")]
    pos = 1
    total_brackets = 0
    for (name, lo_s, hi_s, a_s, z_s, dir, n_rows) in specs
        chunk = raw_levels[pos:(pos + n_rows - 1)]
        pos += n_rows
        @assert all(row -> row[1] == name, chunk)
        hs = [decimal(row[2]) for row in chunk]
        signs = [parse(Int, row[3]) for row in chunk]
        @assert hs[1] == decimal(lo_s) && hs[end] == decimal(hi_s)
        @assert all(i -> hs[i] < hs[i + 1], 1:(n_rows - 1))
        @assert all(i -> signs[i] * signs[i + 1] == -1, 1:(n_rows - 1))
        total_brackets += n_rows - 1

        x0 = name == "Cap" ? Q(10) : Q(0)
        w = name == "Far" ? decimal("1e-18") : Q(1)
        ya, yz = decimal(a_s), decimal(z_s)
        e_lo, e_hi = dir == 1 ? (H(x0, ya, w), H(x0, yz, w)) : (H(x0, yz, w), H(x0, ya, w))
        @assert e_lo < decimal(lo_s) * w^4 && e_hi > decimal(hi_s) * w^4
        @assert certify_positive_poly(y -> Q(dir) * Hy(x0, y, w), ya, yz, 3)
    end
    @assert pos == length(raw_levels) + 1 && total_brackets == 30

    # 3. Exact critical-point elimination via t = y/x and exact Sturm sequence
    @assert p + k != 0  # On x = 0, H_x = 2(p+k) y^3, leaving only (0,0) with H = 0.
    t = Q[0, 1]
    f2 = poly_trim(Q[1, 0, -b])
    f3 = poly_trim(Q[u, v, 0, 1])
    q_t = poly_sub(poly_mul(Q[-p, 1], Q[-k, 1]), Q[d])
    g_t = poly_mul(Q[g], Q[-p, 1])
    f4 = poly_sub(Q[], poly_add(poly_mul(q_t, q_t), poly_mul(g_t, g_t)))
    parts = [f2, f3, f4]
    row_y = [poly_deriv(f) for f in parts]
    row_x = [poly_sub([Q(n) * c for c in f], poly_mul(t, dy)) for (n, f, dy) in zip(2:4, parts, row_y)]

    minor(i) = begin
        j = mod1(i + 1, 3)
        poly_sub(poly_mul(row_x[i], row_y[j]), poly_mul(row_x[j], row_y[i]))
    end
    den, num, square = minor(2), minor(3), minor(1)
    eq = poly_sub(poly_mul(num, num), poly_mul(den, square))
    @assert poly_deg(eq) == 8
    @assert poly_deg(poly_gcd(eq, den)) == 0
    @assert poly_deg(poly_gcd(eq, poly_deriv(eq))) == 0

    chain = sturm_chain(eq)
    n_real = sturm_var_inf(chain, false) - sturm_var_inf(chain, true)
    @assert n_real == 6

    # Cauchy root bound for all real roots of eq.
    lead = abs(eq[end])
    bound = Q(1) + maximum(abs(c) / lead for c in eq[1:(end - 1)])
    M = Q(ceil(BigInt, bound) + 1)
    @assert sturm_var(chain, -M) - sturm_var(chain, M) == 6

    # Isolate all 6 real roots into disjoint open intervals (a, b) with 1 root each.
    roots = Tuple{Q, Q}[]
    function isolate(lo::Q, hi::Q, vlo::Int, vhi::Int)
        cnt = vlo - vhi
        cnt == 0 && return
        if cnt == 1
            push!(roots, (lo, hi))
            return
        end
        mid = (lo + hi) / 2
        if iszero(poly_eval(eq, mid))
            # Shift midpoint slightly so Sturm endpoints never hit a root.
            mid = (lo + 2 * hi) / 3
            @assert !iszero(poly_eval(eq, mid))
        end
        vmid = sturm_var(chain, mid)
        isolate(lo, mid, vlo, vmid)
        isolate(mid, hi, vmid, vhi)
    end
    isolate(-M, M, sturm_var(chain, -M), sturm_var(chain, M))
    @assert length(roots) == 6

    neg_count = 0
    for (lo0, hi0) in roots
        lo, hi = lo0, hi0
        # Refine by exact sign bisection until den != 0 and height/position checks pass.
        slo = Int(sign(poly_eval(eq, lo)))
        shi = Int(sign(poly_eval(eq, hi)))
        @assert slo * shi < 0
        certified = false
        for _ in 1:160
            sbox = QBox(lo, hi)
            dbox = qpoly(den, sbox)
            if dbox.lo > 0 || dbox.hi < 0
                xbox = qdiv(qpoly(num, sbox), dbox)
                ybox = qmul(xbox, sbox)
                x2 = qmul(xbox, xbox)
                x3 = qmul(x2, xbox)
                x4 = qmul(x2, x2)
                hbox = qadd(qadd(qmul(qpoly(f2, sbox), x2), qmul(qpoly(f3, sbox), x3)),
                            qmul(qpoly(f4, sbox), x4))
                if hbox.hi < 0
                    if hbox.lo > -1 && hbox.hi < decimal("-8e-6") &&
                       xbox.lo > -r && xbox.hi < r &&
                       ybox.lo > 0 && ybox.hi < roof
                        neg_count += 1
                        certified = true
                        break
                    end
                elseif hbox.lo > 0
                    if (hbox.lo > decimal(".0001") && hbox.hi < decimal("37.6")) ||
                       hbox.lo > 110
                        certified = true
                        break
                    end
                end
            end
            mid = (lo + hi) / 2
            smid = Int(sign(poly_eval(eq, mid)))
            @assert smid != 0
            if slo * smid < 0
                hi, shi = mid, smid
            else
                lo, slo = mid, smid
            end
        end
        @assert certified
    end
    @assert neg_count == 1
    println("Exact Julia sections (5 bands, Bernstein monotone) & Sturm critical elimination (6 real roots, 1 negative inside rectangle) verified.")
end

verify_sections_and_critical()
