# Exact arithmetic. Coordinates have denominator U, coefficients have denominator K.
const U = 2 * big(10)^115
const K = big(10)^360
const δ = U ÷ big(10)^95
const ρ = U ÷ big(10)^68
const M = foldl(lcm, big(1):big(300))
const unit = 12*K*U^4*M

include("decimal.jl")

function coefficients(family, h; scaled=false)
    p,k,g,d,u,v,b,L,N,X,Y,T,C = decimal.(readlines("data/params.txt"))
    w = family=="Far" ? decimal("1e-18") : 1//big(1)
    a = p+k
    r = p*k-d
    H = [(0,0,-(scaled ? 1 : w^4)*decimal(h)),(2,0,w^2),(0,2,-b*w^2),
         (3,0,u*w),(2,1,v*w),(0,3,w),
         (4,0,-r^2-g^2*p^2),(3,1,2*(r*a+g^2*p)),
         (2,2,-a^2-2*r-g^2),(1,3,2*a),(0,4,-1)]
    D = [(0,0,w^2*C),(1,0,w*L),(0,1,w*N),(2,0,X),(1,1,Y),(0,2,T)]
    scale(terms, n) = [(i,j,BigInt(c*K)*U^(n-i-j)) for (i,j,c) in terms]
    scale(H,4),scale(D,2)
end

function product(x,y)
    z = [big(0) for _ in 1:(length(x)+length(y)-1)]
    tmp = big(0)
    for i in eachindex(x), j in eachindex(y)
        Base.GMP.MPZ.mul!(tmp,x[i],y[j])
        Base.GMP.MPZ.add!(z[i+j-1],tmp)
    end
    z
end

function powers(x,y)
    table = Dict((0,0)=>[big(1)])
    for n in 1:4, i in 0:n
        j = n-i
        table[i,j] = i==0 ? product(table[0,j-1],y) : product(table[i-1,j],x)
    end
    table
end

function combine(table, terms)
    z = [big(0) for _ in 1:381]
    for (i,j,c) in terms
        q = table[i,j]
        for k in eachindex(q)
            z[k] += c*q[k]
        end
    end
    z
end

struct Arc
    vertical::Bool
    x::BigInt
    y::BigInt
    z::Vector{BigInt}
end

function graph(a,b,prev,H,δ,ρ)
    dx,dy = prev ? (δ,0) : (0,δ)
    F(x,y) = sum(c*x^i*y^j for (i,j,c) in H)
    @assert F(a.x-dx,a.y-dy)*F(a.x+dx,a.y+dy)<0
    vert = a.vertical
    l,r = vert ? (a.y,b.y) : (a.x,b.x)
    t = [(l+r)÷2,(r-l)÷2]
    @assert abs(t[2])>δ && max(sum(abs,t),sum(abs,a.z))<100*U
    @assert 2*abs(sum(a.z)-(vert ? b.x : b.y))<ρ
    @assert 2*abs(sum(a.z[1:2:end])-sum(a.z[2:2:end])-(vert ? a.x : a.y))<ρ
    table = vert ? powers(a.z,t) : powers(t,a.z)
    der = vert ? [(i-1,j,c*i) for (i,j,c) in H if i>0] :
                 [(i,j-1,c*j) for (i,j,c) in H if j>0]
    q = combine(table,der)
    gap = 2*abs(q[1])-sum(abs,q)
    @assert gap*10^10>K*U^3 && q[1]*t[2]*(vert ? 1 : -1)>0
    @assert 4*sum(abs,combine(table,H)) < gap*ρ

    return table, t[2]
end

function check(a,b,prev,H,D)
    table,half = graph(a,b,prev,H,δ,ρ)
    vert = a.vertical
    # Integrate each monomial exactly. M clears the odd denominators.
    terms = vert ? [(i+1,j,c*(12÷(i+1))) for (i,j,c) in D] :
                   [(i,j+1,-c*(12÷(j+1))) for (i,j,c) in D]
    f = combine(table,terms)
    @assert all(iszero,f[301:end])
    value = 2*half*sum(f[n]*(M÷n) for n in 1:2:299)
    if !vert
        V(pt) = sum(c*(12÷((i+1)*(j+1)))*pt.x^(i+1)*pt.y^(j+1) for (i,j,c) in D)
        value += M*(V(b)-V(a))
    end
    value
end

function readarcs(path,n)
    groups = [Arc[] for _ in 1:n]
    open(`gzip -dc $path`) do io
        for line in eachline(io)
            row = split(line)
            @assert length(row) in (68,100)
            x,y,z... = 2 .* parse.(BigInt,row[3:end])
            push!(groups[1+parse(Int,row[1])],Arc(Bool(parse(Int,row[2])),x,y,z))
        end
    end
    groups
end

function main()
    levels = readlines("data/levels.tsv")
    @assert length(levels)==35
    groups = readarcs("data/arcs.txt.gz",35)
    sections = Dict("Pocket"=>(5,7),"Merged"=>(85,150),"Outer"=>(85,150),
                    "Cap"=>(1500,1600),"Far"=>(50,400))
    for (level,arcs) in zip(levels,groups)
        name,h,s = split(level)
        lo,hi = sections[name]
        @assert arcs[1].x==(name=="Cap" ? 10*U : 0)
        @assert lo*U+100*δ<100*arcs[1].y<hi*U-100*δ
        H,D = coefficients(name,h)
        n = length(arcs)
        value = sum(check(arcs[i],arcs[mod1(i+1,n)],i>1 && arcs[i-1].vertical,H,D) for i in 1:n)
        @assert n <= 500 && s in ("1","-1")
        # Margin for the transverse barriers, including every arc error.
        @assert parse(Int,s)*value*big(10)^57 > (big(10)^12+n)*unit
        println(level,"  verified (",n," arcs)")
    end
end
abspath(PROGRAM_FILE) == (@__FILE__) && main()
