# Independent replay using a 45 by 45 moment derivative system.
using LinearAlgebra
include("verify.jl")

const scalePF = big(10)^150
const mon = [(i,n-i) for n in 0:8 for i in n:-1:0]
const index = Dict(m=>i for (i,m) in enumerate(mon))
const common = foldl(lcm,big(1):big(480))
const weights = [2*(common÷n) for n in 1:2:479]
const smallδ = U ÷ big(10)^102
const smallρ = U ÷ big(10)^79

function moments(arcs,H)
    totals = zeros(BigInt,15)
    for (n,a) in enumerate(arcs)
        b = arcs[mod1(n+1,length(arcs))]
        table,half = graph(a,b,n>1 && arcs[n-1].vertical,H,smallδ,smallρ)
        # One more degree for the quartic densities.
        for i in 0:5
            j = 5-i
            x = a.vertical ? a.z : [(a.x+b.x)÷2,half]
            y = a.vertical ? [(a.y+b.y)÷2,half] : a.z
            table[i,j] = i==0 ? product(table[0,4],y) : product(table[i-1,j],x)
        end
        for k in 1:15
            i,j = mon[k]
            f = a.vertical ? table[i+1,j] : table[i,j+1]
            val = half*sum(weights[(r+1)÷2]*f[r] for r in 1:2:length(f))
            if a.vertical
                totals[k] += val*(j+1)
            else
                jump = b.x^(i+1)*b.y^(j+1)-a.x^(i+1)*a.y^(j+1)
                totals[k] += common*jump-val*(i+1)
            end
        end
    end
    [div(scalePF*totals[k],common*(i+1)*(j+1)*U^(i+j+2)) for (k,(i,j)) in enumerate(mon[1:15])]
end

function matrices(H,radius)
    # E A' = G A with E(h+t)=E(h)+t*P. All 45 rows scaled by K.
    E,G,P = zeros(BigInt,45,45),zeros(BigInt,45,15),zeros(BigInt,45,15)
    n=0
    for (dx,dy) in [(0,0),(1,0),(0,1)], (i,j) in mon
        if dx+dy==0
            max(i,j)<=2 || continue
        else
            i+j<=5 && (dy==0 || i<3) || continue
        end
        n+=1
        if dx+dy==0
            P[n,index[i,j]] = -K
        elseif i*dx+j*dy>0
            G[n,index[i-dx,j-dy]] = K*(i*dx+j*dy)
        end
        for (u,v,c) in H
            factor = dx+dy==0 ? 1 : u*dx+v*dy
            factor==0 && continue
            E[n,index[i+u-dx,j+v-dy]] += factor*div(c,U^(4-u-v))
        end
    end
    @assert n==45
    # Only the guess uses floating point. Certify the residual over integers.
    S=scalePF
    Y=setprecision(768) do
        round.(BigInt, inv(BigFloat.(E) ./ K) .* S)
    end
    err=Y*E - (S*K)*Matrix{BigInt}(I,45,45)
    rownorm(A)=maximum(sum(abs,A,dims=2))
    @assert rownorm(err)*big(10)^120 < S*K
    @assert rownorm(Y) < S*big(10)^45
    approx(A)=div.((Y[1:15,:]*A).*numerator(radius),K*denominator(radius))
    V,Q=approx(G),approx(P)
    @assert (rownorm(V)+rownorm(Q))*25 < S
    return V,Q
end

function checkstrip(H,D,radius,sign,vec)
    V,Q=matrices(H,radius)
    # Scaled integer coefficient recurrence, absolute vector error < 1e-64.
    S=scalePF
    density(A)=sum(div(c,U^(2-i-j))*A[index[i,j]] for (i,j,c) in D)
    @assert sum(abs(div(c,U^(2-i-j))) for (i,j,c) in D)<6*K
    constant = abs(density(vec))
    slope = big(0)
    @assert maximum(abs,vec)<big(10)^19*S
    for n in 1:80
        vec=div.((V-(n-1)*Q)*vec,n*S)
        @assert maximum(abs,vec)<big(10)^19*S
        coeff=density(vec)
        slope += n==1 ? sign*coeff : -n*abs(coeff)
    end
    lower=slope//(K*S)-decimal("1e-59")
    @assert lower > radius*decimal("1e-39")
    @assert lower - constant//(K*S) > decimal("1e-58")
    nothing
end

function hyper()
    levels=split.(readlines("data/levels.tsv"))
    centers=split.(readlines("data/centers.tsv"))
    targets=[i for i in 1:34 if levels[i][1]==levels[i+1][1]]
    @assert length(targets)==length(centers)==30
    groups=readarcs("data/centers.txt.gz",30)
    for (n,(row,arcs,i)) in enumerate(zip(centers,groups,targets))
        key,name,h,r=row
        @assert parse(Int,key)==i-1 && name==levels[i][1]
        radius=decimal(r)
        @assert decimal("1e-24")<radius<decimal("1.1e-19")
        w4=name=="Far" ? decimal("1e-72") : 1
        @assert decimal(levels[i][2])*w4 < decimal(h)-2*radius < decimal(h)+2*radius < decimal(levels[i+1][2])*w4
        @assert 1<=length(arcs)<=500
        lo,hi=Dict("Pocket"=>(5,7),"Merged"=>(85,150),"Outer"=>(85,150),"Cap"=>(1500,1600),"Far"=>(50,400))[name]
        @assert arcs[1].x==(name=="Cap" ? 10*U : 0)
        @assert lo*U+100*smallδ<100*arcs[1].y<hi*U-100*smallδ
        H,D=coefficients(name,h;scaled=true)
        sign=parse(Int,levels[i+1][3])
        @assert sign*parse(Int,levels[i][3]) == -1
        checkstrip(H,D,radius,sign,moments(arcs,H))
        println(n," ",name," ",sign<0 ? "attracting" : "repelling")
        flush(stdout)
    end
end
hyper()
