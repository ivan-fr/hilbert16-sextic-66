# Independent exact gradient cover in the original (scaled) x,y coordinates.
using LinearAlgebra
include("decimal.jl")

# Half-interval Bernstein subdivision matrices with common denominator 16.
const left = BigInt[i >= j ? binomial(i,j)*2^(4-i) : 0 for i in 0:4, j in 0:4]
const right = reverse(left, dims=(1,2))
const radius = big(1024)
const windows = [("-2","-1e-9"),("1e-9",".00011"),("37.59","111")]

function initial(w)
    p,k,g,d,u,v,b = decimal.(readlines("data/params.txt")[1:7])
    H(x,y) = w^2*(x^2-b*y^2)+w*(u*x^3+v*x^2*y+y^3)-
             ((y-p*x)*(y-k*x)-d*x^2)^2-(g*x*(y-p*x))^2
    nodes = [big(i)//4 for i in 0:4]
    basis = [binomial(4,j)*t^j*(1-t)^(4-j) for t in nodes, j in 0:4]
    grid = radius .* (2 .* nodes .- 1)
    values = [H(x,y) for x in grid, y in grid]
    coeff = (basis \ values) / transpose(basis)
    @assert basis*coeff*transpose(basis) == values
    den = foldl(lcm,denominator.(coeff))
    BigInt.(coeff .* den), den
end

function cover(far)
    coeff,den = initial(far ? decimal("1e-18") : big(1)//1)
    ranges = [(decimal(lo),decimal(hi)) for (lo,hi) in
              (far ? [("-11","-.09")] : windows)]
    function visit(c,q,x,y,h,depth)
        # c/q are the Bernstein coefficients on [x,x+h] x [y,y+h].
        @assert depth < 100
        lo,hi = extrema(c)
        hi < -11*q && return 1
        edge = x == -radius || y == -radius || x+h == radius || y+h == radius
        if !edge
            all(a*q>hi || b*q<lo for (a,b) in ranges) && return 1
            if !far && hi*10^6 < -9*q && -1 < 25*x && 25*(x+h)<1 && 0<y && 25*(y+h)<3
                return 1
            end
            # The derivative coefficients are four times the forward
            # differences divided by the side length and denominator.
            inner = -10 < x && x+h < 10 && -10 < y && y+h < 10
            inverse_bound = inner ? 10^6 : 10^4
            for axis in (1,2)
                a,b = extrema(diff(c,dims=axis))
                4*max(a,-b)*inverse_bound > q*h && return 1
            end
        end
        # Boundary boxes must certify H < -11 on the boundary itself.
        step = h/2
        sum(visit(A*c*transpose(B),256*q,x+i*step,y+j*step,step,depth+1)
            for (A,i) in ((left,0),(right,1)), (B,j) in ((left,0),(right,1)))
    end
    visit(coeff,den,-radius//1,-radius//1,2*radius//1,0)
end

for far in (false,true)
    println("far=",far," exact cover leaves=",cover(far))
end
