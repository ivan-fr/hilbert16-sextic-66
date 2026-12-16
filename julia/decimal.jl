function decimal(s)
    a = split(s, 'e')
    m = split(first(a), '.')
    e = length(a)==1 ? 0 : parse(Int,a[2])
    e -= length(m)==1 ? 0 : length(m[2])
    parse(BigInt, join(m)) * (big(10)//1)^e
end
