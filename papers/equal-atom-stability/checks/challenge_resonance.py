"""Direct finite checks across the sign reversal, with no ratio recurrence.

This is an optional challenge, independent of the interval and half-line
arguments. It starts with the actual linear gap response at n=m and uses
truncated series of the shape recurrence with exact Fraction arithmetic.
"""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("run with assertions enabled")

ONE = [1,0,0,0,0,0]


def mul(x,y):
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(6)]


def powers(x,n):
    table = [ONE]
    for _ in range(n):
        table.append(mul(table[-1],x))
    return table


def raw_rows(size,sign):
    m = size
    h = [0]+[m**i for i in range(5)]
    mass = [0,1,-m,0,0,0]
    T = powers(mass,4)
    h_plus = [1]+h[1:]
    h_inv = [1]+[-(m-1)**i for i in range(5)]
    assert mul(h_plus,h_inv)==ONE
    factor = powers([1]+[-sign*t for t in h[1:]],size)
    quadratic = powers([sign*t for t in h],5)
    power_source = powers(h if sign==1 else mul(h,h_inv),5)
    reference = [Q(0)]*5
    for i in range(1,5):
        direct = Q(m*(m-1)*(m**i-(m-1)**i),i+1)
        carried = sum(T[j][i+1]*reference[j] for j in range(1,i))
        reference[i] = (direct+carried)/(i*m)

    pivot = Q((-1)**(m+1),2*m)
    values = [[Q(0)]*5 for _ in range(size+1)]
    for n in range(1,m+1):
        values[n][1] = Q(sign,2) if n==1 else Q(0)
        if n==m and sign==-1:
            values[n][1] = pivot

        # Source at degrees 0 through 5 in the leader mass.
        source = [Q(0)]*6
        if n == 1:
            first = m if sign==1 else 1-m
            start = mul(mul(h,h),h_inv)
            for j in range(2,6):
                derivative = sum(i*reference[i]*T[i-1][j-2] for i in range(1,5))
                source[j] = first*start[j]-sign*derivative
        elif n<=5:
            multiplier = Q((-1)**(n+1) if sign==1 else -1,n)
            source = [multiplier*x for x in power_source[n]]

        # k>=5 cannot contribute by degree 5.
        carried = list(source)
        for k in range(1,min(4,n//2)+1):
            t = mul(factor[n-2*k],quadratic[k])
            for i in range(1,min(4,5-k)+1):
                coeff = comb(n-k,k)*values[n-k][i]
                if not coeff:
                    continue
                terms = mul(T[i],t)
                for j in range(i+k,6):
                    carried[j] += coeff*terms[j]

        for p in range(1,5):
            mult = mul(factor[n],T[p])
            divisor = -mult[p+1]
            if p>1:
                values[n][p] = carried[p+1]/divisor
            assert carried[p+1]==divisor*values[n][p]
            for j in range(p+2,6):
                carried[j] += values[n][p]*mult[j]

    # Normalize by the actual first-order changes of (1+s)^(p-1) C1.
    for p in [3,4]:
        values[1][p] -= sign*reference[p]*(Q(p-1,m+1)+Q(1,m-1))
        if sign==-1:
            values[m][p] -= reference[p]*pivot/reference[1]
    return [row[4]/row[3] for row in values[1:]]


def check(m):
    tail = raw_rows(m,1)
    gaps = raw_rows(m,-1)
    for n,(a,b) in enumerate(zip(gaps,tail),start=1):
        if n == m:
            expected = -1 if n in (2,3) or n>=960 else 1
        else:
            expected = -1 if n in (1,2,3,5,6) else 1
        assert expected*(a-b)>0, (m,n)
    # The last ratio difference is enclosed by two rationals with a
    # fixed denominator. The bounds also document the nearest cases.
    scale = 10**8
    delta = gaps[-1]-tail[-1]
    lower = (delta*scale)//1
    assert Q(lower,scale) <= delta < Q(lower+1,scale)
    print("m",m,"all rows OK, floor(10^8 (gap - tail))",lower,flush=True)


if __name__ == "__main__":
    for size in [*range(2,13),25,128,955,956,957,958,959,960,961,1000]:
        check(size)
