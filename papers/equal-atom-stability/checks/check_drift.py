"""Exact finite certificates for the two-term response test.

Run with Python 3.10+ and SymPy, assertions enabled. All algebra is over Q.
The plus sign is the tail. The minus sign is the gap. The gap input omits
its homogeneous correction at n=m, which is computed separately below.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb

import sympy as sy

if not __debug__:
    raise RuntimeError("run with assertions enabled")

m = sy.Symbol("m")
factor = sy.factor


@cache
def base(p):
    """Coefficient of a^p in the unnormalized reference sum."""
    source = m*(m-1)*(m**p-(m-1)**p)/(p+1)
    other = sum(comb(k,p+1-k)*(-m)**(p+1-k)*base(k) for k in range(1,p))
    return factor((source+other)/(m*p))


def source(n,p,e):
    """Coefficient of a^(p+1) in the source for D_n or Y_n."""
    if n == 1:
        first = (m if e == 1 else 1-m)*(m**p-(m-1)**p)
        second = sum(k*base(k)*comb(k-1,p-k)*(-m)**(p-k) for k in range(1,p+1))
        return first-e*second
    if n > p+1:
        return sy.S.Zero
    leading = sy.S((-1)**(n+1) if e == 1 else -1)/n
    return leading*comb(p,n-1)*(m if e == 1 else m-1)**(p+1-n)


@cache
def weight(n,e,k,i,j):
    """Coefficient left after taking out a^(i+k) in the triangular update."""
    series = sum(comb(n-2*k,l)*(-m-e)**l * sy.binomial(i+k-n,j-l)*(-m)**(j-l)
                 for l in range(min(n-2*k,j)+1))
    return comb(n-k,k)*e**k*series


@cache
def response(n,p,e):
    """Coefficient of a^p before normalization, with fixed leader mass."""
    if p == 1:
        return sy.S(e)/2 if n == 1 else sy.S.Zero
    value = source(n,p,e)
    for k in range(min(n//2,p)+1):
        for i in range(1,p+2-k):
            if k == 0 and i >= p:
                continue
            value += weight(n,e,k,i,p+1-i-k)*response(n-k,i,e)
    return factor(value/(p*m+e*n))


@cache
def regular(n,p,e):
    """Remove the first-direction variation of (1+s)^(p-1) C_1."""
    val = response(n,p,e)
    if n == 1:
        val -= e*base(p)*((p-1)/(m+1)+1/(m-1))
    return factor(e**n*val)


@cache
def homogeneous(p):
    """Leading coefficient one in the homogeneous equation at n=m."""
    if p == 1:
        return sy.S.One
    value = 0
    for i in range(1,p):
        k = p+1-i
        dual = sum(sy.binomial(m,t)*(1-m)**t*sy.binomial(i-m,k-t)*(-m)**(k-t)
                   for t in range(k+1))
        value += homogeneous(i)*sy.expand_func(dual)
    return factor(value/(m*(p-1)))


def correction(p):
    return factor(base(p)/(m*(m-1))-homogeneous(p)/(2*m))


def actual(n,p,e,size):
    val = regular(n,p,e)
    if n == size and e == -1:
        val += correction(p)
    return factor(val.subs(m,size))


@cache
def ratio(n,e):
    return factor(regular(n,4,e)/regular(n,3,e))


def target(n,e):
    return 3*(m-e)/2-3*(3*m+e)/(n-1)


def sign_on_ray(expr,low):
    """Return the sign on the whole ray m>=low by positive coefficients."""
    num, den = sy.fraction(factor(expr))

    def sign(poly):
        x = sy.Poly(poly.subs(m,m+low),m,domain=sy.QQ)
        assert x.TC() != 0
        result = sy.sign(x.TC())
        assert all(result*t >= 0 for t in x.all_coeffs())
        return int(result)
    return sign(num)*sign(den)


def check_low_rows():
    signs = []
    for n in range(1,9):
        low = max(n,3)
        for e in (1,-1):
            sign_on_ray(regular(n,3,e),low)
        delta = ratio(n,-1)-ratio(n,1)
        current = sign_on_ray(delta,low)
        signs.append(current)
        if n <= 2:
            assert current*delta.subs(m,2)>0
            assert all(regular(n,3,e).subs(m,2) != 0 for e in (1,-1))
    assert signs == [-1,-1,-1,1,-1,-1,1,1]
    print("Regular gap ratio minus tail ratio, n=1..8",signs)
    for e in (1,-1):
        for sgn in (1,-1):
            assert sign_on_ray(2*m+sgn*ratio(5,e),9)>0
        for n in range(5,9):
            assert factor((3*m+e*n)*regular(n,3,e)-(n-1)*regular(n-1,3,e)) == 0
        for n in range(6,9):
            val = ((4*m+e*n)*ratio(n,e)-(3*m+e*n)*ratio(n-1,e)-m*target(n,e))
            assert factor(val) == 0
    assert sign_on_ray(target(9,1)-ratio(8,1),9)>0
    assert sign_on_ray(1-regular(5,3,-1),9)>0
    assert sign_on_ray(regular(5,3,-1),9)>0
    print("Base bounds on the whole ray m>=9")

    n = sy.Symbol("n")
    for e in (1,-1):
        first = 3*m**2+2*e*m*n+n*(n-1)/2
        second = (-2*m-e*(n-2))*(3*m+e*n)
        third = (n-3)*(3*m+e*n)*(3*m+e*(n-1))/(2*(n-1))
        assert factor(first+second+third-m*target(n,e)) == 0
    print("Two symbolic update identities in independent variables m,n")


def check_resonance():
    h3 = (m+1)*(19*m-9)/(144*m)
    h4 = (283*m**3+63*m**2-187*m+63)/(1440*m)
    assert factor(correction(3)-h3) == 0
    assert factor(correction(4)-h4) == 0
    assert sign_on_ray(h3-1,9)>0

    signs = []
    for n in range(2,9):
        gap = actual(n,4,-1,n)/actual(n,3,-1,n)
        tail = actual(n,4,1,n)/actual(n,3,1,n)
        assert actual(n,3,-1,n) != 0
        assert actual(n,3,1,n) != 0
        signs.append(int(sy.sign(gap-tail)))
    assert signs == [-1,-1,1,1,1,1,1]
    print("Corrected gap ratio minus tail ratio, n=m=2..8",signs)

    diff = target(m,1)-h4/h3
    polynomial = m**4-955*m**3-685*m**2+340*m+99
    divisor = 5*(m-1)*(m+1)*(19*m-9)
    assert factor(diff-polynomial/divisor) == 0
    assert sign_on_ray(diff-sy.Rational(45,1000),960)>0
    lag = 14*(3*m+1)/((m-1)*(m-2))
    assert sign_on_ray(sy.Rational(44,1000)-lag,960)>0
    print("Large resonance margins 45/1000 and 44/1000, m>=960")
    assert 4000*960 < 2**(960-5)

    for i in range(956,960):
        gap = Q(int(polynomial.subs(m,i)),int(divisor.subs(m,i)))
        minorant = Q(3*(3*i+1),(i-1)*(i-2))*sum(Q(79,100)**k for k in range(1,26))
        assert Q(4*i-24,5*i-24)>Q(79,100)
        assert gap<Q(35,1000)<minorant
    print("Transition margins by the last 25 terms, 956<=m<=959")

    upper = Q(1)
    for n in range(10,81):
        upper = Q(4,5)*(upper+Q(3,(n-1)*(n-2)))
    assert upper*79*78 < 14
    assert Q(4,5)*(14*Q(80,78)+3) < 14
    print("Upper lag induction starts at index 80")


def check_triple_rows():
    for n in (1,2):
        rows = []
        for p in (3,4):
            # Convert from p_2 to Pi and undo the signed gap convention.
            mul = (-1)**n*(1 if n == 1 else -2)
            coeff = [mul*actual(n,p,-1,2),actual(n,p,1,2)]
            rows.append([2*v/3**(p-1) for v in coeff])
        det = sy.Matrix(rows).det()
        wanted = sy.Rational(29,65610) if n == 1 else -sy.Rational(2437,777600)
        assert det == wanted
        print("Three-atom rows",rows,"determinant",det)


if __name__=="__main__":
    check_low_rows()
    check_resonance()
    check_triple_rows()
