"""Rational certificates for the lower envelope at prescribed internal mass.

Python >=3.10 with SymPy. All numbers deciding inequalities are exact.
Run without -O. No sampling, fitted values or input data are read at runtime.
"""
from math import comb, lcm, prod
from sympy import QQ as Q
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("assertions must be enabled")

R, X, Y, Z = ring("X Y Z", Q)
EPS = Q(1, 10**8)
P0 = (
    2083333333333375, 1541666666634167, 1190972226342317, 894841068799686,
    610310029615043, 335918622359944, 98268437220073, -66674432848877,
    -104099199109676, -36138061357634, -47785440006925, 574096452438952,
    -625769238274228, 219906128014800,
)
P1 = (
    2037037037037893, 1574074073403595, 1333333420053340, 1138541556268547,
    908894783888763, 602808412942069, 251611814678286, -247063855973621,
    211320007179848, -1757869386001856, 3154421839058041, -1478109572048294,
    -466910988006769, 482069320329485,
)


def polynomial(x, index):
    coeffs = P0 if index == 0 else P1
    series = R.zero
    for p in reversed(coeffs):
        series = series*x + p
    return 1 + x/3 + x*x*series/10**16


def exact_quotient(p, factor):
    q, rem = p.div(factor)
    assert not rem and q*factor == p
    return q


def normalized_numerators(poly, degrees):
    """Tensor-product Bernstein transform, with positive denominators suppressed."""
    denom = lcm(*(int(c.denominator) for c in poly.values()))
    values = {key: int(c.numerator)*(denom//int(c.denominator)) for key,c in poly.items()}
    for axis,n in enumerate(degrees):
        if not n:
            continue
        out = {}
        for key, value in values.items():
            i = key[axis]
            for j in range(i, n+1):
                index = key[:axis] + (j,) + key[axis+1:]
                out[index] = out.get(index,0) + value*comb(n-i,j-i)
        values = out
    return values


def certify(label, poly, *, strict=True, elevate=(0,0,0)):
    assert poly and all(v >= 0 for v in elevate)
    degrees = tuple(a+b for a,b in zip(poly.degrees(), elevate))
    values = normalized_numerators(poly,degrees)
    count = prod(k+1 for k in degrees)
    if strict:
        assert len(values) == count, (label,"missing coefficient",degrees,len(values))
    nonpositive = [k for k,v in values.items() if v < 0 or (strict and v == 0)]
    assert not nonpositive, (label, degrees, len(nonpositive), nonpositive[:4])
    print(f"{label}: {count} coefficients {degrees} passed")


def interval(poly, lo, hi):
    assert lo < hi
    return poly.compose(X, lo + (hi-lo)*X)


def endpoints():
    """Verify both polynomial approximations and the shape estimates."""
    x = X
    half = Q(1,2)
    for i in (0,1):
        b = Q(1) if i == 0 else Q(2,3)
        c = Q(1,2) if i == 0 else Q(2,3)
        v = polynomial(x,i)
        t = x*(1-c*x)
        res = x*((1-b*x)*polynomial(t,i)-v)
        if i == 0:
            # derivative of x^2/(1-x/2)
            den, num = (1-x/2)**2, 2*x-x*x/2
        else:
            # derivative of 6 log((1-x/3)^2/(1-2x/3))
            den, num = (3-x)*(3-2*x), 12*x
        derivative = exact_quotient(res.diff(x)*den + num, x**3)
        for sign in (-1,1):
            p = 4*EPS*den/5 + sign*derivative
            certify(f"residual derivative {i} {sign}", interval(p,0,half))
        low = exact_quotient(v-1-x/3-2*EPS*x*x,x*x)
        high = exact_quotient(1-(1-x/2)*(v+2*EPS*x*x+x*x/60), x)
        slope = v.diff(x)
        derivative_low = slope-6*EPS*x-Q(1,4)
        derivative_high = exact_quotient(1-3*(1-3*x/4)**2*(slope+6*EPS*x+x*x/240), x)
        for name, p in (("value lower",low),("value upper",high),
                        ("slope lower",derivative_low),("slope upper",derivative_high)):
            certify(f"{name} {i}",interval(p,0,half))
    gap = polynomial(x,1)-polynomial(x,0)
    for sign in (-1,1):
        p = exact_quotient((Q(1,120)-4*EPS)*x*x+sign*gap,x*x)
        certify(f"small gap {sign}",interval(p,0,half))
    left = Q(353397,10**6)
    right = Q(353401,10**6)
    certify("negative initial gap",interval(exact_quotient(-gap-4*EPS*x*x,x*x),0,left))
    certify("increasing gap",interval(gap.diff(x)-12*EPS*x,left,half))
    certify("positive gap by upper endpoint",interval(gap-4*EPS*x*x,right,half))

    # For 1/2 <= x <= 1 the first future iterate lies in [0,1/2].
    t = x*(1-x/2)
    vden = 3*(1-3*x/4)**2
    tden = 3*(1-3*t/4)**2
    difference = ((1-x/2)**2*tden - vden*tden
                  + (1-x/2)**2*vden*((1+t/3)*tden-(1-x)**2))
    certify("large g0 slope upper",interval(difference,half,1))
    certify("large g0 slope lower",interval(1-t/2-(1-x/2)**2,half,1))
    num1,den1 = log_polynomial(x,R.one)
    z = x*(1-2*x/3)
    value0 = polynomial(t,0)+2*EPS*t*t
    value1 = polynomial(z,1)-2*EPS*z*z
    p = (num1*(1-x/2)-x*den1
         + (1-x/2)*den1*((1-2*x/3)*value1-(1-x)*value0))
    certify("positive large gap",interval(p,half,1))


def log_polynomial(r,t):
    """Lower approximation of 2 log(1+X)/(r*u), u=t/3."""
    u = t/3
    num = r*r*u*(1-u)
    den = 2*(2-r*(1+u))+num
    series = sum((num**(2*i)*den**(10-2*i)/(2*i+1) for i in range(6)),R.zero)
    return 4*r*(1-u)*series,den**11


def shape_reduction():
    """Certify the reductions in the diagonal loss and the first correction."""
    a = X
    x = (1+a)**2/4
    d = 3*(1-3*x/4)**2
    p = (Q(1,2)+a)*d - (1-a)*(1-x/2)*(1+x*d/60)
    certify("diagonal derivative",p)
    b = X
    p = 3*(1-9*b*(1-b)/8)**2 - (2-2*b+b*b)
    certify("small leader derivative",p,elevate=(12,0,0))
    r = X
    y = (1+2*Y)/3
    a,b = r*y,r*(1-y)
    w = b*b*Z/2
    x = r-2*a*b-2*w
    lam = 1-b
    p = 1-r+w
    q = p-a*(1-r)
    d = 3*(1-3*x/4)**2
    test = (p*d+(lam+w)*((x/3-3*(lam+q)/20)*d-2*q))
    certify("large leader derivative",test)

    # The edge with y <= 1/3, z=1-y, u=1-2*y.
    v = (2+Y)/3
    b = r*v
    lam = 1-b
    w = b*r*(2*v-1)/2
    x = r*lam
    d = 3*(1-3*x/4)**2
    p = (1-b*b/2)*d - lam*(lam+w)*(d+x*(1-3*x/4)+x)
    certify("small leader edge", exact_quotient(p,r))


def middle_edge():
    """Verify the interpolating comparison after cancelling both endpoint equations."""
    r,t = X,Y
    u = t/3
    w = t+t*(1-t)*(1-2*r)
    sigma = 1-r*(1-u)
    rho = 1-r*(1+2*u-3*u*u)/2
    x = r*rho
    x0,x1 = r*(1-r/2),r*(1-2*r/3)
    a0,a1 = 1-r,1-2*r/3
    v = t*sigma
    wp_num = v*rho+v*(rho-v)*(1-2*x)
    num,den = log_polynomial(r,t)
    num1,den1 = log_polynomial(r,R.one)
    den0 = 1-r/2
    core = sigma*((rho**2-wp_num)*polynomial(x,0)+wp_num*polynomial(x,1))
    core -= rho**2*((1-w)*a0*polynomial(x0,0)+w*a1*polynomial(x1,1))
    core -= rho**2*r**3*t*(1-t)/1000
    value = core*den0*den1*den
    value += rho**2*(num*den0*den1-(1-w)*r*den1*den-w*num1*den0*den)
    reduced = exact_quotient(value,r**3*t*(1-t))
    certify("middle edge",reduced)


if __name__ == "__main__":
    endpoints()
    shape_reduction()
    middle_edge()
