"""Independent directed bounds for the unique crossing after the second correction.

All runtime arithmetic is integer or rational. The original shape certificates
are not needed to enclose a root; uniqueness uses the manuscript theorem.
"""
from fractions import Fraction as Q
from math import comb
from functools import cache

if not __debug__:
    raise RuntimeError("enable assertions")
DEGREE = 40
STEPS = 160
CUT = Q(1, 64)
UNIT = 10**96
RANGE = Q(3, 5)
LOG_COUNT = 285


def parameters(i):
    return (Q(1), Q(1, 2)) if i == 0 else (Q(2, 3), Q(2, 3))


def ell(i, n):
    assert n >= 1
    if i == 0:
        return Q(1, 2**(n-1))
    return Q(6*(2**(n+1)-2), (n+1)*3**(n+1))


@cache
def terminal_certificate(i):
    # Residual ell + (1-gx)*P(x-hx^2) - P(x).
    g, h = parameters(i)
    d = DEGREE
    res = [Q(0)] + [ell(i,n) for n in range(1, 2*d+2)]
    poly = []
    for k in range(d+1):
        p = res[k+1]/(g+k*h)
        poly.append(p)
        for j in range(k+1):
            q = p*comb(k,j)*(-h)**j
            res[k+j] += q
            res[k+j+1] -= g*q
        res[k] -= p
    assert all(v == 0 for v in res[:d+2])
    absolute = sum(abs(res[n])*CUT**(n-d-2) for n in range(d+2,2*d+2))
    # Omitted terms of ell have coefficients between 0 and 1.
    absolute += CUT**d/(1-CUT)
    error = absolute*CUT**(d+1)/h
    return tuple(enclose(v) for v in poly), ceil_unit(error)


def ceil_unit(x):
    return -((-x.numerator*UNIT)//x.denominator)


def enclose(x):
    q = Q(x)
    return (q.numerator*UNIT//q.denominator, ceil_unit(q))


def add(a,b):
    return (a[0]+b[0], a[1]+b[1])


def times(a,b):
    u, v = a
    x, y = b
    if min(u,x) >= 0:
        return (u*x//UNIT, -((-v*y)//UNIT))
    p = (u*x,u*y,v*x,v*y)
    return (min(p)//UNIT,-((-max(p))//UNIT))


def one_less(g,x):
    lo,hi = times(g,x)
    return (UNIT-hi, UNIT-lo)


def evaluate(coeffs,x):
    total = coeffs[-1]
    for z in reversed(coeffs[:-1]):
        total = add(times(total,x),z)
    return total


@cache
def logpoly(i):
    series = (enclose(0),) + tuple(enclose(ell(i,j)) for j in range(1,LOG_COUNT+1))
    return series, ceil_unit(RANGE**(LOG_COUNT+1)/(1-RANGE))


def evaluate_m(i,x0):
    g,h = map(enclose,parameters(i))
    x = enclose(x0)
    series, log_tail = logpoly(i)
    current,scale = enclose(0),enclose(1)
    for _ in range(STEPS):
        assert 0 < x[0] <= x[1] <= UNIT*RANGE
        y = add(evaluate(series,x),(0,log_tail))
        current = add(current,times(scale,y))
        scale = times(scale,one_less(g,x))
        x = times(x,one_less(h,x))
    assert 0 <= x[0] <= x[1] <= UNIT*CUT
    poly,err = terminal_certificate(i)
    end = add(evaluate(poly,x),(-err,err))
    return add(current,times(scale,end))


def delta(q):
    a,b=evaluate_m(0,q)
    c,d=enclose(1/(1-q/2)-q/6)
    return a-d,b-c


def main():
    digits=57
    scale=10**digits
    lo=512461615843482467479788912947230532898190513829706206116
    hi=lo+1
    assert delta(Q(lo,scale))[1]<0<delta(Q(hi,scale))[0]
    print("terminal error",terminal_certificate(0)[1])
    print(lo,delta(Q(lo,scale)))
    print(hi,delta(Q(hi,scale)))
    print("width",hi-lo,"e-",digits)


if __name__=="__main__":
    main()
