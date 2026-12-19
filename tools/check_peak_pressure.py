"""Rational enclosures for the first phase-dependent term in Section 7.

In coordinates z=2*pi*x+omega, the map sends z to s*z+delta, where
delta=-(s-1)*omega is 0 or pi modulo 2*pi. At t=1/m, the matrix taking
Fourier coefficients of a trial polynomial to those of its weighted
preimage average has entries (-1)**(parity*j) c[abs(s*j-k)].

Decimal iteration only selects a test polynomial. All estimates,
including the infinite tails, strict positivity and logarithms, use
exact fractions. No pressure asymptotic enters the enclosures.
"""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import factorial


@lru_cache(None)
def coefficient(m, n, terms):
    """Partial sum and upper error for the positive Taylor series."""
    term = F(1, m**n * factorial(n))
    head = term
    for r in range(1, terms):
        term /= m * m * r * (n+r)
        head += term
    first_omitted = term / (m*m*terms*(n+terms))
    # Every successive ratio is at most 1/4 for m >= 2.
    return head, 2*first_omitted


def trial(m, s, parity, degree, terms):
    with localcontext() as ctx:
        ctx.prec = 75
        def approximate(n):
            head, _ = coefficient(m, n, terms)
            return Decimal(head.numerator) / Decimal(head.denominator)
        A = [[(-1)**(j*parity)*(approximate(abs(s*j-k)) +
                               (approximate(s*j+k) if k else Decimal(0)))
              for k in range(degree+1)] for j in range(degree+1)]
        v = [Decimal(1)] + [Decimal(0)]*degree
        for _ in range(60):
            w = [sum(a*b for a,b in zip(row,v)) for row in A]
            v = [a/w[0] for a in w]
        scale = 10**68
        return [F(round(x*scale),scale) for x in v]


def log_bounds(a, b, terms=22):
    """Use log y=2*atanh((y-1)/(y+1)) and bound the positive remainder."""
    assert 1 < a <= b < 2
    scale = 10**66
    left = F(((a-1)*scale)//(a+1),scale)
    right = F(((b-1)*scale)//(b+1)+1,scale)
    assert 0 <= left <= right < 1
    def partial(x):
        return 2*sum(x**(2*i+1)/(2*i+1) for i in range(terms))
    tail = 2*right**(2*terms+1)/((2*terms+1)*(1-right**2))
    return partial(left), partial(right)+tail


def enclose(m, s, parity, degree, terms):
    assert m >= 2 and s >= 3 and parity in (0,1) and degree >= 1 and terms >= 1
    v = trial(m, s, parity, degree, terms)
    minimum = v[0]-2*sum(map(abs,v[1:]))
    assert minimum > 0
    out = []
    error = F(0)
    for j in range(degree+1):
        hj = F(0)
        for k in range(-degree,degree+1):
            a,rem = coefficient(m,abs(s*j-k),terms)
            hj += v[abs(k)]*a
            error += (2 if j else 1)*abs(v[abs(k)])*rem
        out.append((-1)**(j*parity)*hj)
    # For omitted j with |j|>degree, the index |s*j-k| is at least K.
    # c_n <= exp(t^2)*t^n/n! <= 2*t^n/n!, and for each sign of j
    # the distinct indices give a factorial tail <= 4*t^K/K!.
    for k in range(-degree,degree+1):
        K = s*(degree+1)-abs(k)
        error += 8*abs(v[abs(k)])/ (m**K * factorial(K))
    lam = out[0]
    error += 2*sum(abs(out[j]-lam*v[j]) for j in range(1,degree+1))
    # (lambda-error/minimum) h <= L h <= (lambda+error/minimum) h.
    # Positivity, iteration and integration give bounds on exp(P).
    radius = error/minimum
    return log_bounds(lam-radius,lam+radius)


def interval(a, b, decimals=18):
    assert 0 < a <= b
    den = 10**decimals
    def fixed(k):
        return f"{k//den}.{k%den:0{decimals}d}"
    return f"[{fixed((a*den)//1)}, {fixed(-((-b*den)//1))}]"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--bases',nargs='+',type=int,default=[3,4,5,7,10])
    parser.add_argument('--m',nargs='+',type=int,default=[2,4,8,16,32,64,128])
    parser.add_argument('--degree',type=int,default=8)
    parser.add_argument('--terms',type=int,default=20)
    args = parser.parse_args()
    print("Rational enclosures, t=1/m, degree",args.degree,"Taylor terms",args.terms)
    print("s  m  s!*m^(s+1)*(P_even(1/m)-P_odd(1/m))/4, then (1-ratio)*m^2")
    for s in args.bases:
        for m in args.m:
            a,b = enclose(m,s,0,args.degree,args.terms)
            c,d = enclose(m,s,1,args.degree,args.terms)
            factor = F(factorial(s)*m**(s+1),4)
            assert a>d and b>=a and d>=c
            lo,hi = (a-d)*factor,(b-c)*factor
            print(s,m,interval(lo,hi),interval((1-hi)*m*m,(1-lo)*m*m,12),flush=True)


if __name__ == "__main__":
    main()
