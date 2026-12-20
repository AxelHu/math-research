"""Recheck the second-order and fixed-mass estimates with the standard library.

All finite certificates below use fractions. Decimal calculations challenge
the one-step identities and slack at 155 digits on a heterogeneous grid.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product


def blend(x):
    return (1 - x)**3 * (2 - x)


def certificates():
    """A degree-d polynomial identity is tested at d+1 or more rational points."""
    for i in range(11):
        x = Q(i, 10)
        t = x * (1 - x)
        assert (1 - t)**3 - (1 - x) * (1 - 2*x) == x**2 * (
            4 - 7*x + 6*x**2 - 3*x**3 + x**4)
        polynomial = 2 - 6*x + 30*x**2 - 21*x**3 + 4*x**4
        assert 4*blend(x) - 6*(1 - x) + x*(2 - x)*(8 + x) == polynomial
        assert polynomial == 1 + (1 - 3*x)**2 + x**2*(21*(1 - x) + 4*x**2)
        for j in range(11):
            b = Q(j, 10)
            a = x - b
            assert 2 - b - x - a*(2 - x) == (1 - x)*(2 - a)
            bound = 4*b*b + Q(5, 4)*a*b + x*x/3 + a*x/4 + b*b/3
            assert 6*x*x - bound == Q(65, 12)*a*a + Q(59, 6)*a*b + Q(4, 3)*b*b
    assert 2 + Q(8, 3*201) < Q(2014, 1000)
    assert 12*(Q(1, 7) + Q(1, 3*7**3)) + Q(1, 3) > Q(205, 100)
    print("Rational polynomial identities and finite counterexample passed.")


def state(d, ratios, h):
    """Return exact model variables up to the chosen Decimal precision."""
    s = d + sum(n*t for n, t in ratios)
    theta = h*s
    lam = 1/(1 + theta)
    a = lam*h
    b = a*s
    r = a + b
    H = (-d).exp()
    for n, t in ratios:
        H *= (1 - t)**n
    power2 = sum(n * (a*t)**2 for n, t in ratios)
    power3 = sum(n * (a*t)**3 for n, t in ratios)
    e = (b*b - power2)/2
    f = (b**3 - 3*b*power2 + 2*power3)/6
    A = (b - a + a*H)/2
    B = e/3 + A*(b - a + 2*A)/6
    return a, b, r, lam, H, A, B, e, f, power2


def challenge(d, ratios, h):
    a, b, r, lam, H, A, B, e, f, power2 = state(d, ratios, h)
    assert e > 0
    p = 2*(a*b + e)
    L = h*d + sum(n * (1 + h*t).ln() for n, t in ratios) + lam.ln()
    revised = [(n, t*(1 - h*(1 - t))) for n, t in ratios]
    a_next = a*lam
    s_next = d*(1 - h) + sum(n*t for n, t in revised)
    next_state = state(d*(1 - h), revised, a_next/(1 - a_next*s_next))
    a1, b1, r1, lam1, H1, A1, B1, e1, _, _ = next_state
    tol = D("1e-48")
    assert abs(r - p - r1) < tol
    assert abs(a_next - a1) < tol
    assert abs(b1 - a1 - (b - a - 2*e)) < tol
    diagonal = sum(n * (a*t)**2 * (r - a*t)**2 for n, t in ratios)
    weighted = ((b*r - power2)**2 - diagonal)/2
    assert a*r - tol <= weighted/e <= r*r + tol
    assert abs((e - e1 - (2*a + b)*e - 3*f + weighted)/e) < tol
    Pomega = a * (lam*H1 - H)
    D1 = A - A1
    assert abs((D1 - e + Pomega/2)/e) < tol
    R = L - D1 - B + B1
    rhs = L - e - b*e - f + (Pomega - a*H*e)/2 + weighted/3
    rhs += (b - a + 4*A)*Pomega/12 + (e*D1 + D1*D1)/3
    assert abs((R - rhs)/(r*r*e)) < tol
    assert 1 - tol <= 3*B/(r*A) <= 2 + tol
    assert R/(r*r*e) >= D(1)/6 - tol and R/(r*r*L) <= 6 + tol
    assert p*A/e >= b - tol
    if h == 1:
        assert L + A1 > 2*A
        return
    J = 2*(r/(1 - r) + (1 - r).ln()) / (r*r)
    t = r*(1 - r)
    for continuation in (1 + 2*t/3, J):
        delta = J - continuation
        slack = D1*(continuation + r*delta)/e + p*A1*delta/(r*e) - L/e
        assert slack >= a/(6*(2 - b)*(1 - r)) - tol


def main():
    certificates()
    with localcontext() as ctx:
        ctx.prec = 155
        ctx.Emax = 999999999999999999
        ctx.Emin = -ctx.Emax
        one = D(1)
        tiny = one/2**40
        cases = []
        for v in (tiny, D("0.002"), D("0.25"), one/2, one - tiny, one):
            for w in (tiny, D("0.01"), D("0.5"), one - tiny, one):
                for d in (D(0), tiny, D("0.75"), D(4)):
                    cases.append((d, [(1, v), (1, w)]))
            for n in (2, 3, 51, 10**6, 10**15):
                cases.append((D(0), [(n, v)]))
            cases.append((tiny, [(1, v)]))
        for d in (tiny, D("0.001"), D("0.2"), D(1), D(2), D(10), D(10)**6, D(10)**15):
            cases.append((d, []))
        hs = (tiny, D("0.00001"), D("0.1"), D("0.5"), one - tiny, one)
        for h, (d, ratios) in product(hs, cases):
            challenge(d, ratios, h)
        print(len(hs)*len(cases), "second-order and fixed-mass checks at 155 digits passed.")


if __name__ == "__main__":
    main()
