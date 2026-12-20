"""Exact checks for the high-order correction in the rank-two transition.

Python 3 with SymPy. Polynomial arithmetic uses rationals throughout.
These finite checks are independent of the analytic estimates.
"""
from itertools import combinations
from math import comb, prod

from sympy import QQ, Poly, Rational, Symbol, diff, expand, factorial
from sympy.polys.rings import ring


def choose(z, k):
    """Generalized binomial coefficient, including negative z."""
    if z < 0:
        return (-1)**k * comb(k-z-1, k)
    return comb(z, k)


def multiply_series(a, b, limit):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(limit+1)]


def elementary(X, k, one):
    return sum((prod(c, start=one) for c in combinations(X, k)), 0*one)


def coefficient_B(X, C, i, k, one):
    """Coefficient of w^k in (1-ws)^i C(Theta_w x), using binomial products."""
    s = sum(X)
    ans = 0*one
    for powers, value in C.items():
        monomial = value * prod((x**q for x, q in zip(X, powers)), start=one)
        row = [choose(i-sum(powers), j)*(-s)**j for j in range(k+1)]
        for x, q in zip(X, powers):
            if q:
                new = [choose(q, j)*(x-1-s)**j for j in range(k+1)]
                row = multiply_series(row, new, k)
        ans += monomial*row[k]
    return ans


def integrate_flow(X, F, j, one):
    """Expand the cleared integrand and integrate the powers of u exactly."""
    out = 0*one
    for powers, value in F.items():
        assert sum(powers) and max(powers) <= j
        row = [value*one]
        for x, d in zip(X, powers):
            factor = [x**(d+k) * (1-x)**(j-d-k) * comb(j-d, k)
                      for k in range(j-d+1)]
            new = [0*one for _ in range(len(factor)+len(row)-1)]
            for r, p in enumerate(row):
                for k, q in enumerate(factor):
                    new[r+k] += p*q
            row = new
        out += sum(p / (sum(powers)+k) for k, p in enumerate(row))
    return out


def corrections(length, order):
    R, *X = ring(",".join(f"t{i}" for i in range(length)), QQ)
    s = sum(X)
    H = prod(1-x for x in X)
    E, c3, c4 = (elementary(X, k, R.one) for k in range(2, 5))
    C = {}
    for j in range(1, order+1):
        k = j+1
        F = ((length-1)*s**k - sum((s-x)**k for x in X)) / k
        for i in range(1, j):
            F += coefficient_B(X, C[i], i, k-i, R.one)
        if j == 3:
            expected = ((s*s+s/3+R.one/3)*E+(7*s/3+1)*c3+5*c4/3+E*E/2
                        + H*((3*s-1)*E/4+c3/2)+H*H*E/6)
            assert F == expected
        C[j] = integrate_flow(X, F, j, R.one)
        assert max((max(p) for p in C[j]), default=0) <= j
        # Differentiate with the generator instead of integrating a second time.
        D = sum(x*(1-x)*C[j].diff(x) for x in X)
        assert j*s*C[j]+D == F
        if j == 1:
            assert C[j] == (s-1+H)/2
        if j == 2:
            assert C[j] == (s-1)**2/6 + E/3 + H*(s-1)/4 + H*H/12
    print(f"ratios={length}, orders=1..{order}, terms={[len(c) for c in C.values()]}")
    return C


def variation():
    u = Symbol("u")
    h = u**2
    # Each summand is coefficient * u^power * h^(r) h^(s) h^(t).
    terms = [(36, 3, (1, 1, 2)), (12, 2, (0, 1, 2)),
             (12, 1, (0, 0, 2)), (28, 3, (0, 1, 3)),
             (12, 2, (0, 0, 3)), (5, 3, (0, 0, 4)), (9, 3, (0, 2, 2))]
    constants = []
    for coefficient, power, orders in terms:
        adjoint = 0
        for i, r in enumerate(orders):
            remaining = prod(diff(h, u, t) for j, t in enumerate(orders) if j != i)
            adjoint += (-1)**r*diff(coefficient*u**power*remaining, u, r)
        constants.append(expand(adjoint/u**3))
    assert constants == [1728, 432, 288, -6720, -1440, 4200, 756]
    assert sum(constants) == -756
    print("third coefficient, variation coefficients times 72 =", constants)


def mass_series(C, kmax):
    """Independent Taylor expansion using the two OTHER masses x,y, not ratios.

    The updates are (a,x,y) -> (a(1-x-y), x(1-a-y), y(1-a-x)).
    The increment is log(1-x)+log(1-y)-log(1-x-y).
    Compare all calculated coefficients with the ratio formula.
    """
    from sympy import binomial, cancel, series

    a = Symbol("a")
    W = {}
    checked = 0
    for k in range(2, kmax+1):
        for i in range(1, k):
            j = k-i
            value = binomial(k, i)/k
            for (p, q), c in W.items():
                if p > i or q > j:
                    continue
                # Expand (1-a-y)^p(1-a-x)^q, then shift a to a(1-x-y).
                for r in range(min(p, j-q)+1):
                    for s in range(min(q, i-p)+1):
                        dx, dy = i-p-s, j-q-r
                        order = dx+dy
                        value += (binomial(p, r)*binomial(q, s)
                                  * (-1)**(r+s)*(1-a)**(p+q-r-s)
                                  * (-a)**order * diff(c, a, order)
                                  / (factorial(dx)*factorial(dy)))
            W[i, j] = cancel(value/(1-(1-a)**k))
            polynomial = series(a**k*W[i, j], a, 0, len(C)+1).removeO().expand()
            for order, correction in C.items():
                u = correction.get((i, j), QQ.zero)
                assert polynomial.coeff(a, order) == QQ.to_sympy(u)
                checked += 1
    print("independent normalized/mass-series coefficient comparisons =", checked)


def cubic_integral(h):
    """Clear the denominators in I_3 F_3 and integrate the resulting polynomial."""
    u = h.gens[0]
    H = h.eval(0)
    s, e, c3, c4 = [Poly(u**j/factorial(j), u, domain=QQ) * h.diff((u, j))
                    for j in range(1, 5)]
    # 12 * h(u)^3 * F_3(T_u x).
    numerator = ((12*s**2+4*s*h+4*h**2)*e + (28*s*h+12*h**2)*c3
                 + 20*h**2*c4 + 6*h*e**2
                 + H*(3*(3*s-h)*e+6*h*c3) + 2*H**2*e)
    assert numerator.eval(0) == 0
    return sum(c/(12*k) for (k,), c in numerator.terms())


def two_laws():
    u = Symbol("u")
    base = prod((u+i)/(1+i) for i in range(1, 9))
    change = u**4*(1-u)**4/2**50
    p, q = [Poly(base+sign*change, u, domain=QQ) for sign in [-1, 1]]
    for h in [p, q]:
        assert h.degree() == 8 and h.eval(1) == 1
        for i in range(1, 9):
            assert h.eval(-i-Rational(1, 2))*h.eval(-i+Rational(1, 2)) < 0
    for j in range(4):
        for u0 in [0, 1]:
            assert p.diff((u, j)).eval(u0) == q.diff((u, j)).eval(u0)
    gap = cubic_integral(q) - cubic_integral(p)
    assert gap != 0
    print("R=3, eight negative roots each, matching endpoint jets, exact C3 difference =", gap)


if __name__ == "__main__":
    corrections(1, 5)
    C = corrections(2, 6)
    corrections(3, 4)
    corrections(4, 3)
    variation()
    two_laws()
    mass_series(C, 5)
