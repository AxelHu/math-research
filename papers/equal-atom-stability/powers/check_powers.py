"""Exact low coefficients and all-index identities in the power test.

The low coefficients use the weighted triangular transport equation
(p*s - D) C_p = F_p. Here D is the vector field of the shape update.
No orbit discretization or floating-point comparison is used.
"""

from fractions import Fraction
from math import comb
from sympy import (
    Matrix,
    Poly,
    Rational as Q,
    S,
    binomial,
    diff,
    expand,
    expand_func,
    factor,
    hessian,
    symbols,
)

if not __debug__:
    raise RuntimeError("run with assertions enabled")

u, q, Z, B, C = symbols("u q Z B C")
ell, t, f, w = symbols("ell t f w")
variables = (u, q, Z, B, C)
weights = (1, 1, 2, 3, 4)
first = (u - u**2, -q + Z, 2 * (-Z + B), 3 * (-B + C), -4 * C)
second = (0, 0, Z - 2 * B + C, 3 * (B - 2 * C), 6 * C)
s = 1 - u + q


def weight(monomial):
    return sum(e * a for e, a in zip(monomial, weights))


def term(monomial):
    value = S.One
    for x, k in zip(variables, monomial):
        value *= x**k
    return value


def cut(expression, degree):
    return sum(
        a * term(p)
        for p, a in Poly(expression, *variables).terms()
        if weight(p) <= degree
    )


def flow(expression):
    return sum(v * diff(expression, x) for x, v in zip(variables, first))


def second_step(expression):
    linear = sum(a * diff(expression, x) for a, x in zip(second, variables))
    mixed = sum(
        a * b * diff(expression, x, y)
        for a, x in zip(first, variables)
        for b, y in zip(first, variables)
    )
    return linear + mixed / 2


def solve_transport(p, source, order):
    coeff = S.Zero
    for n in range(1, order + 1):
        residual = cut(source - p * s * coeff + flow(coeff), order)
        for mon, val in Poly(residual, *variables).terms():
            if weight(mon) != n or val == 0:
                continue
            assert n > mon[0]  # At least one tail factor.
            divisor = p + n - 2 * mon[0]
            assert divisor > 0
            coeff += val * term(mon) / divisor
    assert cut(source - p * s * coeff + flow(coeff), order) == 0
    return coeff


def cubic_form(P, s1, e2, e3, e4, H):
    return (
        e2
        * (s1**2 + s1 * P / 3 + P**2 / 3 + e2 * P / 2 + H * (3 * s1 - P) / 4 + H**2 / 6)
        + e3 * P * (7 * s1 / 3 + P + H / 2)
        + 5 * e4 * P**2 / 3
    )


def normalize(coeff, denom, order):
    substitution = {
        u: w * u,
        q: w * q,
        Z: w**2 * q * ell,
        B: w**3 * q * t,
        C: w**4 * q * f,
    }
    top = Poly(coeff.subs(substitution, simultaneous=True), w)
    bottom = Poly(denom.subs(substitution, simultaneous=True), w)
    assert top.nth(0) == bottom.nth(0) == 0
    out = []
    for j in range(order + 1):
        used = sum(out[i] * bottom.nth(j + 1 - i) for i in range(j))
        out.append(factor((top.nth(j + 1) - used) / bottom.nth(1)))
    return out


def low_coefficients():
    e2 = (q**2 - Z) / 2
    e3 = (q**3 - 3 * q * Z + 2 * B) / 6
    e4 = (q**4 - 6 * q**2 * Z + 3 * Z**2 + 8 * q * B - 6 * C) / 24
    H = u * (1 - q + e2 - e3)
    E = (1 - u) * q + e2
    G = (1 - u) * e2 + e3
    U = (1 - u) * e3 + e4
    C1 = (s - 1 + H) / 2
    F3 = cut(cubic_form(S.One, s, E, G, U, H), 4)
    C3 = solve_transport(3, F3, 4)

    # The four contributions to [a^5] of L plus the first three terms
    # evaluated after the update. Only shape weights up to three remain.
    log5 = s**3 * E + 3 * s**2 * G + 3 * s * U - E * (s * E + G)
    c1_4 = H * (s**2 * E + 2 * s * G + U) / 2
    c2_3 = H * ((s - 1) * (s * E + G) - 2 * E**2) / 4 + H**2 * (s * E + G) / 6
    c3_2 = 3 * s**2 * C3 - 2 * s * flow(C3) + second_step(C3)
    F4 = cut(log5 + c1_4 + c2_3 + c3_2, 3)
    C4 = solve_transport(4, F4, 3)
    a = normalize(C3, (1 + s) ** 2 * C1, 3)
    b = normalize(C4, (1 + s) ** 3 * C1, 2)
    assert a[0] == Q(5, 24) and b[0] == Q(37, 240)
    assert expand(120 * a[1] - (5 * u + 24 * q - 25 * ell)) == 0
    assert expand(160 * b[1] - (3 * u + 39 * q - 37 * ell)) == 0
    assert (
        expand(
            1440 * a[2]
            - (
                100 * t
                + 6 * ell * q
                - 180 * ell * u
                - 97 * q**2
                + 117 * q * u
                + 15 * u**2
            )
        )
        == 0
    )
    assert (
        expand(
            2880 * b[2]
            - (
                444 * t
                - 369 * ell * q
                - 387 * ell * u
                - 126 * q**2
                + 396 * q * u
                - 20 * u**2
            )
        )
        == 0
    )
    assert (
        expand(
            10080 * a[3]
            - (
                (-628 * q + 2100 * u) * t
                - 54 * ell**2 * q
                - 1050 * ell**2 * u
                + 483 * ell * q**2
                + 252 * ell * q * u
                - 735 * ell * u**2
                + 157 * q**3
                - 1302 * q**2 * u
                + 651 * q * u**2
            )
        )
        == 0
    )
    for name, h in zip(("a1", "b1", "a2", "b2", "a3"), (a[1], b[1], a[2], b[2], a[3])):
        print(name, h)
    return a, b


def midpoint(a, b):
    v = (Q(87, 123), Q(110, 123), S.One)
    x = (u, q, ell)

    def derivative(expr):
        return sum(diff(expr, j) * step for j, step in zip(x, v))

    assert derivative(a[1]) == derivative(b[1]) == 0
    assert Matrix([a[1], b[1]]).jacobian(x).rank() == 2
    assert diff(a[2], t) == Q(5, 72)
    slope = -derivative(a[2]) / diff(a[2], t)

    def tangent(expr):
        return factor(derivative(expr) + slope * diff(expr, t))

    def shift(expr, h):
        rules = {j: j + h * step for j, step in zip(x, v)}
        rules[t] = t + h * slope
        return expr.subs(rules, simultaneous=True)

    d = symbols("d")

    def central(expr):
        return factor((shift(expr, d) - shift(expr, -d)) / (2 * d))

    linear_test = tangent(b[2])
    cubic_test = tangent(a[3])
    assert central(a[2]) == 0
    assert expand(central(b[2]) - linear_test) == 0
    assert expand(2952000 * linear_test - (-63825 * ell + 63526 * q + 183745 * u)) == 0
    assert (
        expand(
            30996000 * cubic_test
            - (
                2840500 * t
                - 2432250 * ell**2
                + 517500 * ell * q
                - 1086750 * ell * u
                - 1687786 * q**2
                + 872205 * q * u
                + 3026625 * u**2
            )
        )
        == 0
    )
    remainder = factor((central(a[3]) - cubic_test) / d**2 + diff(cubic_test, t) * v[1])
    assert remainder == -Q(6372827, 535929696)
    assert Q(63825 - 63526, 183745) < Q(1, 500)
    margin = 1687786 - Q(3358000**2, 4 * 2432250) - Q(872205, 500) - Q(3026625, 500**2)
    assert margin > Q(30996000, 60)
    y = symbols("y")
    reduced = expand(
        8 * 30996000 * cubic_test.subs(t, q * ell).subs(ell, (3 * q + 8 * u + y) / 4)
    )
    assert reduced == (
        -1216125 * y**2
        - 580750 * y * q
        - 21631500 * y * u
        - 4299413 * q**2
        - 4188860 * q * u
        - 71007000 * u**2
    )
    print("I", linear_test)
    print("J", cubic_test)
    print("midpoint correction", remainder, "positive margin", margin - Q(30996000, 60))


def high_moments():
    a = symbols("a")
    p = symbols("p0:5")
    H = symbols("H")
    coords = (*p, H)
    form = cubic_form(*p, H)
    at_one = dict(zip(coords, (1, 1, 0, 0, 0, 0)))

    def vector(i, constant=0):
        return Matrix([expand_func(binomial(i, j)) for j in range(5)] + [constant])

    gradient = Matrix([diff(form, x).subs(at_one) for x in coords])
    hess = hessian(form, coords).subs(at_one)
    assert gradient[5] == 0
    linear = factor(gradient.dot(vector(a)) / (a + 2))
    assert expand(linear - 5 * a * (a - 1) * (a + 1) / 72) == 0
    for j in range(3):
        poly = factor((vector(j, int(j == 0)).T * hess * vector(a))[0])
        assert Poly(poly, a).degree() <= 4
        rem = poly.subs(a, -j - 1)
        assert rem in [0, -6] and rem == (-6 if j == 2 else 0)
        print("B", j, poly, "remainder", rem)


def signs(bound):
    # h[n] = 2^n [x^n] M(-x)
    h = [Fraction(1)]
    for n in range(1, bound + 1):
        prior = sum(
            (comb(i, n + 1 - i) + 2 * comb(i, n - i)) * h[i]
            for i in range((n + 1) // 2, n)
        )
        h.append((Fraction(2 * (-1) ** n) - prior) / (n + 2))
    assert h[1:4] == [Fraction(-2, 3), Fraction(5, 6), Fraction(-37, 30)]
    assert all(h)
    exceptional = [k for k in range(3, bound - 1) if h[k + 2] < 0]
    for n in range(3, bound // 2 + 1):
        assert min(h[n : 2 * n]) < 0 and max(h[n : 2 * n + 1]) > 0
    print("Exceptional reciprocals through", bound - 2, exceptional)


if __name__ == "__main__":
    aa, bb = low_coefficients()
    midpoint(aa, bb)
    high_moments()
    signs(60)
