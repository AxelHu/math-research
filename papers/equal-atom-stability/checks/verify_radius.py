"""Finite rational certificate for the first Borel singularities.

The recurrence is applied backwards once, to the linear functional
extracting g_N. No floating point or external packages are used.
"""
from fractions import Fraction as F
from math import comb, factorial, lcm


def scaled_polynomial(n):
    """Return D and D times the coefficients of g_n in increasing powers."""
    scale = factorial(n) * lcm(*range(1, n + 3))
    response = [0] * (n + 1)
    response[n] = scale
    for i in range(n - 1, -1, -1):
        total = 0
        for k in range(1, min(i, n - i) + 1):
            term = comb(i + 1, k + 1) * response[i + k]
            total += term if k % 2 else -term
        value, rem = divmod(total, i + 1)
        assert rem == 0
        response[i] = value

    coefficients = [0] * (n + 1)
    cumulative = 0
    for i in range(n, -1, -1):
        value, rem = divmod(2 * response[i], i + 2)
        assert rem == 0
        cumulative += value
        coefficients[i] = cumulative
    return scale, coefficients


def direct(n, rho):
    """Independently compare the original recurrence at small orders."""
    g = []
    for j in range(n + 1):
        rhs = 2 * sum(rho**k for k in range(j + 1))
        for i in range(j):
            d = j + 1 - i
            multiplier = comb(i, d) + 2 * comb(i, d - 1)
            rhs += (-1)**d * multiplier * g[i]
        g.append(rhs / (j + 2))
    return g[n]


def verify():
    for n in range(17):
        scale, coefficients = scaled_polynomial(n)
        for rho in (F(0), F(1, 3), F(1, 2), F(1)):
            value = sum(c * rho**i for i, c in enumerate(coefficients)) / scale
            assert value == direct(n, rho)
    print("Forward and transposed recurrences agree through order 16")

    n = 1024
    scale, coefficients = scaled_polynomial(n)
    # For 0 <= rho <= 1 this majorizes every value of D*g_n(rho).
    upper = coefficients[0] + sum(max(c, 0) for c in coefficients[1:])
    assert upper < 0
    assert (-upper) * 7**n > scale * factorial(n + 1)
    assert 7**n * 11**450 < 4**450 * 11**n
    print("Uniform upper bound g_1024(rho) < -1025! / 7^1024")
    print("Cauchy comparison (11/4)^450 / 11^1024 < 1 / 7^1024")
    print("PASS")


if __name__ == "__main__":
    verify()
