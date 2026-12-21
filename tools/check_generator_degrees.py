"""Exact finite comparisons for the addendum to preprint 172.

The chart expression F is an upper bound for the dimension.
No image dimension is inferred from numerical parametrizations.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def monomials(j, n):
    return comb(n + j - 1, j) if j >= 0 else 0


def weighted_count(degrees, b, total):
    """Coefficient of t^total in (1-t)^(-b) times the generator series."""
    counts = [monomials(j, b) for j in range(total + 1)]
    for d in degrees:
        for j in range(d, total + 1):
            counts[j] += counts[j - d]
    return counts[total] - monomials(total, b)


def by_exponents(degrees, b, total):
    result = 0
    bounds = [range(total // d + 1) for d in degrees]
    for exponents in product(*bounds):
        if any(exponents):
            weight = sum(a * d for a, d in zip(exponents, degrees))
            result += monomials(total - weight, b)
    return result


def check_chart(degrees, b, v, k, total, count):
    def a(j):
        return monomials(j, b + v) - monomials(j, b)

    u = len(degrees)
    q = monomials(total, b + u) - monomials(total, b)
    high = u * (a(total) - u) + k * u
    linear = u * (v - u) + k * q
    correction = sum(n * n for n in Counter(degrees).values())
    unequal = sum(x != y for i, x in enumerate(degrees) for y in degrees[:i])
    require(u * u - correction == 2 * unequal, degrees)
    p = Fraction(u * total - sum(degrees), u * (total - 1))
    bound = (1 - p) * high + p * linear - (Fraction(k * total, 4) - 2) * unequal
    chart = sum(a(d) for d in degrees) - correction + k * count
    case = (degrees, b, v, k, total, chart, bound)
    require(chart <= bound, case)
    interior = any(1 < d < total for d in degrees)
    if interior:
        require(chart < bound, case)
    if interior or unequal:
        require(chart < max(high, linear), case)
    else:
        require(chart == (linear if degrees[0] == 1 else high), case)
    return high == linear


def main():
    floors = 0
    for total in range(3, 65):
        for n, d in product(range(total + 1), range(1, total + 1)):
            chord = (total - d) * n + (d - 1) * (n // total)
            require((total - 1) * (n // d) <= chord, (total, n, d))
            floors += 1

    comparisons = direct = ties = 0
    for u, total in product(range(1, 6), range(3, 10)):
        for degrees in combinations_with_replacement(range(1, total + 1), u):
            for b in (1, 2, 5):
                count = weighted_count(degrees, b, total)
                if u <= 4 and total <= 7:
                    require(count == by_exponents(degrees, b, total), (degrees, b, total))
                    direct += 1
                for v, k in product((u + 1, u + 3), (u + 1, u + 4)):
                    ties += check_chart(degrees, b, v, k, total, count)
                    comparisons += 1
    print(f"One-variable floor chords verified: {floors}")
    print(f"Independent weighted monomial counts verified: {direct}")
    print(f"Chart comparisons verified: {comparisons} (endpoint ties in {ties})")


if __name__ == "__main__":
    main()
