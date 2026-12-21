"""Finite checks for the two-scale addendum to preprint 230.

For the lower construction the budgets and q are all two. The script
enumerates every assignment of the switchable rows, retaining rigorous
dyadic enclosures for all square roots. It does not optimize over tables.
"""

from fractions import Fraction as Q
from itertools import accumulate, product
from math import isqrt


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def test_prefix_inequality():
    """Use A=1 and scale each ratio s by q to keep integer data."""
    levels = (0, 1, 2, 4)
    cases = 0
    for q in (2, 3, 4):
        ratios = [v**(q - 1) for v in levels]
        for d in product(range(4), repeat=4):
            sums = list(accumulate(d))
            excess = [x - cap for x, cap in zip(sums, levels)]
            b = max(excess)
            require(b >= 0, "prefix zero")
            for i, value in enumerate(excess):
                if value == b:
                    charge = sum(x*y for x, y in zip(ratios[:i+1], d[:i+1]))
                    require(sums[i]**q - b**q >= charge, (q, d, i))
            for y in range(ratios[-1] + 2):
                cost = [max(0, y - s) for s in ratios]
                lhs = sum(x*v for x, v in zip(d, cost))
                rhs = b*y + sum((levels[i] - levels[i-1])*cost[i] for i in range(1, 4))
                require(lhs <= rhs, (q, d, y))
                cases += 1
    return cases


def dyadic(exponent):
    require(exponent.denominator == 1 and exponent >= 0, exponent)
    return Q(1, 1 << int(exponent))


def root(x, bits):
    """Lower and upper rational bounds for sqrt(x), including perfect squares."""
    require(x >= 0, "negative radicand")
    numerator = x.numerator << (2 * bits)
    t = isqrt(numerator // x.denominator)
    exact = t*t*x.denominator == numerator
    require(t*t*x.denominator <= numerator < (t+1)**2*x.denominator, "square bound")
    return Q(t, 1 << bits), Q(t + int(not exact), 1 << bits)


def subsets(rows):
    for mask in range(1 << len(rows)):
        yield [row for i, row in enumerate(rows) if mask & (1 << i)]


def up(x, bits):
    """Integer ceiling in units of 2^(-bits)."""
    require(x >= 0, "negative assignment entry")
    return -((-x.numerator << bits) // x.denominator)


def inner_table(n, bits):
    eta = dyadic(n)
    kappa = 1 - dyadic(Q(n, 16))
    zetas = (Q(1, 4), Q(3, 4))
    # Effective entries of the rows with both rare tests present.
    rows = [(2*kappa*dyadic(n*z/2), 2*kappa*dyadic(n*z)) for z in zetas]
    a_lo, a_hi = root(1 - eta, bits)
    require(a_lo > sum(y for _, y in rows), "inner exclusive row")
    assignments = []
    for moved in subsets(rows):
        second = dyadic(Q(n, 2)) + sum(x for x, _ in moved)
        third = a_hi - sum(y for _, y in moved)
        if moved:
            require(second**2 + third**2 < 1, "inner optimum")
        # With no switches the exact sum is eta + (1-eta).
        assignments.append((second, third))

    low = high = Q(1)
    for z, (_, mass) in zip(zetas, rows):
        left, right = root(1 - eta + dyadic(n*(1-z)), bits)
        low += mass * (left - a_hi)
        high += mass * (right - a_lo)
    require(1 < low <= high < 2, "inner objective")
    return low, high, assignments


def outer_rows(n, m):
    """Each row gives recipient, s^2, first entry d and rare entry v."""
    eta = dyadic(n)
    for xi in (Q(1, 4), Q(3, 4)):
        for j, exponents, discount in (
            (2, (m*xi + Q(n, 4), m*xi + Q(3*n, 4)), 1 - dyadic(Q(n, 16))),
            (3, (m*xi, m*(xi-Q(1, 16))), 1 - eta**2),
        ):
            for e in exponents:
                s = dyadic(e/2)
                yield j, s*s, 2*discount*s*s, 2*discount*s


def check_table(n):
    m = 3*n*n
    bits = m + n + 96
    eta, eps = dyadic(n), dyadic(m)
    inner_lo, inner_hi, assignments = inner_table(n, bits)
    v_lo, v_hi = inner_lo**2, inner_hi**2
    a_lo = root(1 - eps*v_hi, bits)[0]
    a_hi = root(1 - eps*v_lo, bits)[1]
    rows = list(outer_rows(n, m))
    require(a_lo > sum(d for _, _, d, _ in rows), "outer exclusive row")

    # The inner mass multiplier is sqrt(eps) times its own root objective.
    factor = dyadic(Q(m, 2))*inner_hi
    inner = [(up(factor*x, bits), up(factor*y, bits)) for x, y in assignments]
    checked = 0
    for moved in subsets(rows):
        if not moved:
            # Cost = (1-eps*V') + (eps*V')*(inner assignment cost).
            checked += len(inner) - 1
            continue
        first = up(a_hi - sum(d for _, _, d, _ in moved), bits)
        second = up(sum((v for j, _, _, v in moved if j == 2), Q(0)), bits)
        third = up(sum((v for j, _, _, v in moved if j == 3), Q(0)), bits)
        for x, y in inner:
            cost = first**2 + (second + x)**2 + (third + y)**2
            require(cost < 1 << (2*bits), (n, "outer assignment"))
            checked += 1
    require(checked == 1023, "assignment count")

    l = 1 - eps
    l_lo, l_hi = root(l, bits)
    low = l_lo*a_lo + eps*v_lo
    high = l_hi*a_hi + eps*v_hi
    for j, ratio, d, _ in rows:
        weight = eps * (eta if j == 2 else 1 - eta)
        left, right = root(l + weight / ratio, bits)
        low += d * (left - l_hi)
        high += d * (right - l_lo)
    # L(eta)=8, and C*b=4 is the limiting excess for this construction.
    left = (low**2 - 1 - 8*eps) / (eps*eta)
    right = (high**2 - 1 - 8*eps) / (eps*eta)
    require(0 < left <= right and right - left < Q(1, 10**10), "precision")
    return m, checked, left, right


def decimal(x):
    return f"{x // 10**6}.{x % 10**6:06d}"


def main():
    print(f"Prefix summation checks: {test_prefix_inequality()}")
    for n in (32, 48, 64, 96):
        m, count, low, high = check_table(n)
        left = decimal(low * 10**6 // 1)
        right = decimal(-(-high * 10**6 // 1))
        print(f"n={n}, m={m}: {count} strict assignments, excess in [{left}, {right}]")


if __name__ == "__main__":
    main()
