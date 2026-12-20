#!/usr/bin/env python3
"""Independent checks for Sections 1, 6 and 7. Python 3.11 or newer."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import log2


def psi(a, v):
    return a * v * (1 - v) / (1 - v + a * v)


def envelope():
    """All operations use rational numbers, including the square root choices."""
    count = 0
    for i in range(1, 16):
        root = Fraction(i, 16)
        a = root * root
        peak = a / (1 + root) ** 2
        X = 1 / (1 - a)
        assert psi(a, 1 / (1 + root)) == peak < Fraction(1, 4)
        for j in range(1, 40):
            v = Fraction(j, 40)
            r = (1 - v) / (1 - v + a * v)
            # Normalized endpoint u=1.
            lam = 1 - (1 - a) * r
            assert 1 - lam * v == r
            high_cost = lam / (1 - a)
            high_time = (1 - r) / (X - r)
            assert X - high_cost == r
            gap = 1 - v * high_time * high_cost - max(r, 1 - v * lam)
            assert gap == psi(a, v) <= peak
            for h in range(41):
                low_contact = Fraction(h, 40)
                assert min(a * v * low_contact, (1 - v) * (1 - low_contact)) <= gap
            count += 1
    print(f"Rational envelope tests: {count} pairs, 41 low-contact choices per pair.")


def integer_root(n, e):
    lo, hi = 0, 1 << ((n.bit_length() + e - 1) // e)
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if m**e <= n:
            lo = m
        else:
            hi = m
    assert lo**e <= n < hi**e
    return lo


def profile(k, root):
    """Bounds at the limiting parameter, without tuning the finite endpoint."""
    a = root**2
    v = r = 1 / (1 + root)
    lam = 1 - (1 - a) * r
    A = 2 ** (int(a * k) - 2) - 1
    m = integer_root(A**r.numerator, r.denominator)
    L = log2(A)
    J = k - L
    low = log2(m) / L
    high = k / J
    ceiling = float(1 / (1 - a))
    assert max((k + 1) / J, (log2(m) + 1) / L) < ceiling
    # Low-letter cost is positive and very small here.
    with localcontext() as ctx:
        ctx.prec = 60
        alpha = Decimal(2) ** (-Decimal(k * lam.numerator) / lam.denominator)
        assert 0 < alpha < Decimal("0.001")
    # Use -log2(1-alpha) <= 2 alpha, also when alpha underflows in binary64.
    cost_bound = max(2 * float(alpha), 1e-200)
    c = float(v)
    high_cost = float(lam) * k / J
    theta = (1 - low) / (high - low)
    B_lower = 1 - c * (theta * high_cost + (1 - theta) * cost_bound / L)
    B_upper = max(low, 1 - c * theta * high_cost) + (1 + c) / min(J, L)
    F_lower = max(low - c * cost_bound / L, 1 - c * (float(lam) + cost_bound / k))
    # Counting balanced piece maps gives at most 3^p times the grid
    # count per p separators, and there are at most 2^n compositions.
    F_upper = max(low, 1 - c * float(lam)) + (3 + c) / min(J, L)
    lower, upper = B_lower - F_upper, B_upper - F_lower
    limit = float(psi(a, v))
    assert lower < limit < upper
    print(f"{float(a):7.4f}  {k:6}   {lower:10.6f}   {upper:10.6f}   {limit:10.6f}")


def finite_levels():
    """Exact rational certificate for all initial lengths through N=8."""
    N = 8
    rho = Fraction(127, 128)
    m = 64
    s = Fraction(1, m)
    M = 2**17
    # tau < 1/(8N). Concavity gives 1-rho^s >= s(1-rho).
    assert rho ** (8 * N) > Fraction(1, 2)
    assert M % m == 0
    assert rho ** (M // m) < s * (1 - rho)
    rare = Fraction(1, M * M)
    for n in range(1, N + 1):
        time_upper = n * ((1 - rare) * Fraction(3, 2) + rare * M) / (8 * N)
        assert time_upper < Fraction(1, 4)
        assert (1 - rare)**n > Fraction(1, 2)
    print(f"Three rational maps: B_1,...,B_{N} all equal 1, stationary ceiling <= {s}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    envelope()
    finite_levels()
    print("a             k   gap lower    gap upper     limit")
    for root in (Fraction(1, 2), Fraction(3, 4), Fraction(7, 8)):
        for k in (256, 1024, 4096):
            profile(k, root)
