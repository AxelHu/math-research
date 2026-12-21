"""Certified pair phases for x' = x(1-x), using rational bounds only.

The polynomial correction and its tail bound are additional paper-level
estimates. The Lean file PairPhase.lean verifies the coarser 2*x enclosure.
"""
from fractions import Fraction as Q
from math import comb

DIGITS = 50
GRID = 10**100
DEPTH = 1024
DEGREE = 18


def ceil_div(a, b):
    return -((-a) // b)


def step_bounds(x, depth):
    """Enclose a whole orbit by outward rounding at a fixed precision."""
    a = (x.numerator * GRID) // x.denominator
    b = ceil_div(x.numerator * GRID, x.denominator)
    for _ in range(depth):
        assert 0 < a <= b <= GRID // 2
        a = a * (GRID - a) // GRID
        b = ceil_div(b * (GRID - b), GRID)
    return Q(a, GRID), Q(b, GRID)


def small_log(y, terms=80):
    """Enclose log y for 1 <= y <= 2, using the series in (y-1)/(y+1)."""
    assert 1 <= y <= 2
    z = (y - 1) / (y + 1)
    z2 = z * z
    power = z
    total = Q()
    for i in range(terms):
        total += 2 * power / (2 * i + 1)
        power *= z2
    tail = 2 * power / ((2 * terms + 1) * (1 - z2))
    return total, total + tail


def log_bounds(x):
    assert 0 < x <= 1
    exponent = 0
    while x < 1:
        x *= 2
        exponent += 1
    a, b = small_log(x)
    c, d = small_log(Q(2))
    return a - exponent * d, b - exponent * c


def correction(m):
    """Cancel the coefficients of F(x-x^2)-F(x)-1 through degree m+1."""
    poly = [Q()] * (m + 1)

    def coefficient(j):
        return Q(j - 1, j) + sum(
            poly[i] * (-1) ** (j - i) * comb(i, j - i)
            for i in range((j + 1) // 2, min(j, m + 1))
        )

    for j in range(2, m + 2):
        poly[j - 1] = coefficient(j) / (j - 1)
        assert coefficient(j) == 0
    # Above 2*m the coefficients are (j-1)/j < 1.
    majorant = sum(abs(coefficient(j)) / 2 ** (j - m - 2)
                    for j in range(m + 2, 2 * m + 1)) + Q(2, 2 ** (m - 1))
    return poly, majorant


def signed_eval(poly, a, b):
    lo = hi = Q()
    for i, value in enumerate(poly):
        ends = value * a**i, value * b**i
        lo += min(ends)
        hi += max(ends)
    return lo, hi


def phase_bounds(x0, depth, m):
    a, b = step_bounds(x0, depth)
    lo = 1 / b + log_bounds(a)[0] - depth
    hi = 1 / a + log_bounds(b)[1] - depth
    poly, majorant = correction(m)
    p_lo, p_hi = signed_eval(poly, a, b)
    tail = majorant * b ** (m + 1)
    left, right = lo + p_lo - tail, hi + p_hi + tail
    assert lo <= left <= right <= hi + 2 * b
    return left, right


def decimal(ticks):
    prefix = "-" if ticks < 0 else ""
    integer, decimal_part = divmod(abs(ticks), 10**DIGITS)
    return f"{prefix}{integer}.{decimal_part:0{DIGITS}d}"


def main():
    poly, _ = correction(DEGREE)
    assert poly[1:4] == [Q(1, 2), Q(1, 3), Q(13, 36)]
    print(f"Depth {DEPTH}, polynomial degree {DEGREE}, grid 10^-100")
    intervals = {}
    for x in (Q(1, 2), Q(1, 4), Q(3, 16), Q(2, 9)):
        a, b = phase_bounds(x, DEPTH, DEGREE)
        c, d = phase_bounds(x, 2 * DEPTH, DEGREE)
        assert max(a, c) <= min(b, d)
        c, d = max(a, c), min(b, d)
        lo = (c.numerator * 10**DIGITS) // c.denominator
        hi = ceil_div(d.numerator * 10**DIGITS, d.denominator)
        assert hi - lo <= 2
        intervals[x] = c, d
        print(f"x_0 = {x}, phase after intersecting two valid bounds")
        print(f"[{decimal(lo)}, {decimal(hi)}]")

    for x in (Q(1, 2), Q(1, 4)):
        a, b = intervals[x]
        c, d = intervals[x * (1-x)]
        assert max(a + 1, c) <= min(b + 1, d)
    print("The two successive unit shifts agree.")


if __name__ == "__main__":
    main()
