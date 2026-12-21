"""Generate rational interval bounds for check_height_period.cpp on standard output."""

from fractions import Fraction as Q
from math import comb

# The positive real root of 256*x^4-1085*x^3-572*x^2+270*x+210.
LOW = Q("4.66100888999")
HIGH = Q("4.66100889001")

DIM = 21
MESH = 1 << 35
ARCS = [(Q(0), Q(19, 25)), (Q(19, 25), Q(7, 8)), (Q(7, 8), Q(1))]


def chebyshev_on_arc(left, right):
    """Bernstein coefficients in degree DIM of T_k(left + (right-left)t)."""
    polys = [[Q(1)], [left, right - left]]
    while len(polys) <= DIM:
        z = [Q(0)] * (len(polys) + 1)
        for j, c in enumerate(polys[-1]):
            z[j] += 2 * left * c
            z[j + 1] += 2 * (right - left) * c
        for j, c in enumerate(polys[-2]):
            z[j] -= c
        polys.append(z)
    return [
        [
            sum(c * Q(comb(i, j), comb(DIM, j)) for j, c in enumerate(row) if j <= i)
            for i in range(DIM + 1)
        ]
        for row in polys
    ]


def bounds(multiplier):
    left_mu = 256 * LOW / multiplier
    right_mu = 256 * HIGH / multiplier
    assert 4 < left_mu < right_mu
    for arc, (left, right) in enumerate(ARCS):
        T = chebyshev_on_arc(left, right)
        for i in range(DIM + 1):
            for k in range(DIM + 1):
                lo, hi = sorted([T[k][i] / left_mu**k, T[k][i] / right_mu**k])
                factor = Q(1)
                if arc == 2 or (arc == 1 and k <= 2):
                    factor = (k + 1) * (1 - T[2][i]) / 2
                # Here (1 - T_2)/2 = 1 - x^2 has nonnegative Bernstein
                # coefficients. The loss is largest at the lower endpoint.
                loss = 2 * factor / ((left_mu**2 - 1) * left_mu**k)
                assert 0 <= loss < 100 and -100 < lo <= hi < 100
                print(lo * MESH // 1, -(-hi * MESH // 1), -(-loss * MESH // 1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    def poly(x):
        return 256*x**4 - 1085*x**3 - 572*x**2 + 270*x + 210

    assert poly(LOW) < 0 < poly(HIGH)
    assert Q("10.60652936")**3 < 256*LOW < 256*HIGH < Q("10.60652938")**3
    for p in [256, 128, 64]:
        bounds(p)
