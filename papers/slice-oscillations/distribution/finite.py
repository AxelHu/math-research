#!/usr/bin/env python3
"""Exact finite checks for the angular-window supplement to no. 194.

Two constructions of the first two families of outer projections.
The time series has no wrap-around. Endpoint terms are retained when
checking the finite correlation identity. Only the standard library is used.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import product

N = 256
BASE = 125
RADIUS = 10
DIGITS = tuple(product(range(-6, 7), repeat=2))
LAGS = (0, 1, 2, 4, 9, 13, 22, 35, 48, 61)


def turn(a, b):
    """Numerator of the direction after one inverse rotation."""
    return -117 * a + 44 * b, -44 * a - 117 * b


def centers(depth):
    """Scaled complex centers, formed before projection."""
    if depth == 1:
        return [(BASE * x, BASE * y) for x, y in DIGITS]
    return [(BASE**2 * x - 117 * u + 44 * v,
             BASE**2 * y - 44 * u - 117 * v)
            for (x, y), (u, v) in product(DIGITS, repeat=2)]


def branches(a, b, depth):
    """Project each digit before composing the real affine maps."""
    values = [a * x - b * y for x, y in DIGITS]
    if depth == 1:
        return [BASE * t for t in values]
    c, d = turn(a, b)
    second = [c * x - d * y for x, y in DIGITS]
    return [BASE**2 * t + u for t in values for u in second]


def gap_length(ordered, radius):
    width = 2 * radius
    return width + sum(min(b - a, width) for a, b in zip(ordered, ordered[1:]))


def merge_length(ordered, radius):
    left, right = ordered[0] - radius, ordered[0] + radius
    total = 0
    for z in ordered[1:]:
        if z - radius > right:
            total += right - left
            left = z - radius
        right = z + radius
    return total + right - left


def widths(depth):
    xy = centers(depth)
    assert len(xy) == len(set(xy)) == 169**depth
    scale = BASE**(N - 1 + depth)
    a, b, den = 1, 0, 1
    table = []
    for _ in range(N):
        assert a * a + b * b == den * den
        first = sorted(a * x - b * y for x, y in xy)
        second = sorted(branches(a, b, depth))
        assert first == second
        radius = RADIUS * den
        width = gap_length(first, radius)
        assert width == merge_length(second, radius)
        assert 0 < width <= 20 * den * BASE**depth
        table.append(width * (scale // (den * BASE**depth)))
        a, b = turn(a, b)
        den *= BASE
    return scale, table


def decimal(x):
    """Truncate toward zero to six decimal places without floats."""
    whole, frac = divmod(int(abs(x) * 10**6), 10**6)
    return ("-" if x < 0 else "") + f"{whole}.{frac:06d}"


def summarize(depth, scale, table):
    # g[j] / unit is the observed width minus its empirical mean.
    total = sum(table)
    g = [N * w - total for w in table]
    unit = N * scale
    assert sum(g) == 0
    squares = sum(t * t for t in g)
    variance = Fraction(squares, N * unit**2)
    assert variance > 0
    digest = sha256("".join(f"{w}\n" for w in table).encode("ascii")).hexdigest()
    print(f"depth={depth}   levels={N}   width-numerators-sha256={digest}")
    print(f"mean={decimal(Fraction(total, unit))}   variance={decimal(variance)}")
    print("lag    covariance      mean-square      endpoint correction")
    values = {}
    for k in LAGS:
        size = N - k
        denom = size * unit**2
        cross = sum(x * y for x, y in zip(g, g[k:]))
        gap = sum((x - y)**2 for x, y in zip(g, g[k:]))
        edge = sum(x * x for x in g[:k]) + sum(x * x for x in g[size:])
        c = Fraction(cross, denom)
        d = Fraction(gap, denom)
        correction = Fraction(2 * squares - edge, denom) - 2 * variance
        assert d == 2 * (variance - c) + correction
        assert k > 0 or (c == variance and d == correction == 0)
        values[k] = c
        print(f"{k:3}   {decimal(c):>11}      {decimal(d):>11}      "
              f"{decimal(correction):>11}")
    assert min(values.values()) < 0 < max(values[k] for k in LAGS if k)


if __name__ == "__main__":
    first, first_width = widths(1)
    second, second_width = widths(2)
    assert all(s * first <= f * second for f, s in zip(first_width, second_width))
    summarize(1, first, first_width)
    summarize(2, second, second_width)
    print("PASS exact projections, nested outer lengths and non-cyclic covariance identities")
