#!/usr/bin/env python3
"""Exact checks for the scalar bounds in the chain dimension supplement."""

from fractions import Fraction
from math import prod


THRESHOLDS = {
    2: 7, 3: 11, 4: 15, 5: 20, 6: 25, 7: 30, 8: 35,
    9: 40, 10: 45, 11: 51, 12: 56, 13: 62, 14: 68, 15: 73,
}


def bounds(d, n):
    m = 2 * d + 1
    x = Fraction(m - 2, m) ** n
    r = d + 1 - d * x
    v = x * (d + 2 / (1 - x)) / ((d + 1) * r)
    delta = (1 - 2 * d * x / ((m - 2) * r)) ** 2 / (2 * m * m)
    return r, v, delta


def check_regular_range(d, threshold):
    m = 2 * d + 1
    r, v, delta = bounds(d, threshold)
    assert v <= delta
    tested = 0
    for n in range(2, threshold):
        if (d, n) == (2, 6):
            continue
        r, v, delta = bounds(d, n)
        ratio = (m + 1) * (1 + v) / (m * (1 + delta))
        # Raise coprime integers separately to avoid large rational reductions.
        assert ratio.numerator**n * r.denominator <= ratio.denominator**n * r.numerator
        tested += 1
    print(f"d={d}  V <= Delta at n={threshold}, {tested} earlier powers checked")


def check_exception():
    d, n = 2, 6
    m = 2 * d + 1
    size = (d + 1) * m**n - d * (m - 2)**n
    ones = (d + 1) * d * m ** (n - 1) - d * (d - 1) * (m - 2) ** (n - 1)

    def placements(j):
        return max(0, m + 2 - 2 * j) ** n

    weights = [
        (d + g) * (placements(g) - 2 * placements(g + 1) + placements(g + 2))
        for g in range(1, d + 2)
    ]
    assert size == sum(weights) == 45417
    assert weights == [42504, 2908, 5]
    assert ones == 3 * 2 * 5**5 - 2 * 3**5
    lhs = size**size * prod((d + g)**w for g, w in enumerate(weights, 1))
    rhs = 6**size * ones**ones * (size - ones) ** (size - ones)
    assert lhs <= rhs
    print(f"d=2 n=6  D={size}, P={ones}, weights={weights}, direct comparison passed")


def main():
    if not __debug__:
        raise RuntimeError("Run this script without the Python -O option")
    for d, threshold in THRESHOLDS.items():
        check_regular_range(d, threshold)
    check_exception()
    print("PASS")


if __name__ == "__main__":
    main()
