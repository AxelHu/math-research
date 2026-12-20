"""Exact rational checks for the Gaussian 13 by 13 strip argument.

Use Python 3.10 or newer. This finite calculation is independent of Lean.
"""

from bisect import bisect_left
from fractions import Fraction as Q
from itertools import chain

WIDTH = Q(39, 200)
DEPTH = 12
WEIGHTS = (54_880_000, 7_277_342_800, 818_900_992, 351_520_000, 1_136_153_200, 487_703_125)


def check_rows():
    for mask in range(1 << 13):
        size = mask.bit_count()
        gaps = {k for k in range(1, 13) if (mask >> k) & mask}
        if size >= 8:
            assert {1, 3, 7} <= gaps
        if size >= 6:
            assert gaps & {2, 3, 4}
            assert gaps & {5, 6, 7, 8}
            if 1 not in gaps:
                assert 2 in gaps
                if 3 not in gaps:
                    assert {4, 10} <= gaps
        if size >= 5:
            assert gaps & {1, 2, 12}
            assert gaps & {1, 3, 5, 8, 10, 12}
    print("row subsets verified", 1 << 13)


def check_potential():
    for i, cap in enumerate((13, 4, 5, 7, 5, 4)):
        start, stop = WEIGHTS[i], WEIGHTS[(i + 1) % 6]
        assert cap ** 6 * start == 36400 * stop
    assert 5 ** 6 * WEIGHTS[5] <= 36400 * WEIGHTS[3]
    assert 36400 * max(WEIGHTS) == 13 ** 6 * min(WEIGHTS)
    print("six equality edges verified, cyclic product", 13 * 4 * 5 * 7 * 5 * 4)


def turn(t, sign=1):
    """Signed chart modulo a quarter turn. Both endpoints represent the same line class."""
    s = (117 * t + sign * 44) / (117 - sign * 44 * t)
    return -1 / s if abs(s) > 1 else s


def knots():
    ties = {Q(-1), Q(0), Q(1)}
    for i in range(1, 13):
        for j in range(-12, 13):
            for shift in (0, WIDTH, -WIDTH):
                t = (Q(j) + shift) / i
                if abs(t) <= 1:
                    ties.add(t)
    return sorted(ties)


def occupancy(t):
    """Largest number of grid centres in a closed strip with folded width WIDTH."""
    p, d = t.numerator, t.denominator
    grid = sorted(i * p + j * d for i in range(13) for j in range(13))
    left, best = 0, 0
    for right, value in enumerate(grid):
        while (value - grid[left]) * WIDTH.denominator > WIDTH.numerator * d:
            left += 1
        best = max(best, right - left + 1)
    return best


def midpoints(xs):
    return ((x + y) / 2 for x, y in zip(xs, xs[1:]))


def experiment():
    edges = knots()
    closed = list(map(occupancy, edges))
    interior = list(map(occupancy, midpoints(edges)))

    def profile(t):
        i = bisect_left(edges, t)
        return closed[i] if edges[i] == t else interior[i - 1]

    points = set()
    preimages = set(edges)
    for _ in range(DEPTH):
        points.update(preimages)
        preimages = {turn(t, -1) for t in preimages}
    cuts = sorted(points)
    maximum = [0] * DEPTH
    witness = [None] * DEPTH
    for start in chain(cuts, midpoints(cuts)):
        t, product = start, 1
        for i in range(DEPTH):
            product *= profile(t)
            if product > maximum[i]:
                maximum[i] = product
                witness[i] = start
            t = turn(t)
    assert maximum[:2] == [13, 52]
    print("signed chart cuts", len(cuts), "tested points", 2 * len(cuts) - 1)
    print("depth   strip product   maximizer   verified envelope")
    for i, value in enumerate(maximum):
        assert value ** 6 <= 13 ** 6 * 36400 ** i
        t, direct = witness[i], 1
        for _ in range(i + 1):
            direct *= occupancy(t)
            t = turn(t)
        assert direct == value
        print(i + 1, value, witness[i], "yes")


if __name__ == "__main__":
    check_rows()
    check_potential()
    experiment()
