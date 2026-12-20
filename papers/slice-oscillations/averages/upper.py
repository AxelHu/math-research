#!/usr/bin/env python3
"""Certify the all-angle two-level length bound, by integer arithmetic.

Python 3.10+. The default path needs only the standard library.
With --numpy, sorting and counting integer gaps use NumPy int64 arrays.
The input and intermediate sums on this path are bounded in advance.
"""
from fractions import Fraction
from itertools import product
from math import isqrt
import sys

S = Fraction(43, 5)
Q = 10**8
BASE = 125
MAX_LEVEL = 22
TARGET = Fraction(14)
AXIS = range(-6, 7)
DIGITS = tuple(product(AXIS, repeat=2))


def rotate(a, b):
    return -117 * a + 44 * b, -44 * a - 117 * b


def gaps(a, b, depth, cutoff):
    """Return the number of new components, and the total internal gap."""
    centres = [a * x - b * y for x, y in DIGITS]
    if depth == 2:
        p, q = rotate(a, b)
        offsets = [p * x - q * y for x, y in DIGITS]
        centres = [BASE**2 * c + d for c in centres for d in offsets]
    centres.sort()
    components, total = 1, 0
    for i in range(1, len(centres)):
        step = centres[i] - centres[i - 1]
        if step <= cutoff:
            total += step
        else:
            components += 1
    return components, total


def fast_gaps(a, b, depth, cutoff):
    assert abs(a) <= 2**(MAX_LEVEL + 1) and abs(b) <= 2**(MAX_LEVEL + 1)
    # |centre| <= 12 * 2^(MAX_LEVEL+1) * (125^2 + 161).
    # Each gap and the sum of any subset of gaps are <= twice this bound.
    assert 24 * 2**(MAX_LEVEL + 1) * (BASE**2 + 161) < 2**63
    assert 0 <= cutoff < 2**63
    centres = a * X - b * Y
    if depth == 2:
        p, q = rotate(a, b)
        offsets = p * X - q * Y
        centres = (BASE**2 * centres[:, None] + offsets[None, :]).ravel()
    steps = np.diff(np.sort(centres))
    mask = steps > cutoff
    return 1 + int(mask.sum()), int(steps[~mask].sum())


def bound(m, level, depth):
    n = 2**level
    a, b = 2 * n, 2 * m + 1
    norm = isqrt((a * a + b * b) * Q**2)
    p, q = a, b
    for _ in range(depth):
        p, q = rotate(p, q)
    scale = norm * BASE**(2 * depth - 2)
    width = (S / n + Fraction(12 * Q * (abs(p) + abs(q)), scale * BASE**2)
             + 2 * S / BASE**(depth + 1))
    cutoff = (width * scale) // Q
    count, total = gap_function(a, b, depth, cutoff)
    return count * width + Fraction(total * Q, scale)


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    assert 2 * 6**2 < (S * (1 - Fraction(1, BASE)))**2
    if gap_function == fast_gaps:
        for j in (-257, -1, 0, 257):
            for d in (1, 2):
                for c in (1, 60, 10**5):
                    args = (1024, 2*j+1, d, c)
                    assert gaps(*args) == fast_gaps(*args)
    pending = [-1, 0]
    worst = (Fraction(0), 0, 0, 0)
    covered = Fraction(0)
    print("level\tpassed by depth 1\tpassed by depth 2\tunresolved")
    for level in range(MAX_LEVEL + 1):
        new = []
        counts = [0, 0]
        for m in pending:
            upper = bound(m, level, 1)
            depth = 1
            if upper >= TARGET and level >= 12:
                check = bound(m, level, 2)
                if check < upper:
                    upper, depth = check, 2
            if upper < TARGET:
                counts[depth - 1] += 1
                covered += Fraction(1, 2**level)
                worst = max(worst, (upper, level, m, depth))
            else:
                new.extend([2*m, 2*m + 1])
        print(level, *counts, len(new) // 2, sep="\t", flush=True)
        assert covered + Fraction(len(new), 2**(level + 1)) == 2
        pending = new
        if not pending:
            break
    if pending:
        raise AssertionError(f"{len(pending)} unresolved children, first {pending[:5]}")
    assert covered == 2
    upper, level, m, depth = worst
    print(f"largest retained bound = {upper}")
    print(f"cell m={m}, level={level}, depth={depth}")
    print(f"covered all slopes in [-1,1], uniform length < {TARGET}: PASS")


if __name__ == "__main__":
    if sys.argv[1:] == ["--numpy"]:
        import numpy as np
        X, Y = np.array(DIGITS, dtype=np.int64).T
        gap_function = fast_gaps
    elif len(sys.argv) == 1:
        gap_function = gaps
    else:
        raise SystemExit("usage: python3 upper.py [--numpy]")
    main()
