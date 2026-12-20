#!/usr/bin/env python3
"""Exact finite checks for the companion paper to no. 194.

Python 3.10+ with only the standard library. Run without arguments.
All internal quantities, including the squared-density integrals,
are integers or fractions. The direction list has equal discrete
weights. Its mean is not asserted to be the Haar integral.
"""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction
from itertools import product

BASE = 125
DIGITS = tuple(product(range(-6, 7), repeat=2))
SIZE = len(DIGITS)
RADIUS = 10
DEPTH = 5
DIRECTIONS = ((1, 0, 1), (0, 1, 1)) + tuple(
    (sign * a, b, c)
    for p, q, c in ((3, 4, 5), (5, 12, 13), (8, 15, 17))
    for a, b in ((p, q), (q, p))
    for sign in (1, -1)
)
RATIO = Fraction(BASE, SIZE)


def rotate(a, b):
    """Multiply a + ib by the conjugate of -117 + 44i."""
    return -117 * a + 44 * b, -44 * a - 117 * b


def mark(a):
    return (a > 0) - (a < 0)


def difference_table():
    ordinary = defaultdict(int)
    signed = defaultdict(int)
    for (a, b), (c, d) in product(DIGITS, repeat=2):
        delta = a - c, b - d
        ordinary[delta] += 1
        signed[delta] += mark(a) * mark(c)
    assert sum(ordinary.values()) == SIZE**2
    assert sum(signed.values()) == 0
    return tuple((x, y, ordinary[x, y], signed[x, y]) for x, y in sorted(ordinary))


DIFFERENCES = difference_table()


def energies(direction, depth):
    """Integrate squared signed densities by counting ordered pairs.

    At stage k the integer coordinate is in units 1/(c*125^(2k)).
    The random tail has every scalar projection uniform on [-10,10].
    All descendants lie within 10*125^(-k) of the prefix centre.
    """
    a, b, c = direction
    assert a * a + b * b == c * c
    result = []
    states = {0: 1}
    for k in range(1, depth + 1):
        # Store only the ordinary multiplicity for the next stage.
        # The terminal signed multiplicity implements the suffix mark.
        weights = defaultdict(int)
        marked = defaultdict(int)
        for x, y, ordinary, signed in DIFFERENCES:
            offset = a * x - b * y
            weights[offset] += ordinary
            marked[offset] += signed
        offsets = sorted(weights)
        next_states = defaultdict(int)
        twice_width = 2 * RADIUS * c * BASE**k
        lo = (-twice_width) // BASE**2 + 1
        hi = (twice_width - 1) // BASE**2
        overlap = 0
        for centre, count in states.items():
            start = bisect_left(offsets, lo - centre)
            stop = bisect_right(offsets, hi - centre)
            for delta in offsets[start:stop]:
                new_centre = BASE**2 * (centre + delta)
                length = twice_width - abs(new_centre)
                assert length > 0
                overlap += count * marked[delta] * length
                next_states[new_centre] += count * weights[delta]
        assert overlap >= 0
        result.append(Fraction(overlap, (2 * RADIUS)**2 * c * SIZE**(2 * k)))
        states = next_states
        a, b = rotate(a, b)
    return result


def union_length(centres, width):
    right = None
    total = 0
    for centre in sorted(centres):
        start, end = centre - width, centre + width
        total += end - start if right is None else end - max(right, start)
        right = end
    return total


def sweep(direction, depth):
    """Independent enumeration of all words and all elementary intervals."""
    a, b, c = direction
    width = RADIUS * c * BASE**depth
    scale = c * BASE**(2 * depth)
    events = defaultdict(list)
    for word in product(DIGITS, repeat=depth):
        # Compose the affine maps in reverse order by Gaussian integer arithmetic.
        re, im = 0, 0
        denominator = 1
        for x, y in reversed(word):
            re, im = rotate(re, im)
            denominator *= BASE**2
            re += x * denominator
            im += y * denominator
        centre = a * re - b * im
        signed = mark(word[-1][0])
        for sign in (1, -1):
            events[centre - sign * width].append((sign, word[0], signed))

    active = defaultdict(int)
    signed = 0
    leaves = 0
    previous = min(events)
    square = 0
    first = 0
    last = 0
    intervals = 0
    overlapping = 0
    if depth == 2:
        aa, bb = rotate(a, b)
        tail = sorted(BASE**2 * (aa * x - bb * y) for x, y in DIGITS)
        doubled_tail = [2 * t for t in tail]
        prefix = {(x, y): 2 * BASE**4 * (a * x - b * y) for x, y in DIGITS}
    for coord in sorted(events):
        length = coord - previous
        if leaves:
            intervals += 1
            square += length * signed**2
            first += length * len(active)
            last += length * leaves
            overlapping += len(active) > 1
            assert leaves == sum(active.values())
            if depth == 2:
                # E[1/f_tail | y] under the posterior on symbolic prefixes.
                # Keep the cancellation as an exact integer identity.
                denominator = BASE * leaves
                numerator = 0
                for first_digit, q in active.items():
                    # Count the 169 projected tail boxes independently
                    # at the inverse image of this interval's midpoint.
                    mid = coord + previous - prefix[first_digit]
                    low = bisect_left(doubled_tail, mid - 2 * width)
                    high = bisect_right(doubled_tail, mid + 2 * width)
                    tail_count = high - low
                    assert tail_count == q > 0
                    numerator += q * (2 * RADIUS * SIZE) // tail_count
                # f(y) = leaves * 125^2 / (20 * 169^2).
                assert (numerator * leaves * BASE**2 * SIZE ==
                        denominator * (2 * RADIUS * SIZE**2) * BASE * len(active))
        for sign, digit, h in events[coord]:
            leaves += sign
            signed += sign * h
            active[digit] += sign
            assert active[digit] >= 0
            if not active[digit]:
                del active[digit]
        previous = coord
    assert not active and leaves == signed == 0
    assert Fraction(last, scale) * RATIO**depth == 2 * RADIUS
    if depth == 2:
        tail_length = Fraction(union_length(tail, width) * BASE, scale)
        assert Fraction(first, scale) * RATIO == tail_length
    return Fraction(square * scale, (2 * width * SIZE**depth)**2), intervals, overlapping


def shell_check():
    total = 2 / (1 - RATIO)
    for n in range(501):
        assert total + Fraction(11, 10 * BASE**n) <= 9 * RATIO**n
        if n <= 15:
            direct = sum(
                Fraction(100 * BASE**(2 * k), BASE**n * SIZE**k) for k in range(n)
            ) + 2 * RATIO**n / (1 - RATIO)
            assert total == direct
        total = RATIO * total + Fraction(100, BASE**(n + 1))


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    shell_check()
    sums = [Fraction(0)] * DEPTH
    intervals = overlapping = 0
    for v in DIRECTIONS:
        result = energies(v, DEPTH)
        for k in (1, 2):
            direct, pieces, multiple = sweep(v, k)
            assert direct == result[k - 1], (v, k, direct, result[k - 1])
            if k == 2:
                intervals += pieces
                overlapping += multiple
        for n, value in enumerate(result):
            sums[n] += value
    print("shell recurrence through n=500: PASS")
    print(f"{len(DIRECTIONS)} directions, depths 1 and 2, pair and sweep identities: PASS")
    print(f"depth 2: {intervals} occupied elementary intervals, {overlapping} with prefix overlap")
    print("n\tmean signed L2 square\tmean divided by (125/169)^n\texact mean")
    for n, total in enumerate(sums):
        mean = total / len(DIRECTIONS)
        scaled = mean / RATIO**n
        print(f"{n}\t{float(mean):.10f}\t{float(scaled):.10f}\t{mean}")


if __name__ == "__main__":
    main()
