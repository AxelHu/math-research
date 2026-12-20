#!/usr/bin/env python3
"""Certify finite membership in the annuli of the rotation experiment.

Intervals have integer endpoints in units of 2^(-bits). All products,
divisions, and comparisons are exact integer operations. An ambiguous
comparison fails the run. The direct validation uses unrounded powers
at small lags. Neither computation evaluates the limiting spectral mass.
"""

from dataclasses import dataclass

MAX_LAG = 1 << 17
LEVELS = 13
DIRECT = 256


def ceil_ratio(n, d):
    return -((-n) // d)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def times(self, a):
        if a < 0:
            return Interval(self.hi * a, self.lo * a)
        return Interval(self.lo * a, self.hi * a)

    def plus(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def over(self, d):
        return Interval(self.lo // d, ceil_ratio(self.hi, d))


def first_turn(x, scale, levels):
    """Read cos(theta), cos(2 theta), ... until the first negative term."""
    for r in range(levels):
        assert x.lo > 0 or x.hi < 0, ("unresolved sign", r, x)
        if x.hi < 0:
            if 2 * x.lo * x.lo <= scale * scale:
                return r
            assert 2 * x.hi * x.hi > scale * scale, ("unresolved endpoint", r, x)
            return -1
        u = 2 * x.lo * x.lo
        v = 2 * x.hi * x.hi
        x = Interval(u // scale - scale, ceil_ratio(v, scale) - scale)
    return -1


def certified_blocks(bits):
    scale = 1 << bits
    length = 128
    codes = []
    points = []
    assert MAX_LAG % length == 0
    # Unit-step intervals use the L1 row norm 161/125, so resetting
    # every 128 lags leaves a large margin for the angle doublings.
    a, b, d = 1, 0, 1
    u, v, w = 1, 0, 1
    for _ in range(length):
        u, v, w = -117 * u + 44 * v, -44 * u - 117 * v, w * 125
    for _ in range(MAX_LAG // length):
        x = Interval(a * scale // d, ceil_ratio(a * scale, d))
        y = Interval(b * scale // d, ceil_ratio(b * scale, d))
        for _ in range(length):
            x, y = (
                x.times(-117).plus(y.times(44)).over(125),
                x.times(-44).plus(y.times(-117)).over(125),
            )
            codes.append(first_turn(x, scale, LEVELS))
            points.append((len(codes), x, y))
        a, b, d = a * u - b * v, b * u + a * v, d * w
    return codes, cover_bounds(points, scale)


def product_lo(x, y):
    return min(x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi)


def cover_bounds(points, scale):
    """Bound each gap between sorted rotations, including the wraparound."""
    upper = [p for p in points if p[2].lo > 0]
    lower = [p for p in points if p[2].hi < 0]
    assert len(upper) + len(lower) == len(points)
    upper.sort(key=lambda p: -p[1].lo)
    lower.sort(key=lambda p: p[1].lo)
    assert all(p[1].lo > q[1].hi for p, q in zip(upper, upper[1:]))
    assert all(p[1].hi < q[1].lo for p, q in zip(lower, lower[1:]))
    ordered = upper + lower
    blocks = {}
    length = 8
    while length <= len(points):
        orbit = [p for p in ordered if p[0] <= length]
        cosine = scale
        for (_, x, y), (_, u, v) in zip(orbit, orbit[1:] + orbit[:1]):
            assert product_lo(x, v) + product_lo(y.times(-1), u) > 0
            lower_dot = product_lo(x, u) + product_lo(y, v)
            cosine = min(cosine, lower_dot // scale)
        for r in range(LEVELS):
            if cosine <= 0:
                break
            cosine = 2 * cosine * cosine // scale - scale
            if cosine > 0:
                blocks.setdefault(r, length)
        length *= 2
    return blocks


def direct():
    a, b = 1, 0
    for _ in range(DIRECT):
        a, b = -117 * a + 44 * b, -44 * a - 117 * b
        x, y = a, b
        for r in range(LEVELS):
            assert x
            if x < 0:
                yield r if x * x <= y * y else -1
                break
            x, y = x * x - y * y, 2 * x * y
        else:
            yield -1


def run():
    # Radial intervals magnify coordinate errors. Reinitialize every block
    # from a fraction-free exact complex power before that growth matters.
    codes, blocks = certified_blocks(128)
    assert (codes, blocks) == certified_blocks(192)
    assert codes[:DIRECT] == list(direct())
    assert set(blocks) == set(range(LEVELS))
    print(f"lags 1..{MAX_LAG}, levels 0..{LEVELS - 1}")
    print("r hits asymptotic_count max_internal_gap all_starts_block")
    for r in range(LEVELS):
        hits = [k for k, z in enumerate(codes, 1) if z == r]
        gap = max((b - a for a, b in zip(hits, hits[1:])), default=0)
        print(r, len(hits), MAX_LAG // (4 * 2**r), gap, blocks[r])
        assert gap <= blocks[r]
    print("PASS all-start angular covers at all 13 levels")
    print("PASS 128- and 192-bit interval certifications agree")
    print(f"PASS direct complex powers through lag {DIRECT}")


if __name__ == "__main__":
    run()
