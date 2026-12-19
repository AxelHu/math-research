#!/usr/bin/env python3
"""Exact finite checks for Frequencies of optimal four-height tables.

Run with Python 3.11+ and assertions enabled. The only non-rational
operations propose endpoints of scalar root brackets. We certify both
signs using rational logarithm bounds before the endpoints are used.
The scalar root and entropy routines are shared with the active-order
constant check in paper 165, reproduced here for stand-alone execution.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product

GRID = 10**32
ROOT_GRID = 10**23
TERMS = 40


def lower(x):
    return Q((x.numerator * GRID) // x.denominator, GRID)


def upper(x):
    return -lower(-x)


@lru_cache(maxsize=None)
def reduced_log(x):
    """Outward-rounded bounds for log x on [1,2]."""
    assert 1 <= x <= 2
    u = (x - 1) / (x + 1)
    u2 = u * u
    term = u
    series = Q(0)
    for j in range(TERMS):
        series += term / (2 * j + 1)
        term *= u2
    tail = term / ((2 * TERMS + 1) * (1 - u2))
    return lower(2 * series), upper(2 * (series + tail))


@lru_cache(maxsize=None)
def log_bounds(x):
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    n = 0
    while x > 2:
        x /= 2
        n += 1
    a, b = reduced_log(x)
    c, d = reduced_log(Q(2))
    return a + n * c, b + n * d


def root_at(h, r):
    """The residual is strictly increasing in z."""
    with localcontext() as ctx:
        ctx.prec = 58
        H = Decimal(h.numerator) / h.denominator
        z = Decimal(2)
        for _ in range(20):
            z -= (z.ln() + H - 1 - 1 / (r * z)) / (1 / z + 1 / (r * z*z))
        j = int(z * ROOT_GRID)
    a, b = Q(j - 1, ROOT_GRID), Q(j + 2, ROOT_GRID)
    assert a > 0
    assert log_bounds(a)[1] + h - 1 - 1 / (r * a) < 0
    assert log_bounds(b)[0] + h - 1 - 1 / (r * b) > 0
    return a, b


def root(h, r):
    lo, hi = h
    assert 0 <= lo <= hi
    return root_at(hi, r)[0], root_at(lo, r)[1]


def extend(h, x):
    """H(h,x) increases with h and decreases with x for x >= 1."""
    a, b = h
    l, u = x
    assert 0 <= a <= b and 1 <= l <= u
    lo = log_bounds(1 + u)[0] + (a - u * log_bounds(u)[1]) / (1 + u)
    hi = log_bounds(1 + l)[1] + (b - l * log_bounds(l)[0]) / (1 + l)
    return lower(lo), upper(hi)


def decimal_bounds(interval, digits=16):
    scale = 10**digits
    a, b = interval
    lo = (a * scale).__floor__()
    hi = (b * scale).__ceil__()
    return f'[{lo // scale}.{lo % scale:0{digits}d},{hi // scale}.{hi % scale:0{digits}d}]'


def scalar(x):
    x = Q(x)
    return x, x


def add(*args):
    return tuple(sum(v[i] for v in args) for i in (0, 1))


def neg(x):
    return -x[1], -x[0]


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    values = [u*v for u in x for v in y]
    return min(values), max(values)


def div(x, y):
    assert y[0] > 0
    return mul(x, (1/y[1], 1/y[0]))


def absolute_bound(x):
    return max(abs(x[0]), abs(x[1]))


# M0 = SCALE times the matrix approximation. STEP / SCALE is the
# slightly larger spacing that separates coincident thresholds.
SCALE = 30_000_000
BASE = 20_000_000
STEP = BASE + 1
M0 = ((-91018695, SCALE, 0),
      (-19902576, -73014939, SCALE),
      (-23613783, -67341948, -105776148))
BOX = tuple(product(range(-1, 3), range(-1, 4), range(-2, 3)))
SHIFTS = tuple(product(range(-4, 5), repeat=3))
BINARY = set(product((0, 1), repeat=3))
RARE = (0, 2, 0)
EXTERNAL = {(1, 1, -1), (1, 2, -1), (1, 2, 0), (1, 3, -1)}
SEVENS = {
    ((0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 2, -1)),
    ((0, 0, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 3, -1)),
}


def certify_constants():
    def log(x):
        return log_bounds(x[0])[0], log_bounds(x[1])[1]

    one, zero = scalar(1), scalar(0)
    counts = [one]
    entropy = zero
    rows = []
    for r in (3, 2, 1):
        mass = add(*counts)
        z = root(entropy, r)
        assert z[0] > 1
        rz = mul(scalar(r), z)
        minus_derivative = div(mul(rz, z), add(one, rz))
        slopes = []
        for c in counts:
            d = add(log(div(c, mass)), entropy)
            slopes.append(add(z, mul(minus_derivative, d)))
        rows.append(slopes)
        counts.append(mul(mass, z))
        entropy = extend(entropy, z)


    (u,), (v, w), last = rows
    a, b, e = [add(one, slope) for slope in last]
    matrix = ((neg(u), one, zero), (neg(v), neg(w), one), (neg(a), neg(b), neg(e)))
    for row, expected in zip(matrix, M0):
        for x, m in zip(row, expected):
            assert absolute_bound(sub(x, scalar(Q(m, SCALE)))) < Q(3, SCALE)
    alpha = tuple(div(c, add(*counts)) for c in counts[:3])
    print('alpha intervals', *(decimal_bounds(x) for x in alpha))
    return alpha, matrix


def dot(x, y):
    return x[0]*y[0] + x[1]*y[1] + x[2]*y[2]


def linear(n):
    return 2*n[0] + n[1] + n[2]


def certify_order():
    """Compare every pair of relevant jump tests using only differences."""
    least = 10**20
    structural = 0
    for z in product(range(-8, 9), repeat=3):
        error = 3 * sum(map(abs, z))
        for i, row in enumerate(M0):
            shift = dot(row, z)
            for h in range(-20, 21):
                difference = shift - BASE*h
                if difference:
                    assert abs(difference) > max(abs(h), error)
                    least = min(least, abs(difference))
                else:
                    # Same prefix. In the last row this forces identical data.
                    assert all(v == 0 for v in z[:i+1])
                    assert (3*z[i+1] == 2*h) if i < 2 else (h == 0)
                    structural += 1
    print('separation in scaled units', least, 'structural comparisons', structural)


def le(x, y):
    return x[0] <= y[0] and x[1] <= y[1] and x[2] <= y[2]


def triple(a, b):
    return tuple(x + y for x, y in zip(a, b))


def penalties(d, u):
    return tuple(max(0, (v-t+STEP-1)//STEP) for v, t in zip(d, u))


def splits(budget):
    for j in range(budget+1):
        for k in range(budget-j+1):
            yield j, k, budget-j-k


DATA = tuple((z, linear(z), tuple(dot(row, z) for row in M0)) for z in SHIFTS)


def maximal_corners(J):
    """Complement of all strictly better orthants, restricted to anchor cost <= J."""
    threshold = []
    for _, cost, d in DATA:
        for split in splits(J-cost-1):
            threshold.append(tuple(x - STEP*k for x, k in zip(d, split)))

    # The order only affects run time. A corner retained here covers every
    # smaller point. If a cut removes it, its remaining portion is covered
    # by the three smaller corners, even when two thresholds coincide.
    threshold.sort(key=lambda b: sum(max(-J*STEP, x) for x in b))
    corners = [(100*SCALE,)*3]
    for b in threshold:
        kept = []
        clipped = []
        for v in corners:
            if not le(b, v):
                kept.append(v)
                continue
            for i in range(3):
                t = v[:i] + (b[i]-1,) + v[i+1:]
                if sum(penalties((0, 0, 0), t)) <= J:
                    clipped.append(t)
        if clipped:
            for t in sorted(clipped, key=sum, reverse=True):
                if not any(le(t, u) for u in kept):
                    kept.append(t)
        corners = kept
    return corners


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1],
            a[2]*b[0] - a[0]*b[2],
            a[0]*b[1] - a[1]*b[0])


def projections():
    """Necessary interval tests. Only disjoint projections reject a candidate."""
    basis = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    cols = tuple(zip(*M0))
    axes = tuple(cross(a, b) for a, b in combinations(basis + cols, 2))
    for n in BOX:
        vertex = tuple(SCALE - dot(row, n) for row in M0)
        ranges = []
        for axis in axes:
            start = dot(axis, vertex)
            shifts = tuple(dot(axis, col) for col in cols)
            lo = start + sum(min(0, s) for s in shifts)
            hi = start + sum(max(0, s) for s in shifts)
            ranges.append((axis, lo, hi))
        yield n, ranges


IMAGES = dict(projections())


def possible(n, low, high):
    for axis, a, b in IMAGES[n]:
        lo = sum(s * (x if s >= 0 else y) for s, x, y in zip(axis, low, high))
        hi = sum(s * (y if s >= 0 else x) for s, x, y in zip(axis, low, high))
        if a > hi or b < lo:
            return False
    return True


# One strict orbit witness for each of the 89 positive-frequency sets.
CLASS_PHASES = (
    43302, 44432, 48359, 52070, 113150, 132859, 137589, 182036, 190566,
    200408, 229917, 240317, 259388, 261464, 272468, 411496, 428560, 440620,
    459415, 465615, 480074, 528133, 574176, 574883, 586003, 602984, 649030,
    649711, 732883, 772943, 787988, 789789, 796122, 804943, 819036, 949358,
    950092, 973724, 990118, 990121, 990800, 995895, 1011368, 1079296, 1090661,
    1103582, 1138732, 1139003, 1191635, 1270411, 1275659, 1299467, 1322290, 1337112,
    1385843, 1435262, 1466454, 1467402, 1470272, 1487943, 1490346, 1490704, 1517253,
    1562766, 1591707, 1605318, 1652435, 1703114, 1746369, 1750066, 1761691, 1781389,
    1791211, 1793119, 1810386, 1842448, 1879529, 1968177, 2004458, 2032052, 2032916,
    2116803, 2129682, 2173320, 2230477, 2235838, 2342101, 2383393, 2395440,
)
RARE_SETS = {
    ((0, 1, 1), RARE),
    ((0, 1, 0), (0, 1, 1), RARE),
}
EXCLUDED_PAIR = ((1, 0, 0), (1, 0, 1))


def relative_shape(points):
    base = points[0]
    return tuple(tuple(x-y for x, y in zip(p, base)) for p in points)


def histogram(events):
    return tuple(sum(len(s) == i for s in events) for i in range(1, 8))


def subcorners(t, low, omitted):
    """Exclude every unselected tie from the box with corners low and t."""
    bounds = [t]
    for b in omitted:
        kept = []
        for v in bounds:
            if not le(b, v):
                kept.append(v)
                continue
            for i in range(3):
                if b[i] > low[i]:
                    kept.append(v[:i] + (b[i]-1,) + v[i+1:])
        bounds = kept
    return bounds


def patterns(t, ties, J, offsets, error):
    # At a fixed upper corner t, a shift in ties remains a winner
    # precisely when its three thresholds at t are all below u.
    zero = (0, 0, 0)
    extra = tuple(v for v in ties if v != zero)
    for size in range(len(extra)+1):
        for subset in combinations(extra, size):
            selected = tuple(sorted(subset + (zero,)))
            low = tuple(max(col) for col in zip(*(ties[v] for v in selected)))
            omitted = [ties[v] for v in ties if v not in selected]
            uppers = subcorners(t, low, omitted)
            if not uppers:
                continue
            lower = tuple(x-error for x in low)
            highs = tuple(tuple(x+error for x in v) for v in uppers)
            for n in offsets:
                points = tuple(triple(n, z) for z in selected)
                if not all(v in offsets for v in points):
                    continue
                if RARE in points and linear(n)+J != linear(RARE):
                    # Every possible anchor at RARE has zero charge.
                    continue
                if not any(possible(n, lower, high) for high in highs):
                    continue
                if points == EXCLUDED_PAIR:
                    # The manuscript forces (1,1,0) to tie in this case.
                    assert linear(n)+J == 3
                    continue
                yield points


def certify_maxima():
    assert len(BOX) == 100 and len(SHIFTS) == 729
    # Scale the error bound in the paper by SCALE.
    error = SCALE//10_000
    lists = []
    surviving = set()
    sevens = set()
    for J, expected in enumerate((26, 17, 15, 9, 0)):
        corners = maximal_corners(J)
        assert len(corners) == expected
        largest = 0
        for t in corners:
            winners = {}
            for z, cost, d in DATA:
                losses = penalties(d, t)
                total = cost + sum(losses)
                assert total >= J
                if total == J:
                    winners[z] = tuple(v-STEP*k for v, k in zip(d, losses))
            assert (0, 0, 0) in winners
            lists.append((t, winners, J))
            largest = max(largest, len(winners))
            assert largest <= 7
            high = tuple(x+error for x in t)
            anchor = tuple(x-error for x in winners[(0, 0, 0)])
            shared = tuple(max(z)-error for z in zip(*winners.values()))
            for n in BOX:
                if not possible(n, anchor, high):
                    continue
                surviving.add(n)
                if n == RARE:
                    assert J == 0
                if len(winners) == 7 and possible(n, shared, high):
                    sevens.add(tuple(triple(n, z) for z in winners))
        print('anchor charge', J, 'corners', len(corners), 'largest tie', largest)
    assert surviving == BINARY | EXTERNAL | {RARE}
    assert sevens == SEVENS
    print('candidate offsets', sorted(surviving))
    print('seven-way patterns', sorted(sevens))
    families = {a for t, ties, J in lists for a in patterns(t, ties, J, surviving, error)}
    rare = {a for a in families if RARE in a}
    assert rare == RARE_SETS
    return families - rare


def witness(T, alpha, matrix, margin=Q(1, 2000)):
    p = []
    for a in alpha:
        v = mul(scalar(T), a)
        t = sub(v, scalar(v[0]//1))
        assert margin < t[0] <= t[1] < 1-margin
        p.append(t)
    boundary = sub(scalar(Q(63, 20)), add(p[0], p[0], p[1], p[2]))
    cell = boundary[0]//1
    assert cell+margin < boundary[0] <= boundary[1] < cell+1-margin
    costs = {}
    for n in BOX:
        x = [sub(scalar(v), a) for v, a in zip(n, p)]
        cost = linear(n)
        for row in matrix:
            v = add(*(mul(a, b) for a, b in zip(row, x)))
            k = max(0, -(3*(1-v[0])//2))
            assert v[1]+margin < 1+Q(2*k, 3)
            if k:
                assert 1+Q(2*(k-1), 3)+margin < v[0]
            cost += k
        costs[n] = cost
    G = min(costs.values())
    winners = tuple(n for n, value in costs.items() if value == G)
    return 4-G-cell, winners, max(G-linear(n) for n in winners)


def certify_occurrences(alpha, matrix, families):
    seen = set()
    sevens = set()
    phases = set()
    charges = set()
    expected = {72: 1, 73: 2, 75: 3, 96: 4, 90: 5, 92: 6, 196: 7, 914: 7, 116858: 3}
    for T, size in expected.items():
        window, winners, charge = witness(T, alpha, matrix)
        assert len(winners) == size
        phases.add(window)
        seen.update(winners)
        charges.add(charge)
        if size == 7:
            sevens.add(winners)
        print('phase', T, 'window', window, 'charge', charge, 'winners', winners)
    assert sevens == SEVENS
    assert phases == {0, 1, 2}
    assert seen == BINARY | EXTERNAL
    assert max(charges) == 3

    # The full list uses a smaller common margin than the short table.
    realized = set()
    for T in CLASS_PHASES:
        _, offsets, _ = witness(T, alpha, matrix, Q(1, 100000))
        realized.add(offsets)
    assert len(realized) == len(CLASS_PHASES) == 89
    assert realized == families
    shapes = {relative_shape(points) for points in realized}
    assert len(shapes) == 53
    assert {relative_shape(points) for points in RARE_SETS} <= shapes
    assert histogram(realized) == (8, 19, 19, 21, 13, 7, 2)
    assert histogram(shapes) == (1, 7, 10, 15, 11, 7, 2)
    print('positive-frequency absolute sets', len(realized), histogram(realized))
    print('translation classes', len(shapes), histogram(shapes))
    print('remaining zero-frequency candidates', sorted(RARE_SETS))


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    alpha, matrix = certify_constants()
    certify_order()
    families = certify_maxima()
    certify_occurrences(alpha, matrix, families)
    print('TABLE_FREQUENCIES_PASS')


if __name__ == '__main__':
    main()
