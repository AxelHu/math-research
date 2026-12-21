#!/usr/bin/env python3
"""Exact checks for the rational expansion and the restricted cost bound."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod

from phase_scales_wiring import ANCHOR, POINTS, S_SITES, T_SITES, Builder, analyze, check, rank_one

A, B = 64, 25
UP = (0, 1, 4)
OUT = (1, 2, 6)
BACK = (0, 2, 5)


def cubic(roots, site):
    a, b = POINTS[site]
    return prod(a * POINTS[j][1] - b * POINTS[j][0] for j in roots)


def check_transfers():
    for i, j, roots, ratio in [
        (2, 3, UP, 6),
        (3, 4, OUT, Fraction(-8, 5)),
        (4, 3, BACK, Fraction(-8, 5)),
        (3, 2, UP, Fraction(1, 6)),
    ]:
        check(Fraction(cubic(roots, j), cubic(roots, i)) == ratio, "wrong transfer")


def check_mixed_transfer():
    def ratio(i, j, roots):
        return Fraction(cubic(roots, j), cubic(roots, i))

    stored = ratio(3, 0, OUT)
    signal = ratio(3, 4, OUT) * ratio(4, 3, BACK) * ratio(3, 6, (1, 2, 4))
    combined = stored * ratio(0, 3, (2, 5, 6)) + signal * ratio(6, 3, BACK)
    check(combined == Fraction(4546, 225) and combined.numerator > A**2, "mixed gain")


def at_places(n):
    if n == 0:
        return (0, 0, 0, 0)
    n = abs(n)
    values = [n]
    for p in (2, 3, 5):
        r = 1
        while n % p == 0:
            n //= p
            r *= p
        values.append(Fraction(1, r))
    check(n == 1, "unexpected prime in a bracket")
    return values


def check_weights():
    weights = [
        (Fraction(2, 3), 1, 5, 10),
        (Fraction(1, 2), 1, Fraction(1, 4), Fraction(1, 4)),
        (3, 1, 2, 1),
        (1, 1, Fraction(2, 5), Fraction(2, 5)),
    ]
    groups = (0, 0, 1, 2, 2, 3, 3)
    for column in zip(*weights):
        check(prod(column) == 1, "column product")
    values = []
    for roots in combinations(range(7), 3):
        table = [at_places(cubic(roots, j)) for j in range(7)]
        ratios = [
            max(Fraction(row[v], weights[v][g]) for row, g in zip(table, groups)) for v in range(4)
        ]
        values.append(prod(ratios))
    check(len(values) == 35 and max(values) == 8, "wrong transfer bound")
    print("35 transfer factors", " ".join(map(str, values)))


def blocks(n, m, w):
    """Produce the signed block coefficients of n * B^(w-1-m)."""
    check(0 <= n <= A**m and w >= 1 and m >= 1, "bad expansion parameters")
    original = n
    digits = []
    for h in range(m, 0, -1):
        b = B**h
        r = n * pow(b, -1, A) % A
        digits.append(r)
        n = (n - r * b) // A
    digits.append(n)
    check(abs(n) <= 1 + (A - 1) * B // (A - B), "large final digit")
    totals = Counter()
    for i, d in enumerate(digits):
        j, k = divmod(i, w)
        totals[j] += d * A**k * B ** (w - 1 - k)
    recovered = sum(d * A ** (j * w) * B ** (m - j * w) for j, d in totals.items())
    check(recovered == original * B ** (w - 1), "wrong block combination")
    return totals


def terminals(n, root):
    v, r = divmod(abs(n), root)
    for direction, scale in ((1, root + v), (-1, root - v), (1, r + 1), (-1, r - 1)):
        yield direction * (-1 if n < 0 else 1), abs(scale)


def parameters(a, b):
    h = max(abs(a), abs(b))
    check(h >= 1, "use a nonzero pair")
    root = isqrt(h)
    m = 1
    while A**m < 2 * root + 2:
        m += 1
    w = 1
    while A ** (2 * w + 2) <= m:
        w += 1
    return root, m, w


def accelerated(a, b):
    """A common list of powers supplies all eight signed square terms."""
    root, m, w = parameters(a, b)
    builder = Builder()
    origin = builder.append()
    unit = builder.append()

    def transfer(row, site, zeros):
        target = builder.append()
        builder.identify(site, target, row)
        for j in zeros:
            builder.identify(j, target, origin)
        return target

    powers = [transfer(unit, ANCHOR, UP)]
    for _ in range(m):
        powers.append(transfer(transfer(powers[-1], 3, OUT), 4, BACK))
    sums = {}
    targets = {0: origin}

    def add(x, y):
        if origin in (x, y):
            return y if x == origin else x
        key = tuple(sorted((x, y)))
        if key not in sums:
            sums[key] = builder.add(origin, x, y, anchor=3)
        return sums[key]

    def copies(x, n):
        value = origin
        while n > 0:
            if n % 2:
                value = add(value, x)
            n //= 2
            if n:
                x = add(x, x)
        return value

    def weighted(groups):
        # Compress equal runs of the suffix sum by binary addition.
        keys = sorted(groups, reverse=True)
        running = total = origin
        for j, k in zip(keys, keys[1:] + [0]):
            running = add(running, groups[j])
            total = add(total, copies(running, j - k))
        return total

    def signal(n):
        if n not in targets:
            positive, negative = {}, {}
            for j, d in blocks(n, m, w).items():
                if d:
                    groups = positive if d > 0 else negative
                    groups[abs(d)] = add(groups.get(abs(d), origin), powers[j * w])
            x = weighted(positive)
            y = weighted(negative)
            if y != origin:
                difference = builder.append()
                builder.identify(3, add(difference, y), x)
                x = difference
            targets[n] = transfer(x, 3, UP)
        return targets[n]

    for sites, n in ((S_SITES, a), (T_SITES, b)):
        for sign, height in terminals(n, root):
            target = signal(height)
            start = builder.probe(sites, reverse=sign < 0)
            builder.identify(ANCHOR, start, origin)
            builder.identify(ANCHOR, start + 1, target)
    return builder.finish(), w - 1 - m


def check_multiples():
    for a, b in [(1, 2), (-1, 3), (63, -97), (4097, 1351), (20**100 + 1, -(64**120))]:
        root, m, w = parameters(a, b)
        for n in (a, b):
            terms = list(terminals(n, root))
            check(sum(sign * t * t for sign, t in terms) == 4 * n, "signed squares")
            for _, t in terms:
                blocks(t, m, w)
                blocks(t, m, 3)
    # This case uses several blocks of width two.
    blocks(A**4100 - 1, 4100, 2)


def check_test(a, b, p, theta):
    wiring, e = accelerated(a, b)
    data = analyze(wiring, p, theta)
    scale = (-20 * pow(3, -1, p) * pow(B, 2 * e, p)) % p
    check(rank_one(data, ANCHOR, p) == (scale * a % p, 0, scale * b % p), "fast defect")
    print(f"a={a}, b={b}, p={p}, rows={data.k}, dim={data.dim}, moments={data.moments(p)}")


if __name__ == "__main__":
    check_transfers()
    check_mixed_transfer()
    check_weights()
    check_multiples()
    check_test(1, 2, 17, 6)
    check_test(-1, 3, 41, 17)
    check_test(4097, 1351, 113, 51)
