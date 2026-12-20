#!/usr/bin/env python3
"""Finite checks for Sparse Fourier returns and block entropy for two and three.

Uses only integer and rational arithmetic. The last tests exercise the actual
large-parameter budget using exact integral multiples of log 5 for T.
The small grid tests use their own direct separation inequality.
"""

from collections import deque
from math import comb, gcd, prod


def check(truth, context):
    if not truth:
        raise ValueError(context)


def factors(d):
    result = {}
    p = 2
    while p * p <= d:
        while d % p == 0:
            d //= p
            result[p] = result.get(p, 0) + 1
        p += 1
    if d > 1:
        result[d] = 1
    return result


def words(d):
    """A shortest positive word (including length zero) for each residue."""
    pending = deque([1 % d])
    result = {1 % d: (0, 0)}
    while pending:
        a = pending.popleft()
        i, j = result[a]
        for base, ij in ((2, (i + 1, j)), (3, (i, j + 1))):
            b = base * a % d
            if b not in result:
                result[b] = ij
                pending.append(b)
    return result


def check_kernels(limit):
    sizes = {}
    cores = {}
    admissible = 0
    for d in range(1, limit + 1):
        if gcd(d, 6) != 1:
            continue
        primes = factors(d)
        radical = prod(primes)
        group = words(d)
        sizes[d] = len(group)
        f0, rem = divmod(d * sizes[radical], sizes[d])
        check(rem == 0, ("integrality", d))
        cores[d] = f0
        kernel = {a for a in group if (a - 1) % radical == 0}
        check(kernel == {(1 + v) % d for v in range(0, d, f0)}, ("kernel", d))
        for p in primes:
            check(f0 % cores[d // p] == 0, ("restriction", d, p))
        for f in range(radical, d + 1, radical):
            if d % f:
                continue
            hit = (1 + f) % d in group
            check(hit == (f % f0 == 0), ("reachability", d, f))
            if not hit or d == f:
                continue
            admissible += 1
            i, j = group[(1 + f) % d]
            # Add long periods first, so shortening need not be vacuous.
            i += (2 * d + 1) * len(group)
            j += (3 * d + 5) * len(group)
            phi = f * f
            for p in primes:
                phi = phi // p * (p - 1)
            i %= phi
            j %= phi
            gmod = pow(2, i, d) * pow(3, j, d) % d
            check(gcd(d, gmod - 1) == f, ("step", d, f, i, j))
    print("kernel moduli", len(sizes), "shortened witnesses", admissible)


def check_full_resolution():
    """Compare complete orbit, short squares, fine digits and smaller blocks."""
    windows = 0
    pairs = 0
    for d in range(1, 400):
        if gcd(d, 6) != 1:
            continue
        group = words(d)
        for side in (1, 2, 3, 5, 8, 13):
            representatives = {}
            grid = 4 * d
            base = 8
            blocks = 1
            while base ** blocks < grid:
                blocks += 1
            precision = base ** blocks
            den = 32 * d * 6 ** (2 * side)
            # Negative lifted numerator, with either sign of perturbation.
            num = -den // d + (1 if (side + d) % 2 else -1)
            direct = {}
            split = {}
            for i in range(side):
                for j in range(side):
                    factor = 2 ** i * 3 ** j
                    point = -factor % d
                    representatives.setdefault(point, (i, j))
                    residual = factor * num % den
                    cell = residual * grid // den
                    check(direct.setdefault(cell, point) == point, ("fine", d, i, j))
                    code = 0
                    for _ in range(blocks):
                        digit, residual = divmod(base * residual, den)
                        code = code * base + digit
                    check(code == (factor * num % den) * precision // den, "block code")
                    check(split.setdefault(code, point) == point, ("blocks", d, i, j))
            check(len(representatives) >= min(side, len(group)), ("growth", d, side))
            if d in (1, 5, 11, 25, 35, 77, 121, 175, 289, 385):
                occupied = set()
                for i in range(side):
                    for j in range(side):
                        output = -(2 ** i * 3 ** j) % d
                        for a, b in representatives.values():
                            occupied.add((i + a, j + b, output))
                expected = side * side * len(representatives)
                check(len(occupied) == expected, ("translation", d, side))
                pairs += expected
            windows += 1
    print("one-letter and block windows", windows, "translated pairs", pairs)


def check_rounding():
    """Compare the rounded valuation formula to direct modular powers."""
    total = 0
    for p, g in ((5, 16), (7, 8), (11, 1024), (13, 27), (5, 101)):
        for e in range(1, 30):
            d = p ** e
            f = gcd(d, g - 1)
            c = factors(f)[p]
            for h in range(1, 9):
                for num in range(12):
                    w = max(0, num * e // (11 * h) - c)
                    r = p ** w
                    residue = pow(pow(g, r, d) - 1, h, d)
                    m = d // gcd(d, residue)
                    power = max(0, e - h * max(c, num * e // (11 * h)))
                    check(m == p ** power, ("denominator", d, g, r, h))
                    check(h * w <= e, ("exponent budget", d, g, r, h))
                    check(abs(11 * power - (11 - num) * e) <= 11 * h * c,
                          ("rounding", d, h, num))
                    total += 1
    print("valuation and rounding samples", total)


def check_packing(a, d, i, j, h, r, b, side, labels, sign):
    """Two-sided perturbation. Code equality must force equality on the m-grid."""
    g = 2 ** i * 3 ** j
    f = gcd(d, g - 1)
    check(gcd(a, d) == gcd(d, 6) == 1 and f % prod(factors(d)) == 0, "input")
    coeff = [(-1) ** (h - s) * comb(h, s) for s in range(h + 1)]
    projected = a * (g ** r - 1) ** h
    m = d // gcd(d, projected)
    check(b * f <= m and max(h * r, b) * max(i, j) < side, "fit")
    perturbation = 6 ** (2 * side) * labels
    check(m * 2 ** h * 3 < labels, "separation")
    den = d * perturbation
    num = a * perturbation + sign * d
    bases = (2 ** i * 3 ** j) ** r
    translated = set()
    decoded = {}
    for u in range(side):
        for v in range(side):
            mult = 2 ** u * 3 ** v
            data = tuple(mult * bases ** s for s in range(h + 1))
            code = tuple((p * num % den) * labels // den for p in data)
            projected_value = mult * projected % d
            check(sum(c * p * a for c, p in zip(coeff, data)) % d == projected_value,
                  ("projection", u, v))
            check(decoded.setdefault(code, projected_value) == projected_value,
                  ("decoding", u, v))
            for t in range(b):
                translated.add((u + t * i, v + t * j, code))
    check(len(translated) == side * side * b, ("injective", d))
    print("packing", d, "projected", m, "sign", sign, "pairs", len(translated))


def check_large_scales():
    """Use T = n log 5 and d = 5^e so all logarithmic comparisons are exact."""
    total = 0
    for e, n in ((20000, 8000), (100000, 15000), (1600000, 60000)):
        check(100 <= n and n <= 4 * e and 2000 * e <= n * n, "hypotheses")
        h = (8 * e + n - 1) // n
        w = max(0, (8 * e - n) // (8 * h) - 1)
        log5m = max(0, e - h * (w + 1))
        check((h + 1) * n <= 16 * e and 100 * h <= n, "order")
        check(8 * w <= n and 6 * log5m <= n <= 10 * log5m, "size")
        total += 1
    print("large exact logarithmic budgets", total)


if __name__ == "__main__":
    check_kernels(3000)
    check_full_resolution()
    check_rounding()
    for sign in (-1, 1):
        check_packing(-2, 5 ** 6, 4, 0, 2, 5, 5, 48, 512, sign)
        check_packing(1, 7 ** 6, 3, 0, 3, 1, 17, 55, 16384, sign)
        check_packing(11, 5 ** 2 * 7 ** 5, 2, 2, 2, 1, 9, 40, 8192, sign)
    check_large_scales()
    print("PASS")
