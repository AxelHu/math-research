#!/usr/bin/env python3
"""Compare a Hall evaluation with the meridian braid and with counted ideals."""
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import comb, gcd
import sys

from torus_series import (ONE, add, clean, composition, count_cells, hm,
                          hook_factors, mul, normalized, shapes, shift, statistics,
                          times_den)
from torus_ideals import (children, equation, gaussian, jordan_and_forms,
                          predicted, quotient_matrix)


@cache
def elementary(r):
    if not r:
        return [((), 1)]
    return [(alpha, (-1)**(r-len(alpha)))
            for alpha in (composition(mask, r) for mask in range(1 << (r-1)))]


@cache
def hall_kernel(d):
    """h_d[(1-(-aL)+sL-s) X] times (1+a) in the complete basis."""
    out = {}
    for r in range(d + 1):
        for k in range(d - r + 1):
            for j in range(k + 1):
                for v, sign1 in elementary(r):
                    for w, sign2 in elementary(j):
                        nu = tuple(sorted(x for x in (d-r-k, k-j) + v + w if x))
                        coef = sign1 * sign2 * (-1)**j
                        row = out.setdefault(nu, Counter())
                        for b in (0, 1):
                            row[k, r+k-j, r+b] += coef
    return {nu: clean(poly) for nu, poly in out.items() if clean(poly)}


@cache
def transform(d, m):
    """Torus T(d,m) with a meridian around its d strands, numerator."""
    flags, _, _ = count_cells(d, m)
    value = {}
    for nu, factor in hall_kernel(d).items():
        value = add(value, mul(factor, flags[nu]))
    for s, degree, r in value:
        assert degree >= comb(r, 2) and r <= min(d, m) + 1
    return value


@cache
def marked(v, w, k):
    """One strand of the projector loops around the final k seam strands."""
    ell = v.count("1")
    assert ell == w.count("1") and v.endswith("0" * k) and w
    if k == 0:
        f, e = hm(v, w)
        return add(shift(f, dl=-ell), shift(f, da=1)), e
    x, y = v[:-1], w[:-1]
    if w[-1] == "1":
        return marked(x, "1" + y, k-1)
    f, e = marked("1" + x, "1" + y, k-1)
    g, h = marked("0" + x, "0" + y, k-1)
    power = max(e, h)
    value = add(times_den(f, power-e), shift(times_den(g, power-h), ds=1))
    return shift(value, dl=ell+1), power


def cones_at_zero(b, cutoff, start_bound):
    """Anchor the minimum at zero to measure both initial windows."""
    for order in permutations(range(b)):
        ranges = [range(start_bound+1)]
        ranges.extend(range(int(i > j), cutoff+1) for i, j in zip(order, order[1:]))
        for differences in product(*ranges):
            minima = [0] * b
            factor = ONE
            height = 0
            for i, diff in enumerate(differences):
                height += diff
                minima[order[i]] = height
                if diff < (cutoff if i else start_bound):
                    factor = add(factor, shift(factor, ds=b-i), -1)
            yield minima, shift(factor, ds=sum(minima))


def below(gens, m, bound):
    return sum(max(0, (bound + m - 1 - g)//m) for g in gens)


@cache
def meridian_cells(d, m):
    """Base lattice on the torus part. Count its vectors below d and d-m."""
    b = gcd(d, m)
    p, t = m // b, d // b
    parts = list(shapes(p, t))
    totals = Counter()
    finite = 0
    for minima, factor in cones_at_zero(b, p*t+1, t):
        for branch_sets in product(parts, repeat=b):
            gens = sorted(i + b * (minima[i] + g)
                          for i, row in enumerate(branch_sets) for g in row)
            finite += 1
            s0 = sum(g // p for row in branch_sets for g in row)
            h = below(gens, m, d)
            h0 = below(gens, m, d-m)
            gaps, _, _, terminals = statistics(gens, m, d)
            poly = mul(factor, hook_factors(terminals))
            totals.update(shift(poly, ds=s0, dl=gaps+d-h))
            totals.update(shift(poly, ds=s0, dl=gaps+d-h0, da=1))
    return normalized(totals, b), finite


def check_braid(d, m, with_hall=True):
    b = gcd(d, m)
    value, finite = meridian_cells(d, m)
    f, e = marked("0"*d, "0"*m, d)
    assert times_den(value, e) == times_den(f, b), ("marked", d, m)
    if d <= m:
        direct, h = hm("1"+"0"*d, "0"*(m-d)+"1"+"0"*d)
        assert times_den(value, h) == times_den(direct, b), ("HM", d, m)
    if with_hall:
        assert value == transform(d, m), ("Hall", d, m)
    print(f"axis d={d}, m={m}: {finite} cones, {len(value)} terms,"
          f" Hall={with_hall}, HM l=1={d<=m}", flush=True)


def ideal_counts(d, m, q, limit, deform):
    """Ideals of the plane equation w times the base equation, rank m+1."""
    relation = [((m+1)*i + j + 1, c)
                for ix, c in equation(m, d, q, deform)
                for i, j in [divmod(ix, m)]]
    width = (m+1) * (limit+1)
    full = tuple(bytes(i) + b"\x01" + bytes(width - i - 1) for i in range(width))
    level = {full}
    for length in range(limit+1):
        counts = Counter()
        later = set()
        for rows in level:
            matrix, pivots, gens, corrections = quotient_matrix(rows, m+1, q, relation)
            shape, forms = jordan_and_forms(matrix, q)
            counts[shape[0]] += 1
            if length < limit:
                later.update(children(rows, q, pivots, gens, corrections, forms))
        yield counts
        level = later


def check_points(d, m, q, limit):
    b = gcd(d, m)+1
    value = transform(d, m)
    for deform in (False, True):
        totals = []
        for length, counts in enumerate(ideal_counts(d, m, q, limit, deform)):
            totals.append(sum(counts.values()))
            for r in range(m+2):
                actual = sum(v * gaussian(z, r, q) for z, v in counts.items())
                expect = predicted(value, length, b, q, r)
                assert actual == expect, (d, m, q, length, r, actual, expect)
        print(f"axis d={d}, m={m} over F_{q}, deformed={deform}, ideals {totals}", flush=True)


if __name__ == "__main__":
    assert __debug__, "Run with assertions enabled"
    if len(sys.argv) > 1:
        for case in sys.argv[1:]:
            params = tuple(map(int, case.split(",")))
            if len(params) == 2:
                check_braid(*params)
            else:
                check_points(*params)
    else:
        for d in range(1, 6):
            for m in range(1, 9):
                check_braid(d, m)
        for d, m in [(6, 4), (6, 5), (6, 9), (7, 3), (7, 5), (8, 6), (9, 6)]:
            check_braid(d, m, with_hall=d <= 7)
        for args in [(2, 3, 5, 7), (3, 2, 3, 9), (4, 6, 5, 5),
                     (6, 4, 3, 7), (6, 9, 5, 4), (5, 2, 3, 8)]:
            check_points(*args)
    print("All requested meridian checks passed.")
