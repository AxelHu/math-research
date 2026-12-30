#!/usr/bin/env python3
"""Two axes. Exact comparisons after clearing powers of 1-s.

The two Hall orientations use fixed extra generators. The braid recursion
and the direct moving generator calculation do not use the Hall formula.
"""
import sys
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd

from torus_series import (add, clean, composition, count_cells, divide, hm, hook_factors, mul, normalized,
                          orders, shapes, shift, statistics, times_den)
from meridian import below, cones_at_zero, elementary, hall_kernel


def power(value, ds=0, dl=0):
    poly, exponent = value
    return shift(poly, ds=ds, dl=dl), exponent


def hook(value, ell):
    """Multiply by L^(-ell)+a."""
    poly, exponent = value
    return add(shift(poly, dl=-ell), shift(poly, da=1)), exponent


def plus(left, right):
    p, i = left
    q, j = right
    h = max(i, j)
    return add(times_den(p, h-i), times_den(q, h-j)), h


def unreduce(value):
    poly, exponent = value
    return poly, exponent+1


@cache
def process(v, w, k, marked):
    """Process k events in P, or k ordinary steps to the next F state."""
    ell = v.count("1")
    assert ell == w.count("1") and len(v) <= len(w)
    if k == 0:
        return hook(hm(v, w), ell) if marked else free_loop(v, w)
    assert v and w and k <= len(w)
    x, y = v[:-1], w[:-1]
    i, j = v[-1], w[-1]
    if i == j == "1":
        return hook(process(x, y, k-1, marked), ell-1+int(marked))
    if i == "0" and j == "1":
        return process(x, "1"+y, k-1, marked)
    if i == "1" and j == "0":
        return process("1"+x, y, k-1, marked)
    birth = process("1"+x, "1"+y, k-1, marked)
    gap = process("0"+x, "0"+y, k-1, marked)
    return power(plus(birth, power(gap, ds=1)), dl=ell+int(marked))


@cache
def free_loop(v, w):
    ell = v.count("1")
    marked = process(v, w, len(w), True)
    if not ell:
        return unreduce(marked)
    moved = process(v, w, len(v), False)
    return power(plus(marked, power(moved, ds=1)), dl=ell)


def two_axis_braid(m, d):
    """Return the unreduced numerator for denominator (1-s)^(gcd(m,d)+2)."""
    assert 1 <= m <= d
    total = ({}, 0)
    for mask in range(1 << m):
        v = format(mask, f"0{m}b")
        w = v + "0"*(d-m)
        ell = v.count("1")
        joined = hook(process(v, w, d-m, True), ell+1)
        separated = hook(free_loop(v, w), ell)
        both = plus(power(joined, dl=2*m), power(separated, ds=1, dl=m))
        exponent = sum(i for i, bit in enumerate(v) if bit == "1")
        total = plus(total, power(both, ds=m-ell, dl=1+exponent))
    poly, exponent = unreduce(total)
    target = gcd(m, d)+2
    while exponent > target:
        poly = divide(poly, [1, -1])
        exponent -= 1
    return times_den(poly, target-exponent)


@cache
def pinned(m, d):
    """Parabolic numerator from a marker just before the old generators."""
    b = gcd(m, d)
    p, n = m//b, d//b
    parts = list(shapes(p, n))
    contributions = [Counter() for _ in range(1 << m)]
    finite = 0
    for minima, factor in cones_at_zero(b, p*n+1, n):
        for branch_sets in product(parts, repeat=b):
            finite += 1
            gens = sorted(i + b * (minima[i] + g)
                          for i, row in enumerate(branch_sets) for g in row)
            s0 = sum(g // p for row in branch_sets for g in row)
            gaps, before, attacks, terminals = statistics(gens, m, d)
            gaps += d - below(gens, m, d)
            k = sum(g < d for g in gens)
            before = (0,) + tuple(x << 1 for x in before)
            attacks = ((1 << (k+1))-2,) + tuple(x << 1 for x in attacks)
            for (mask, inv), count in orders(before, attacks):
                row = contributions[mask]
                for (s, _, _), value in factor.items():
                    row[s0+s, gaps+inv, 0] += count * value
    for i in range(m):
        for mask, poly in enumerate(contributions):
            if mask & (1 << i):
                poly.update(contributions[mask ^ (1 << i)])
    flags = {}
    for mask, value in enumerate(contributions):
        nu = tuple(sorted(composition(mask, m+1)))
        poly = normalized(value, b)
        assert nu not in flags or flags[nu] == poly, (m, d, mask)
        flags[nu] = poly
    delta = (m*d - m - d + b)//2 + d
    for nu, poly in flags.items():
        assert poly == {(delta-y, delta-x, 0): z for (x,y,_),z in poly.items()}, (m, d, nu)
    return flags, finite


def two_axis_hall(m, d):
    flags, cones = pinned(m, d)
    out = {}
    for nu, factor in hall_kernel(m+1).items():
        out = add(out, mul(factor, flags[nu]))
    return out, cones


def enumerate_lattices(m, d, limit):
    """Generate old value sets of colength at most limit, independently of HM."""
    b = gcd(m, d)
    p, n = m//b, d//b
    shapes_with_area = [(row, sum(g//p for g in row)) for row in shapes(p, n)]

    def extend(gens, i, area):
        if i == b:
            yield sorted(gens), area
            return
        for row, local in shapes_with_area:
            for h in range(limit-area-local+1):
                new = [i+b*(g+h) for g in row]
                yield from extend(gens+new, i+1, area+local+h)

    yield from extend([], 0, 0)


def moving_marker(m, d, limit):
    """Direct positive cells for both axes. Return (1-s)N through limit."""
    out = Counter()
    seen = 0
    for gens, area in enumerate_lattices(m, d, limit):
        # Multiply indices by 2 so that the k-th marker has weight 2mk-1.
        threshold = {g % m: g for g in gens}
        for k in range(limit-area+1):
            seen += 1
            marker = 2*m*k-1
            enlarged = [2*g for g in gens]+[marker]
            terminals = [2*g for g in gens if g+d not in gens]+[marker]
            h = sum(x < 2*m-1 for x in enlarged)
            dim = m+1-h
            for x in enlarged:
                low = max(0, x//2+1)
                high = (x+2*d+1)//2
                dim += sum(y < threshold[y % m] for y in range(low, high))
                dim += sum(x < 2*m*j-1 < x+2*d for j in range(k))
            exponents = [sum(g < x < g+2*d for x in enlarged) for g in terminals]
            out.update(shift(hook_factors(tuple(exponents+[h])), ds=area+k, dl=dim))
    return dict(out), seen


def blowdown_flags(m, d):
    """Test the normalized parabolic identity against the two ordinary links."""
    enlarged = pinned(m, d)[0]
    small = count_cells(m, d)[0]
    contracted = count_cells(m+d, d)[0]
    # (1-s)^(b+1)*F_B = L^d*p1*old - (1-s)(L-1)L^(-c)*e_(d-1)^perp*new.
    correction = {(0, 0, 0): 1, (0, 1, 0): -1, (1, 0, 0): -1, (1, 1, 0): 1}
    c = comb(d-1, 2)
    for nu, actual in enlarged.items():
        first = {}
        for i, part in enumerate(nu):
            lower = nu[:i] + nu[i+1:] + ((part-1,) if part > 1 else ())
            first = add(first, small[tuple(sorted(lower))])
        adjoint = {}
        for pieces, sign in elementary(d-1):
            adjoint = add(adjoint, contracted[tuple(sorted(nu+pieces))], sign)
        assert all(j >= c for _, j, _ in adjoint)
        second = mul(correction, shift(adjoint, dl=-c))
        assert actual == add(shift(first, dl=d), second), (m, d, nu)
    print(f"blowdown m={m}, d={d}, partitions={len(enlarged)}", flush=True)


def prepare(poly, rank, q, limit):
    """Factor as W U modulo x^(limit+1). W is monic in w, U(0,0) is a unit."""
    from collections import defaultdict
    rows = defaultdict(Counter)
    for (i,j), a in poly.items():
        if a % q:
            rows[i][j] = a % q
    assert min(rows[0]) == rank
    W = [Counter({rank: 1})]
    U = [Counter({j-rank: a for j,a in rows[0].items()})]
    inv = pow(U[0][0], -1, q)
    for i in range(1, limit + 1):
        rem = rows[i].copy()
        for k in range(1, i):
            for j, a in W[k].items():
                for h, b in U[i-k].items():
                    rem[j+h] -= a*b
        # Now rem = W_i U_0 + w^rank U_i. Solve in increasing w-order.
        current = Counter()
        for j in range(rank):
            a = rem[j] * inv % q
            if a:
                current[j] = a
                for h, b in U[0].items():
                    rem[j+h] -= a*b
        assert all(j >= rank or a % q == 0 for j,a in rem.items())
        W.append(current)
        U.append(Counter({j-rank: a % q for j,a in rem.items() if a % q}))
    return [(rank*i+j, -a % q) for i in range(1,limit+1) for j,a in W[i].items()]


def double_relation(m, d, q, limit):
    """z*w*product(w^p - i z^n) in a finite coordinate x=z-w, z=x+w."""
    b = gcd(m, d)
    assert 1 <= m <= d and q > b and (m//b) % q
    p, n = m//b, d//b
    # In the equal-slope case the diagonal z=w must not be a component.
    assert d > m or q > b + 1
    poly = {(1, 1): 1, (0, 2): 1}
    for c in range(1, b+1):
        higher = Counter()
        lead = c+int(m == d)
        for (i, j), a in poly.items():
            higher[i, j+p] += a
            for k in range(n+1):
                higher[i+k, j+n-k] -= a*lead*comb(n, k)
        poly = higher
    return prepare(poly, m+2, q, limit)


def double_points(m, d, q, limit):
    """Enumerate ideals of the two-axis equation and compare directly to the braid."""
    from torus_ideals import gaussian, lattice_counts, predicted
    polynomial = two_axis_braid(m, d)
    relation = double_relation(m, d, q, limit)
    branches = gcd(m, d) + 2
    totals = []
    for length, counts in enumerate(lattice_counts(m+2, q, limit, relation)):
        totals.append(sum(counts.values()))
        for r in range(m+3):
            actual = sum(multiplicity*gaussian(shape[0], r, q)
                         for shape, multiplicity in counts.items())
            expected = predicted(polynomial, length, branches, q, r)
            assert actual == expected, (m, d, q, length, r, actual, expected)
    print(f"double m={m}, d={d}, F_{q}, ideals {totals}", flush=True)


def verify_moving(m, d, limit):
    poly = two_axis_braid(m, d)
    b = gcd(m, d)
    expected = Counter()
    for (s, degree, r), coefficient in poly.items():
        for i in range(limit-s+1):
            expected[s+i, degree, r] += coefficient * comb(b+i, b)
    direct, seen = moving_marker(m, d, limit)
    assert clean(expected) == direct, (m, d, list(add(expected, direct, -1).items())[:4])
    print(f"m={m}, d={d}, length<={limit}, moving cells={seen}", flush=True)


def verify(m, d):
    actual = two_axis_braid(m, d)
    expected, cones = two_axis_hall(m, d)
    assert actual == expected, (m, d, list(add(actual, expected, -1).items())[:4])
    reverse, _ = two_axis_hall(d, m)
    assert actual == reverse, ("reverse", m, d)
    if d == m:
        old, den = hm("0"*(m+2), "0"*(m+2))
        assert times_den(actual, den) == times_den(old, m+2)
    print(f"m={m}, d={d}, terms={len(actual)}, forward cones={cones}, "
          f"two Hall orientations, T(m+2,m+2)={m==d}", flush=True)


if __name__ == "__main__":
    assert __debug__
    pairs = [tuple(map(int, s.split(","))) for s in sys.argv[1:]]
    if not pairs:
        pairs = [(m, d) for m in range(1, 5) for d in range(m, 7)]
        pairs.extend([(2, 7), (3, 7), (4, 7), (5, 6), (5, 7)])
    if not sys.argv[1:]:
        pairs.extend([(2, 3, 12), (3, 3, 8), (4, 6, 10), (3, 7, 11),
                      (5, 6, 10), (6, 9, 8), (7, 8, 9)])
    for args in pairs:
        if len(args) == 2:
            verify(*args)
        elif len(args) == 3:
            verify_moving(*args)
        else:
            double_points(*args)
    if not sys.argv[1:]:
        for m, d in [(1, 1), (2, 1), (1, 2), (2, 3), (3, 2), (3, 3),
                     (4, 2), (2, 4), (5, 2), (4, 3), (3, 4), (2, 5), (3, 5)]:
            blowdown_flags(m, d)
        for item in [(1, 1, 3, 8), (1, 3, 3, 8), (2, 2, 5, 5),
                     (2, 3, 3, 8), (3, 4, 2, 9), (4, 6, 3, 7)]:
            double_points(*item)
    print("All requested two-axis checks passed.")
