#!/usr/bin/env python3
"""Small tests for slopes.tex. Run from a plain Python 3 installation.

The direct counts use successive invariant hyperplanes. The predictions
use the Hall action, evaluated independently of the lattice enumeration.
An integer leaf r means a repeated smooth section of multiplicity r,
with w scalar on its rank-r normalization module. Nonleaves are lists
of (e, d, children) grouped by slope d/e. We never use a delta invariant
for a nonreduced ring.
"""
from collections import Counter
from fractions import Fraction
from math import prod

from cyclic_checks import PRIMES, act, equation, normalize, predicted
from hall_action import Hall, omega, partitions, product, z_part
from torus_ideals import flag_count, lattice_counts
from torus_series import composition


def zero_flags(rank, hall):
    """Weak flag polynomial of the zero endomorphism, in power sums."""
    y = hall.inv(hall.q)
    factors = [1 - pow(y, j, hall.mod) for j in range(rank+1)]
    top = prod(factors[1:])
    return {a: top * hall.inv(z_part(a) * prod(factors[i] for i in a)) % hall.mod
            for a in partitions(rank)}


def evaluate(tree, hall):
    """Numerator in the original flag convention, degree, affine shift and branch multiplicities."""
    p = hall.mod
    if isinstance(tree, int):
        return zero_flags(tree, hall), tree, 0, [tree]
    out = {(): 1}
    rank = shift = added = 0
    multiplicities = []
    previous = None
    for e, d, children in sorted(tree, key=lambda x: -Fraction(x[1], x[0])):
        slope = Fraction(d, e)
        assert previous is None or slope < previous
        previous = slope
        residual = {(): 1}
        r = 0
        for child in children:
            value, width, change, ranks = evaluate(child, hall)
            residual = product(residual, value, p)
            r += width
            multiplicities.extend(ranks)
            shift += change
        out = hall.action(d, e, omega(residual, p), rank, out)
        added += d*r*rank + (e*d*r*r-(e+d-1)*r)//2
        rank += e*r
    return ({a: v*pow(hall.q, -added, p) % p
             for a, v in omega(out, p).items()}, rank, shift+added, multiplicities)


def denominator_inverse(ranks, field, limit, ideals):
    """Expand products 1/(1-sY^j) after the appropriate substitution."""
    a = [1] + [0]*limit
    for rank in ranks:
        for j in range(rank):
            step = 1+j if ideals else 1
            for k in range(step, limit+1):
                a[k] += field**j * a[k-step]
    return a


def direct(name, parametrizations, tree, field, max_ideal, max_module):
    _, n, shift, ranks = evaluate(tree, Hall(23, 37, PRIMES[0]))
    assert n == sum(m for m, _ in parametrizations)
    assert sorted(ranks) == sorted(Counter((m, tuple(w.items())) for m, w in parametrizations).values())

    def evaluator(hall):
        result, size, change, mult = evaluate(tree, hall)
        assert (size, change, mult) == (n, shift, ranks)
        return result

    tested = 0
    for ideals, limit in [(True, max_ideal), (False, max_module)]:
        matrix = equation(parametrizations) if ideals else normalize(parametrizations)
        extra = () if ideals else (act,)
        rows = list(lattice_counts(n, field, limit, matrix, *extra))
        assert len(rows) == limit+1
        inverse = denominator_inverse(ranks, field, limit, ideals)
        # Each interpolation has four extra checks in predicted().
        bound = shift + (shift + sum(r*(r-1)//2 for r in ranks) if ideals else 0)
        models = [(prime, predicted(n, bound, evaluator, field, ideals, prime))
                  for prime in PRIMES]
        for length, counts in enumerate(rows):
            for mask in range(1 << (n-1)):
                nu = composition(mask, n)
                key = tuple(sorted(nu, reverse=True))
                observed = sum(k*flag_count(shape, nu, field) for shape, k in counts.items())
                for prime, values in models:
                    expected = sum(c*inverse[length-i]
                                   for i, c in enumerate(values[key][:length+1])) % prime
                    assert observed % prime == expected, (name, field, ideals, length, nu,
                                                           observed, expected, prime)
                tested += 1
        print(name, 'ideals' if ideals else 'module', field, n,
              [sum(c.values()) for c in rows], flush=True)
    return tested


def examples():
    half = (2, {1: 1})
    third = (3, {1: 1})
    cusp = (3, {2: 1})
    section = (1, {1: 1})
    double = (1, {2: 1})
    vertical = (1, {})
    ramified = (4, {2: 1, 5: 1})
    pair = [(2, 1, [1]), (3, 2, [1])]
    residual_cusp = [(2, 3, [1])]
    residual_node = [(1, 1, [1, 1])]
    pair_after_blowup = [(2, {2: 1, 3: 1}), (3, {3: 1, 5: 1})]
    cases = [
        ('residual mixed', pair_after_blowup,
         [(1, 1, [pair])], 3, 9, 4),
        ('mixed twice', [half] + pair_after_blowup,
         [(2, 1, [1]), (1, 1, [pair])], 3, 6, 3),
        ('separate tangents', [third, (2, {5: 1})],
         [(3, 1, [1]), (2, 5, [1])], 5, 7, 3),
        ('repeated and cuspidal', [half, half, cusp],
         [(2, 1, [2]), (3, 2, [1])], 3, 6, 3),
        ('two odd contacts', [(3, {1: 1}), (3, {2: 1}), (1, {2: 1})],
         [(3, 1, [1]), (3, 2, [1]), (1, 2, [1])], 3, 6, 3),
        ('worked', [half, cusp], pair, 3, 10, 6),
        ('worked', [half, cusp], pair, 5, 6, 3),
        ('split residual', [half, section, (1, {1: 2})],
         [(2, 1, [1]), (1, 1, [1, 1])], 3, 7, 4),
        ('three slopes', [half, double, section],
         [(2, 1, [1]), (1, 2, [1]), (1, 1, [1])], 3, 8, 4),
        ('two smooth', [third, half],
         [(3, 1, [1]), (2, 1, [1])], 3, 7, 5),
        ('three at most one', [third, half, section],
         [(3, 1, [1]), (2, 1, [1]), (1, 1, [1])], 3, 6, 3),
        ('rank seven', [cusp, (4, {3: 1})],
         [(3, 2, [1]), (4, 3, [1])], 3, 5, 2),
        ('residual cusp', [third, ramified],
         [(3, 1, [1]), (2, 1, [residual_cusp])], 3, 6, 3),
        ('lower cusp', [ramified, cusp],
         [(2, 1, [residual_cusp]), (3, 2, [1])], 3, 6, 2),
        ('residual node', [half, (2, {3: 1}), (2, {3: 1, 4: 1})],
         [(2, 1, [1]), (2, 3, [residual_node])], 3, 6, 3),
        ('higher terms', [(4, {3: 1, 5: 1}), double],
         [(4, 3, [1]), (1, 2, [1])], 3, 6, 3),
        ('repeated upper', [half, vertical, vertical],
         # A general translation turns the repeated w=0 section into slope one.
         [(2, 1, [1]), (1, 1, [2])], 3, 8, 4),
        ('repeated lower', [half, half, section],
         [(2, 1, [2]), (1, 1, [1])], 3, 6, 3),
        ('two multiplicities', [half, half, section, section],
         [(2, 1, [2]), (1, 1, [2])], 3, 6, 3),
        ('doubled cusp', [cusp, cusp],
         [(3, 2, [2])], 3, 6, 3),
    ]
    total = sum(direct(*example) for example in cases)
    print('Direct comparisons at both primes', total, flush=True)


if __name__ == "__main__":
    examples()
