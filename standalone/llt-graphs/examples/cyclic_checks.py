#!/usr/bin/env python3
"""External arithmetic checks on the flag characteristic in cyclic.tex.

The two direct enumerators use the equation in the power basis of A and
the multiplication matrix on the normalization respectively. The predicted
values use the two lattice shears of the elliptic Hall action. We interpolate
in colength modulo large primes and test extra evaluation points. Agreement
does not imply a motivic identity or a point-count theorem.
"""
from collections import Counter
from functools import cache
from math import comb, gcd
from itertools import count

from hall_action import Hall, Singular, interpolate, monomial_coordinates, partitions, product
from torus_ideals import flag_count, lattice_counts
from torus_series import composition, count_cells

PRIMES = (1000000007, 1000000009)


def polynomial_product(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] += x*y
    return {i: x for i, x in out.items() if x}


def equation(branches):
    """Return the characteristic polynomial over Z[z] by Newton identities."""
    result = {0: {0: 1}}
    for m, w in branches:
        powers = {0: 1}
        traces = [None]
        coeff = [{0: 1}]
        for k in range(1, m+1):
            powers = polynomial_product(powers, w)
            traces.append({j//m: m*a for j, a in powers.items() if j % m == 0})
            here = Counter()
            for i in range(1, k+1):
                here.update(polynomial_product(traces[i], coeff[k-i]))
            assert all(x % k == 0 for x in here.values())
            coeff.append({j: -x//k for j, x in here.items() if x})
        new = {}
        for a, f in result.items():
            for k, g in enumerate(coeff):
                new.setdefault(a+m-k, Counter()).update(polynomial_product(f, g))
        result = new
    rank = sum(m for m, _ in branches)
    assert result.pop(rank) == {0: 1}
    return [(rank*i+j, -x) for j, coeff in result.items() for i, x in coeff.items() if x]


def normalize(branches):
    """Multiplication by w on bases 1,t,...,t^(m-1) over Z[[z]], z=t^m."""
    rank = sum(m for m, _ in branches)
    matrix = []
    for m, w in branches:
        start = len(matrix)
        for i in range(m):
            targets = []
            for j, x in w.items():
                degree, row = divmod(i+j, m)
                targets.append((rank*degree+start+row, x))
            matrix.append(targets)
    return matrix


def act(v, m, q, matrix):
    result = [0]*len(v)
    for i, x in enumerate(v):
        if x:
            k, j = divmod(i, m)
            for row, scalar in matrix[j]:
                if k*m+row < len(v):
                    result[k*m+row] += scalar*x
    return bytes(x % q for x in result)


# A leaf is a rank-one projection. A node (e,d,children) combines
# the residual series and applies one slope d/e. We compute the numerator
# after removing a factor 1/(1-s) for each normalization branch.
@cache
def stats(tree):
    if tree is None:
        return 1, 1, 0
    e, d, children = tree
    inputs = [stats(t) for t in children]
    r = sum(a for a, _, _ in inputs)
    delta = sum(c for _, _, c in inputs) + (e*d*r*r-(e+d-1)*r)//2
    return e*r, sum(b for _, b, _ in inputs), delta


def numerator(hall, tree):
    if tree is None:
        return {(1,): 1}
    e, d, children = tree
    vector = {(): 1}
    for t in children:
        vector = product(vector, numerator(hall, t), hall.mod)
    return hall.transfer(e, d, stats(tree)[0]//e, vector)


def predicted(rank, bound, evaluator, base, ideals, prime):
    # Test the degree used for interpolation at additional abscissas.
    xs = []
    values = {nu: [] for nu in partitions(rank)}
    for s in count(17):
        weight = s*base if ideals else base
        hall = Hall(pow(weight, -1, prime), s, prime)
        try:
            now = monomial_coordinates(evaluator(hall), rank, prime)
        except Singular:
            continue
        xs.append(s)
        for nu, x in now.items():
            values[nu].append(x)
        if len(xs) >= bound+5:
            break
    result = {}
    for nu, ys in values.items():
        coeff = interpolate(xs[:bound+1], ys[:bound+1], prime)
        for s, y in zip(xs[bound+1:], ys[bound+1:]):
            val = sum(c*pow(s, j, prime) for j, c in enumerate(coeff)) % prime
            assert val == y, (nu, s, y, val, bound, prime)
        result[nu] = coeff
    return result


def check_direct(label, branches, tree, base, limit, ideals):
    rank, number, delta = stats(tree)
    assert rank == sum(m for m, _ in branches)
    assert number == len(branches)
    if ideals:
        rows = list(lattice_counts(rank, base, limit, equation(branches)))
    else:
        rows = list(lattice_counts(rank, base, limit, normalize(branches), act))
    check_rows(rows, rank, number, delta, lambda h: numerator(h, tree), base, ideals)
    print(label, "ideals" if ideals else "normalization", "field", base,
          "rank", rank, "delta", delta, "counts", [sum(c.values()) for c in rows],
          "flag comparisons", len(rows)*2**(rank-1), flush=True)


def check_rows(rows, rank, number, delta, evaluator, base, ideals):
    bound = 2*delta if ideals else delta
    for prime in PRIMES:
        pred = predicted(rank, bound, evaluator, base, ideals, prime)
        for length, counts in enumerate(rows):
            for mask in range(1 << (rank-1)):
                nu = composition(mask, rank)
                direct = sum(times*flag_count(shape, nu, base) for shape, times in counts.items())
                coeffs = pred[tuple(sorted(nu, reverse=True))]
                target = sum(c*comb(length-j+number-1, number-1)
                             for j, c in enumerate(coeffs[:length+1])) % prime
                assert direct % prime == target, (base, ideals, nu, length, direct, target, prime)


def check_homogeneous():
    cases = [(2, 3), (3, 2), (4, 2), (4, 6), (5, 3), (6, 4), (6, 9)]
    checked = 0
    for prime in PRIMES:
        for weight, s in [(23, 37), (41, 11), (53, 19)]:
            h = Hall(pow(weight, -1, prime), s, prime)
            for m, n in cases:
                b = gcd(m, n)
                f = h.transfer(m//b, n//b, b, {(1,)*b: 1})
                coordinates = monomial_coordinates(f, m, prime)
                flags, _, _ = count_cells(m, n)
                for nu, poly in flags.items():
                    target = sum(c*pow(s, a, prime)*pow(weight, u, prime)
                                 for (a, u, _), c in poly.items()) % prime
                    assert target == coordinates[nu[::-1]], (m, n, nu, prime)
                    checked += 1
    print("Homogeneous cell comparisons", checked, flush=True)


def run():
    check_homogeneous()
    cusp = (2, 3, (None,))
    smooth_two = (2, 1, (None,))
    node = (1, 1, (None, None))
    cases = [
        ("ramified", [(4, {2: 1, 5: 1})], (2, 1, (cusp,)), 3, 6, 5),
        ("two exponents", [(4, {6: 1, 7: 1})], (2, 3, (smooth_two,)), 3, 12, 6),
        ("two singular steps", [(4, {6: 1, 9: 1})], (2, 3, (cusp,)), 5, 5, 2),
        ("two singular steps", [(4, {6: 1, 9: 1})], (2, 3, (cusp,)), 3, 12, 6),
        ("same leading branch", [(2, {3: 1}), (2, {3: 1, 4: 1})],
         (2, 3, (node,)), 3, 12, 6),
        ("rank six", [(6, {4: 1, 5: 1})], (3, 2, (smooth_two,)), 5, 6, 2),
        ("worked example", [(6, {9: 1, 11: 1})],
         (2, 3, ((3, 2, (None,)),)), 5, 6, 1),
    ]
    for label, branches, tree, q, max_ideal, max_quot in cases:
        check_direct(label, branches, tree, q, max_ideal, True)
        check_direct(label, branches, tree, q, max_quot, False)


if __name__ == "__main__":
    run()
