#!/usr/bin/env python3
"""Count punctual ideals directly in a split plane algebra over a prime field.

No cell formula or link recursion is used to generate ideals. At length l we
work in R/(z^(limit+1)). Store unique row-reduced bases, then enumerate
codimension-one subideals by hyperplanes of M/(z,w)M. Jordan types of w on
M/zM determine the flag and nesting counts. Finally compare with the predicted
length substitutions in the exact rational series of torus_series.py.
Point counts over selected finite fields are consistency checks only.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd
import sys

from torus_series import composition, count_cells


def equation(m, n, q, deform):
    """Return w^m in the basis z^i w^j, j < m, on the quotient."""
    b = gcd(m, n)
    p, d = m // b, n // b
    assert 1 < q < 256 and all(q % x for x in range(2, q))
    assert q > b and p % q
    poly = {(0, 0): 1}
    for i in range(1, b + 1):
        factor = {(0, p): 1, (d, 0): -i}
        if deform:
            factor[d + 1, 0] = i + 1
            if p > 1:
                factor[d - d // p, 1] = i
        new = Counter()
        for (r, j), a in poly.items():
            for (s, k), c in factor.items():
                new[r + s, j + k] += a * c
        poly = new
    assert poly.pop((0, m)) == 1
    return [(m * i + j, (-c) % q) for (i, j), c in poly.items() if c % q]


def multiply_w(v, m, q, relation):
    out = [0] * len(v)
    for j, c in enumerate(v):
        if not c:
            continue
        if j % m != m - 1:
            out[j + 1] += c
        else:
            for index, coefficient in relation:
                k = j - (m - 1) + index
                if k < len(v):
                    out[k] += coefficient * c
    return bytes(i % q for i in out)


def row_reduce(rows, q):
    basis = {}
    for row in rows:
        v = list(row)
        for i in sorted(basis):
            if v[i]:
                v = [(x - v[i] * y) % q for x, y in zip(v, basis[i])]
        i = next((i for i, x in enumerate(v) if x), None)
        if i is None:
            continue
        inv = pow(v[i], -1, q)
        v = [x * inv % q for x in v]
        for j, u in basis.items():
            if u[i]:
                basis[j] = [(x - u[i] * y) % q for x, y in zip(u, v)]
        basis[i] = v
    return basis


def quotient_matrix(rows, m, q, relation, operator=multiply_w):
    """Project to M/zM using the shifted pivots of the z-multiples."""
    width = len(rows[0])
    pivots = [next(i for i, x in enumerate(row) if x) for row in rows]
    pivot_row = dict(zip(pivots, rows))
    shifted = {i + m: row for i, row in pivot_row.items() if i + m < width}
    assert shifted.keys() <= pivot_row.keys()
    gens = [i for i in pivots if i not in shifted]
    assert len(gens) == m
    corrections = [[(i, row[g - m]) for i, row in shifted.items() if row[g - m]]
                   if g >= m else [] for g in gens]

    def coords(v):
        return tuple((v[g] - sum(c * v[i] for i, c in corr)) % q
                     for g, corr in zip(gens, corrections))

    matrix = tuple(coords(operator(pivot_row[i], m, q, relation)) for i in gens)
    return matrix, pivots, gens, corrections


@cache
def jordan_and_forms(matrix, q):
    """Column lengths of the Jordan partition and projective dual kernel."""
    m = len(matrix)
    subspace = row_reduce(matrix, q)
    free = [i for i in range(m) if i not in subspace]
    forms = []
    for k, i in enumerate(free):
        for extra in product(range(q), repeat=len(free) - k - 1):
            form = [0] * m
            form[i] = 1
            for j, x in zip(free[k + 1:], extra):
                form[j] = x
            for j, row in subspace.items():
                form[j] = -sum(row[s] * form[s] for s in free) % q
            forms.append(tuple(form))
    jordan = [m - len(subspace)]
    while subspace:
        old = len(subspace)
        images = [[sum(c * row[i] for c, row in zip(v, matrix)) % q
                   for i in range(m)] for v in subspace.values()]
        subspace = row_reduce(images, q)
        assert len(subspace) < old, "The action on M/zM must be nilpotent"
        jordan.append(old - len(subspace))
    return tuple(jordan), tuple(forms)


def children(rows, q, pivots, gens, corrections, forms):
    width = len(rows[0])
    for form in forms:
        functional = [0] * width
        for g, t, corr in zip(gens, form, corrections):
            functional[g] += t
            for i, coeff in corr:
                functional[i] -= coeff * t
        values = [functional[i] % q for i in pivots]
        # Drop the last nonzero row of the functional. All other rows
        # retain their pivot and no new elimination is required.
        j = max(i for i, x in enumerate(values) if x)
        inv = pow(values[j], -1, q)
        pivot = rows[j]
        result = []
        for i, row in enumerate(rows):
            if i == j:
                continue
            if values[i]:
                c = (values[i] * inv) % q
                row = bytes((x - c * y) % q for x, y in zip(row, pivot))
            result.append(row)
        yield tuple(result)


def ideals(m, n, q, limit, deform):
    yield from lattice_counts(m, q, limit, equation(m, n, q, deform))


def lattice_counts(m, q, limit, relation, operator=multiply_w):
    """Invariant lattices for an operator on a rank m formal power series module."""
    width = m * (limit + 1)
    full = tuple(bytes(i) + b"\x01" + bytes(width - i - 1) for i in range(width))
    level = {full}
    for length in range(limit + 1):
        counts = Counter()
        later = set()
        for rows in level:
            matrix, pivots, gens, corrections = quotient_matrix(rows, m, q, relation, operator)
            shape, forms = jordan_and_forms(matrix, q)
            counts[shape] += 1
            if length < limit:
                later.update(children(rows, q, pivots, gens, corrections, forms))
        yield counts
        level = later


@cache
def gaussian(n, k, q):
    if k == 0:
        return 1
    if k > n or k < 0:
        return 0
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)


def subshapes(shape, n):
    if n == 0:
        yield ()
        return
    if not shape:
        return
    for first in range(1, min(shape[0], n) + 1):
        for tail in subshapes(tuple(min(first, i) for i in shape[1:]), n - first):
            yield (first,) + tail


@cache
def flag_count(shape, nu, q):
    """Count stable flags recursively using the image under w.

    If wU is fixed, choose U/wU inside the lambda_1-dimensional preimage
    quotient, onto wU/w^2 U. The dimension of its kernel is prescribed.
    """
    if len(nu) == 1:
        return 1
    total = 0
    for sub in subshapes(shape, sum(nu[:-1])):
        ways = 1
        for ambient, here, below in zip(shape, sub, sub[1:] + (0,)):
            ways *= q**(below * (ambient - here))
            ways *= gaussian(ambient - below, here - below, q)
        total += ways * flag_count(sub, nu[:-1], q)
    return total


def predicted(poly, length, b, q, r=0):
    total = 0
    for (s, u, rank), value in poly.items():
        if rank != r or s + u > length:
            continue
        assert u >= comb(r, 2)
        total += value * comb(length - s - u + b - 1, b - 1) * q**(u - comb(r, 2))
    return total


def check(m, n, q, limit, deform):
    b = gcd(m, n)
    flags, hook, _ = count_cells(m, n)
    totals = []
    for length, counts in enumerate(ideals(m, n, q, limit, deform)):
        totals.append(sum(counts.values()))
        for mask in range(1 << (m - 1)):
            nu = composition(mask, m)
            actual = sum(mult * flag_count(shape, nu, q) for shape, mult in counts.items())
            expected = predicted(flags[tuple(sorted(nu))], length, b, q)
            assert actual == expected, (m, n, q, length, nu, actual, expected, counts)
        for r in range(m + 1):
            actual = sum(mult * gaussian(shape[0], r, q) for shape, mult in counts.items())
            expected = predicted(hook, length, b, q, r)
            assert actual == expected, (m, n, q, length, r, actual, expected, counts)
    print(f"T({m},{n}) over F_{q}, higher terms = {deform}, ideals by length {totals},"
          f" checks {(limit+1)*((1 << (m-1)) + m+1)}", flush=True)


if __name__ == "__main__":
    assert __debug__, "Run with assertions enabled"
    cases = [tuple(map(int, arg.split(","))) for arg in sys.argv[1:]]
    if not cases:
        cases = [(2, 3, 3, 7), (3, 2, 5, 6), (4, 4, 5, 5), (4, 6, 3, 8),
                 (4, 6, 5, 6), (4, 10, 3, 7), (6, 4, 5, 5), (6, 9, 5, 5)]
    for case in cases:
        for higher in (False, True):
            check(*case, higher)
    print("All requested punctual-ideal checks passed.")
