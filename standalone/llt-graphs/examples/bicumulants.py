#!/usr/bin/env python3
"""Both color sets on a Ferrers diagram. Direct HHL checks in Z[q,t]."""
from collections import Counter
from functools import cache
from itertools import product
from math import factorial, gcd
from sys import argv
from cumulant_checks import blocks
from cumulant_hhl import add, hhl, multiply
from hall_action import partitions
from rectangle_checks import conjugate, jacobi


@cache
def split(size, mu):
    out = Counter()
    for subset in product(*(range(x+1) for x in mu)):
        if sum(subset) == size:
            small = tuple(sorted((i for i in subset if i), reverse=True))
            other = tuple(sorted((i-j for i, j in zip(mu, subset) if i>j), reverse=True))
            out[small, other] += 1
    return tuple(out.items())


@cache
def coefficient(diagrams, mu):
    if len(diagrams) == 1:
        return hhl(diagrams[0])[mu]
    out = Counter()
    for (u, v), c in split(sum(diagrams[0]), mu):
        add(out, multiply(hhl(diagrams[0])[u], coefficient(diagrams[1:], v)), c)
    return out


@cache
def product_schur(diagrams, nu):
    row = Counter()
    for mu, sign in jacobi(nu):
        add(row, coefficient(diagrams, mu), sign)
    assert not -row
    return +row


def gslice(lam, cols, rows):
    pieces = []
    for i in range(1+max(cols)):
        for j in range(1+max(rows)):
            vals = [sum(c == i for c in cols[:a]) for a, r in zip(lam, rows) if r == j]
            if any(vals):
                pieces.append(tuple(v for v in vals if v))
    return tuple(sorted(pieces, key=sum))


@cache
def merge(colors):
    return tuple((tuple(b[i] for i in colors), (-1)**max(b)*factorial(max(b)))
                 for b in blocks(1+max(colors)))


def numerator(lam, col, row):
    w = Counter()
    for cc, x in merge(col):
        for rr, y in merge(row):
            w[gslice(lam, cc, rr)] += x*y
    return tuple((a, b) for a, b in w.items() if b)


def packet_sizes(sizes, colors):
    return tuple(gcd(*Counter(k for k, c in zip(sizes, colors) if c == i).values())
                 for i in range(max(colors)+1))


def anchors(ds):
    return set(tuple(sorted(ds[:i]+ds[i+1:])) for i in range(len(ds)))


def divide(u, axis, d):
    out = Counter()
    for (q, t), c in u.items():
        if not c:
            continue
        a, b = (t, q) if axis else (q, t)
        for j in range(a-d, -1, -d):
            out[(b, j) if axis else (j, b)] += c
    factor = {(0, 0): -1, ((0, d) if axis else (d, 0)): 1}
    assert multiply(out, factor) == u, (axis, d, out, u)
    return out


@cache
def quotient(data, nu, dx, dy):
    u = Counter()
    for pairs, c in data:
        add(u, product_schur(pairs, nu), c)
    for a, ds in enumerate([dx, dy]):
        for d in ds:
            u = divide(u, a, d)
    assert not -u, (data, nu, dx, dy, -u)
    return +u


def examples(lam, col, row):
    data = numerator(lam, col, row)
    out = {}
    for nu in partitions(sum(lam)):
        v = quotient(data, nu, (1,)*max(col), (1,)*max(row))
        if v:
            out[nu] = dict(sorted(v.items()))
    print(lam, col, row, out)


def supported(lam, col, row, nu):
    """Criterion for a nonzero coefficient. All colors are used."""
    if max(col) == max(row) == 0:
        return True
    if len(nu) == 1:
        return False
    if min(max(col), max(row)) == 0 or len(nu) >= 3:
        return True
    # Here both sets have at least two colors and nu has two rows.
    i = max(col.index(c) for c in set(col))
    j = max(row.index(c) for c in set(row))
    if nu[1] == 1:
        return i < lam[j]
    if col.count(col[0]) >= 2 or row.count(row[0]) >= 2:
        return True
    if lam[1] == 1:
        return False
    if nu[1] >= 3:
        return True
    if lam == (2, 2):
        return False
    return i < lam[1] or j < conjugate(lam)[1]


def center_counts(lam, col, row):
    """Choose one representative column/row of every color."""
    cc = [tuple(i for i, v in enumerate(col) if v == j) for j in set(col)]
    rr = [tuple(i for i, v in enumerate(row) if v == j) for j in set(row)]
    return sum(max(C) < lam[min(R)] and min(C) < lam[max(R)]
               for C in product(*cc) for R in product(*rr))


@cache
def chains(nu):
    """Number of standard tableaux extending a three-cell column."""
    if len(nu) < 3:
        return 0
    if sum(nu) == 3:
        return 1
    from modular_defect import corners
    return sum(chains(rest) for i, rest in corners(nu))


def test(n):
    stats = Counter()
    for lam in partitions(n):
        tr = conjugate(lam)
        for col in blocks(len(tr)):
            for row in blocks(len(lam)):
                both = min(max(col), max(row)) > 0
                count = center_counts(lam, col, row) if both else 0
                data = numerator(lam, col, row)
                r = anchors(packet_sizes(tr, col))
                s = anchors(packet_sizes(lam, row))
                stats['colorings'] += 1
                for dx, dy in product(r, s):
                    stats['divisions'] += 1
                    for nu in partitions(n):
                        u = quotient(data, nu, dx, dy)
                        stats['coefficients'] += 1
                        assert bool(u) == supported(lam, col, row, nu), (
                            lam, col, row, nu, u)
                        mass = sum(u.values())
                        for d in dx+dy:
                            mass *= d
                        assert mass >= count*chains(nu), (lam, col, row, nu, mass, count)
                        if not u:
                            stats['zeros'] += 1
                        if both and max(dx)>1 and max(dy)>1:
                            stats['both'] += 1
    print(n, dict(stats), flush=True)


if __name__ == '__main__':
    examples((2, 1), (0, 1), (0, 1))
    examples((2, 2), (0, 1), (0, 1))
    examples((3, 1, 1), (0, 1, 1), (0, 1, 1))
    examples((3, 2, 1), (0, 1, 2), (0, 1, 2))
    for n in range(1, 1+(int(argv[1]) if len(argv)>1 else 7)):
        test(n)
