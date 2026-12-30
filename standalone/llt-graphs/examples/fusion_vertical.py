"""Finite checks for the vertical strip argument in Balanced fusion products.

Run with python3 tools/fusion_vertical.py.  Labels of a word are
distinct.  Old labels can always be chosen in a fixed standard
order, since the maximality check uses only their orders in columns.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, prod
from fusion_rules import partitions


def vertical_strips(lam):
    for r in range(len(lam)+1):
        for rows in combinations(range(len(lam)), r):
            mu = tuple(n-int(i in rows) for i, n in enumerate(lam))
            if all(x >= y for x, y in zip(mu, mu[1:])):
                yield mu, rows


def strip_attacks(lam, mu):
    attacks = 0
    for y, length in enumerate(lam):
        if length == mu[y]:
            continue
        for h, k in enumerate(lam):
            # A -> new B of the same content. No inversion in either count.
            x = length-1-y+h
            if 0 <= x < k:
                attacks += 1
                assert h <= y
            # New B -> A one content later. Always one in both counts.
            if 0 <= x+1 < k:
                attacks += 1
                assert h < y
    return attacks


def parity(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


def signed_diagonal(lam, mu, rows):
    cols = [(x, [y for y, length in enumerate(lam) if length > x])
            for x in range(lam[0])]
    order = sorted(((x, y) for x, ys in cols for y in ys),
                   key=lambda u: (u[0]-u[1], -u[0]))
    # Only the relative ranks of the new and old labels are relevant.
    labels = {(x, y): sum(lam)*2+y if x >= mu[y] else sum(lam[:y])+x
              for x, y in order}
    word = tuple(labels[u] for u in order)
    target = prod(factorial(sum(x >= mu[y] for y in ys)) for x, ys in cols)
    alternatives = [list(permutations(ys)) for x, ys in cols]
    names = list(permutations(rows))
    tested = hits = signed = 0
    for col_perm in product(*alternatives):
        base_sign = prod(map(parity, col_perm))
        init = [labels[x, col_perm[x][y]] for x, y in order]
        for perm in names:
            change = {sum(lam)*2+y: sum(lam)*2+h for y, h in zip(rows, perm)}
            changed = tuple(change.get(t, t) for t in init)
            tested += 1
            assert changed <= word
            if changed == word:
                hits += 1
                signed += base_sign*parity(perm)
    assert hits == signed == target
    return tested, signed


def check():
    data = Counter()
    for n in range(1, 17):
        for lam in partitions(n, n):
            for mu, rows in vertical_strips(lam):
                data['strips'] += 1
                data['attacks'] += strip_attacks(lam, mu)
                p = [x+y for x, y in zip(lam, mu)]
                assert tuple((x+1)//2 for x in p) == lam
                assert tuple(x//2 for x in p) == mu
                if n <= 7 and len(lam) <= 5:
                    tests, value = signed_diagonal(lam, mu, rows)
                    data['signed_strips'] += 1
                    data['permutations'] += tests
                    data['contributing_permutations'] += value
    print(dict(data))


if __name__ == '__main__':
    check()
