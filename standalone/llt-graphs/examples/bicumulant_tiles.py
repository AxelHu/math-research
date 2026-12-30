#!/usr/bin/env python3
"""Exact checks of the rectangular moment expansion.

Every nonempty rectangle A x B carries its own commuting indeterminate.
The free abelian basis consists of sorted tuples of these indeterminates.
Bit masks on the two axes represent arbitrary subsets, not just intervals.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import factorial
from sys import argv


def splits(s):
    """Unordered splits of a nonempty coordinate set."""
    a = (s - 1) & s
    while a:
        if a & (s & -s):
            yield a, s ^ a
        a = (a - 1) & s


@cache
def partitions(s):
    if not s:
        return ((),)
    rest, last = s & (s - 1), s & -s
    result = []
    for p in partitions(rest):
        result.append(tuple(sorted((last,) + p)))
        for j, item in enumerate(p):
            q = p[:j] + p[j+1:] + (item | last,)
            result.append(tuple(sorted(q)))
    return tuple(result)


@cache
def tilings(a, b):
    # Only the set of leaves is retained. Histories would overcount.
    family = {((a, b),)}
    for l, r in splits(a):
        for x, y in product(tilings(l, b), tilings(r, b)):
            family.add(tuple(sorted(x+y)))
    for l, r in splits(b):
        for x, y in product(tilings(a, l), tilings(a, r)):
            family.add(tuple(sorted(x+y)))
    return frozenset(family)


def components(tiles, axis):
    sets = []
    for r in tiles:
        a = r[axis]
        rest = []
        for c in sets:
            if c & a:
                a |= c
            else:
                rest.append(c)
        sets = rest + [a]
    return tuple(sorted(sets))


def mu(k):
    return (-1)**(k-1) * factorial(k-1)


@cache
def atom(a, b):
    return tuple((tuple(product(p, q)), mu(len(p)) * mu(len(q)))
                 for p, q in product(partitions(a), partitions(b)))


def refinements(p):
    for v in product(*(partitions(a) for a in p)):
        sign = 1
        parts = []
        for w in v:
            sign *= mu(len(w))
            parts.extend(w)
        yield tuple(sorted(parts)), sign


def check(w, h):
    a, b = (1 << w)-1, (1 << h)-1
    lhs = defaultdict(Counter)
    minimum = terms = 0
    for tiles in tilings(a, b):
        x, y = components(tiles, 0), components(tiles, 1)
        assert len(x) > 1 or len(y) > 1 or len(tiles) == 1
        exact = True
        for i, p, m in [(0, x, w), (1, y, h)]:
            rank = sum(t[i].bit_count()-1 for t in tiles)
            assert rank >= m - len(p)
            exact = exact and rank == m - len(p)
        minimum += exact
        target = lhs[x, y]
        for data in product(*(atom(c, d) for c, d in tiles)):
            monomial = []
            k = 1
            for pieces, factor in data:
                k *= factor
                monomial.extend(pieces)
            target[tuple(sorted(monomial))] += k
            terms += 1
    for x, y in product(partitions(a), partitions(b)):
        observed = lhs.pop((x, y), Counter())
        direct = Counter()
        for (p, c), (q, d) in product(refinements(x), refinements(y)):
            direct[tuple(product(p, q))] += c*d
        assert observed == direct, (x, y, observed-direct, direct-observed)
    assert not lhs
    print(f'{w} x {h}    tilings {len(tilings(a,b))}    '
          f'minimum rank {minimum}    expansions {terms}    '
          f'intervals {len(partitions(a))*len(partitions(b))}', flush=True)
    tilings.cache_clear()
    atom.cache_clear()


if __name__ == '__main__':
    if len(argv) > 1:
        check(int(argv[1]), int(argv[2]))
    else:
        for w, h in [(3, 3), (4, 3), (5, 2), (7, 1)]:
            check(w, h)
