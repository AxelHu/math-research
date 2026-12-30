#!/usr/bin/env python3
"""Independent finite checks for modular-defect.tex, using exact integers.

Compute monomial coefficients by choosing positions for each next smallest
letter, and apply the Schur alternant. Recover exact tail descent sets by
inverting the q-weighting matrix on each independent path edge. Also
check the global formula directly by removing corners of standard tableaux.

Run from the repo with python3 tools/modular_defect.py [size].
"""

import sys
from collections import Counter
from functools import cache
from itertools import combinations, product, zip_longest

from hall_action import partitions
from rectangle_checks import jacobi


@cache
def graphs(n):
    if not n:
        return ((),)
    return tuple(d + (m,) for d in graphs(n - 1)
                 for m in range(d[-1] + 2 if d else 1))


def corners(shape):
    for i, part in enumerate(shape):
        if i == len(shape) - 1 or part > shape[i + 1]:
            row = (part - 1,) if part > 1 else ()
            yield i, shape[:i] + row + shape[i + 1:]


@cache
def tableau(shape):
    if not shape:
        return ((0, ()),)
    return tuple((i, (i > j,) + tail) for i, smaller in corners(shape)
                 for j, tail in tableau(smaller))


@cache
def above_square(shape):
    if len(shape) < 2 or shape[1] < 2:
        return 0
    if shape == (2, 2):
        return 1
    return sum(above_square(smaller) for i, smaller in corners(shape))


@cache
def smaller_letters(d, size):
    terms = Counter()
    for selected in combinations(range(len(d)), size):
        minus = tuple(d[i] - sum(i - d[i] <= v < i for v in selected)
                      for i in range(len(d)))
        cost = sum(minus[i] for i in selected)
        new = tuple(k for i, k in enumerate(minus) if i not in selected)
        terms[new, cost] += 1
    return tuple(terms.items())


@cache
def monomial(d, content):
    if len(content) < 2:
        return (1,)
    result = [0] * (sum(d) + 1)
    for (prefix, shift), count in smaller_letters(d, content[0]):
        for i, value in enumerate(monomial(prefix, content[1:])):
            result[i + shift] += count * value
    return tuple(result)


@cache
def schur(d, shape):
    out = [0] * (sum(d) + 1)
    for content, sign in jacobi(shape):
        for i, value in enumerate(monomial(d, content)):
            out[i] += sign * value
    assert min(out) >= 0
    return tuple(out)


def subtract(f, g):
    return tuple(x - y for x, y in zip_longest(f, g, fillvalue=0))


def divide(f):
    """Exact quotient by q-1 in ascending order."""
    result = []
    acc = 0
    for x in f:
        acc -= x
        result.append(acc)
    assert acc == 0
    return tuple(result[:-1])


def local(d, j, shape):
    lower = schur(d[:j] + (d[j] - 1,) + d[j + 1:], shape)
    middle = schur(d, shape)
    upper = schur(d[:j] + (d[j] + 1,) + d[j + 1:], shape)
    diff = subtract((0,) + subtract(middle, lower), subtract(upper, middle))
    return divide(divide(diff))


def recover_tails(defects):
    if len(defects) == 1:
        yield defects[0]
        return
    k = len(defects) // 2
    weak = []
    strict = []
    for ordinary, weighted in zip(defects[:k], defects[k:]):
        forced = divide(subtract(weighted, ordinary))
        strict.append(forced)
        weak.append(subtract(ordinary, forced))
    yield from recover_tails(weak)
    yield from recover_tails(strict)


def verify(n):
    totals = Counter()
    for shape in partitions(n):
        factor = above_square(shape)
        for d in graphs(n):
            descent = [0] * (sum(d) + 1)
            for _, rev in tableau(shape):
                exponent = sum(v * c for v, c in zip(d[:0:-1], rev))
                descent[exponent] += 1
            drop = [0] + [1 + d[b - 1] - d[b] for b in range(1, n)]
            cost = sum((m - t) * drop[j - t] for j, m in enumerate(d)
                       for t in range(1, m))
            gap = divide(divide(subtract(descent, schur(d, shape))))
            assert min(gap, default=0) >= 0 and sum(gap) == cost * factor
            totals["global"] += 1
            totals["nonzero"] += bool(sum(gap))
            for j, m in enumerate(d):
                if not m or m > d[j - 1] or (j + 1 < n and d[j + 1] > m):
                    continue
                c = local(d, j, shape)
                assert min(c, default=0) >= 0 and sum(c) == drop[j - m] * factor
                totals["local"] += 1
                if any(d[j + 1:]):
                    continue
                tests = [local(d[:j + 1] + suffix, j, shape)
                         for suffix in product((0, 1), repeat=n - j - 1)]
                for piece in recover_tails(tests):
                    assert min(piece, default=0) >= 0
                    totals["ribbon"] += 1
    print(n, len(graphs(n)), dict(totals), flush=True)
    schur.cache_clear()
    monomial.cache_clear()
    smaller_letters.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O")
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for n in range(1, limit + 1):
        verify(n)
