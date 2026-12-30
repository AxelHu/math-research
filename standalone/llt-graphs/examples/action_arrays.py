#!/usr/bin/env python3
"""The leading flag formula in actions.tex, with integer exponents.

Each of a copies of the marked group contributes g coordinates.
The last r coordinates come from separate unmarked branches.
Step positions start at zero in the code.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd


@cache
def normalized_columns(e, d):
    """Apery sets closed under +e and +d, with minimum zero."""
    assert gcd(e, d) == 1
    values = [0]*e
    result = []

    def extend(alpha):
        beta = (alpha+d) % e
        if not beta:
            result.append(tuple(values))
            return
        for v in range(beta, values[alpha]+d+1, e):
            values[beta] = v
            extend(beta)

    extend(0)
    return tuple(result)


def profiles(e, d, g, a, r, cutoff):
    """Enumerate all orders before assigning steps, by normalized columns."""
    def extend(cols, used):
        i = len(cols)
        if i == g*a+r:
            yield cols, used
            return
        first = i < g*a and i % g == 0
        other = i < g*a and not first
        for base in normalized_columns(e, d):
            level = used+sum(v//e for v in base)
            limit = min(0, cutoff-level) if first else cutoff-level
            for shift in range(limit+1):
                col = tuple(base[(alpha-shift) % e]+shift for alpha in range(e))
                if other and not any(cols[-1][x]+d >= col[(x+d) % e] for x in range(e)):
                    continue
                yield from extend(cols+(col,), level+shift)

    yield from extend((), 0)


@cache
def assignments(steps):
    """All distinct step words, including the case of empty steps."""
    n = sum(steps)
    word = [0]*n
    result = []

    def choose(label, unused):
        if label == len(steps):
            result.append(tuple(word))
            return
        for positions in combinations(unused, steps[label]):
            for i in positions:
                word[i] = label
            choose(label+1, unused.difference(positions))

    choose(0, frozenset(range(n)))
    return tuple(result)


def conditions(e, d, g, a, cols):
    """Compile strict comparisons of orders once. Retain only tied step tests."""
    mandatory = []
    bridges = []
    power = sum((a-1-i//g) for i in range(g*a) if cols[i][0] > 0)
    bonus = []
    m = len(cols)
    for i, source in enumerate(cols):
        if i < g*a and i % g:
            edges = []
            for x in range(e):
                y = (x+d) % e
                if cols[i-1][x]+d > source[y]:
                    break
                if cols[i-1][x]+d == source[y]:
                    edges.append(((i-1)*e+x, i*e+y))
            else:
                assert edges
                bridges.append(edges)
        for x, v in enumerate(source):
            y = (x+d) % e
            if v+d == source[y]:
                mandatory.append((i*e+x, i*e+y))
            for j in range(m):
                # p_0^+ - p_d^+ cancels exactly the end term with i<j.
                for h in range(0 if i < j else 1, d if i < j else d+1):
                    y = (x+h) % e
                    w = cols[j][y]
                    if v+h < w:
                        power += 1
                    elif v+h == w:
                        bonus.append((i*e+x, j*e+y))
    return mandatory, bridges, power, bonus


def contributions(e, d, g, a, r, cutoff, types, mark=None):
    """Yield orders, colength, base degree and rise counts by flag type.

    Optional mark = (contact, step word counts) adds the exponent of
    the graph bundle only. Multiply by the ordinary flag factor outside.
    """
    types = tuple(types)
    assert a or r
    assert all(sum(xs) == e*(g*a+r) for xs in types)
    for cols, length in profiles(e, d, g, a, r, cutoff):
        tests, bridges, power, bonus = conditions(e, d, g, a, cols)
        result = {nu: Counter() for nu in types}
        for nu in types:
            for steps in assignments(nu):
                if any(steps[i] < steps[j] for i, j in tests):
                    continue
                if any(all(steps[i] < steps[j] for i, j in edges) for edges in bridges):
                    continue
                degree = sum(steps[i] < steps[j] for i, j in bonus)
                if mark:
                    c, sizes = mark
                    for b, size in enumerate(sizes):
                        for i, col in enumerate(cols):
                            for x, v in enumerate(col):
                                degree += size*sum(
                                    t < v or (t == v and b < steps[i*e+x])
                                    for t in range(x, c, e))
                result[nu][degree] += 1
        yield cols, length, power, result


def arrays(e, d, g, a, r, cutoff, types, mark=None):
    """Sum the labeled contributions, retaining the colength grading."""
    types = tuple(types)
    result = {nu: Counter() for nu in types}
    for _, length, power, terms in contributions(e, d, g, a, r, cutoff, types, mark):
        for nu, row in terms.items():
            for degree, x in row.items():
                result[nu][length, power+degree] += x
    return result
