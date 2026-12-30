#!/usr/bin/env python3
"""Box data and direct tableau sums for cumulants.tex.

Use positions (column, row) from zero in French coordinates. Each diagram
is supplied as a list of its actual cells. Integer shifts of its content
are allowed. No geometry or computer algebra package is needed.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial

from action_arrays import assignments
from hall_action import partitions
from rectangle_checks import jacobi


def skew(lam, mu=(), offset=0):
    assert len(mu) <= len(lam)
    return tuple((x+offset, y) for y, size in enumerate(lam)
                 for x in range(mu[y] if y < len(mu) else 0, size))


def pair(i, j):
    return (i, j) if i < j else (j, i)


def path_minimum(edges):
    """Compute the sum over paths and check the forest assumption."""
    left = set(edges)
    minimum = 0
    while left:
        i, j = left.pop()
        seen = {i, j}
        while True:
            touching = [e for e in left if set(e) & seen]
            if not touching:
                break
            for e in touching:
                assert len(set(e) & seen) == 1
                seen.update(e)
                left.remove(e)
        minimum += (len(seen)-1)//2
    return minimum


class Diagram:
    def __init__(self, shapes):
        self.shapes = shapes
        self.columns = tuple((i, x) for i, s in enumerate(shapes)
                             for x in sorted({c for c, _ in s}, reverse=True))
        positions = []
        for j, (i, x) in enumerate(self.columns):
            for col, y in shapes[i]:
                if col == x:
                    positions.append((x-y, j, i, x, y))
        positions.sort()
        self.order = tuple(positions)
        self.n = n = len(positions)
        self.which = [u[2] for u in positions]
        self.col = [u[1] for u in positions]
        self.bycol = [tuple(v for v in range(n) if self.col[v] == j)
                      for j in range(len(self.columns))]
        self.row = []
        self.vertical = []
        self.gamma = []
        self.external = []
        self.parts = {p: [] for p in combinations(range(len(self.columns)), 2)}
        for i, j in combinations(range(n), 2):
            c, h, a, x, y = positions[i]
            z, b, k, u, v = positions[j]
            if a == k and x+1 == u and y == v:
                self.row.append((i, j))
            if a == k and x == u and y == v+1:
                self.vertical.append((i, j))
            if z == c or (z == c+1 and b < h):
                self.gamma.append((i, j))
                self.parts[pair(h, b)].append((i, j))
            if a != k and (z == c or (z == c+1 and k < a)):
                self.external.append((i, j))
                assert (i, j) in self.gamma
        self.minimum = Counter()
        self.internal = 0
        greedy = tuple(y-min(positions[j][4] for j in self.bycol[h])
                       for _, h, _, _, y in positions)
        assert self.valid(greedy)
        for (h, k), edges in self.parts.items():
            a, b = self.columns[h][0], self.columns[k][0]
            best = path_minimum(edges)
            assert best == sum(greedy[i] > greedy[j] for i, j in edges)
            if a == b:
                self.internal += best
                for edge in set(self.row) & set(edges):
                    assert path_minimum(set(edges)-{edge}) == best
            else:
                self.minimum[pair(a, b)] += best
        for edge in self.row:
            assert edge in self.gamma
        for edge in self.vertical:
            assert edge not in self.gamma

    def valid(self, word):
        return (all(word[i] > word[j] for i, j in self.vertical)
                and all(word[i] <= word[j] for i, j in self.row))

    def counts(self, word):
        seen = Counter(pair(self.which[i], self.which[j])
                       for i, j in self.external if word[i] > word[j])
        assert all(seen[p] >= m for p, m in self.minimum.items())
        assert sum(word[i] > word[j] for i, j in self.gamma) == sum(seen.values())+self.internal
        return seen


@cache
def blocks(n):
    """Restricted growth words, one for each partition of [n]."""
    if n == 0:
        return ((),)
    return tuple(row+(x,) for row in blocks(n-1) for x in range(max(row, default=-1)+2))


def schur(mono, n):
    result = {}
    for lam in partitions(n):
        coord = Counter()
        for nu, v in jacobi(lam):
            for deg, c in mono[nu].items():
                coord[deg] += v*c
        assert not -coord, (lam, -coord)
        if +coord:
            result[lam] = +coord
    return result


def divide(row, power):
    """Exact division by (q-1)^power; retain other parameters."""
    for _ in range(power):
        quotient = Counter()
        for (q, t), c in row.items():
            if c:
                for i in range(q):
                    quotient[i, t] += c
        check = Counter()
        for (q, t), c in quotient.items():
            check[q+1, t] += c
            check[q, t] -= c
        assert check == row
        row = quotient
    return row


def coefficient(exponents, colors, t=0):
    out = Counter()
    r = max(colors)+1
    for pi in blocks(r):
        order = max(pi)
        power = sum(c for (i, j), c in exponents.items() if pi[colors[i]] == pi[colors[j]])
        out[power, t] += (-1)**order*factorial(order)
    return out


def skew_test(shapes):
    data = Diagram(shapes)
    pairs = tuple(combinations(range(len(shapes)), 2))
    possibilities = product(*(range(data.minimum[p]+1) for p in pairs))
    outputs = {(shift, colors): {} for shift in possibilities for colors in blocks(len(shapes))}
    for mu in partitions(data.n):
        frequencies = Counter()
        for w in assignments(mu):
            if data.valid(w):
                counts = data.counts(w)
                frequencies[tuple(counts[p] for p in pairs)] += 1
        for (shift, colors), mono in outputs.items():
            numerator = Counter()
            for record, mult in frequencies.items():
                weight = {p: x-y for p, x, y in zip(pairs, record, shift)}
                for deg, c in coefficient(weight, colors).items():
                    numerator[deg] += c*mult
            mono[mu] = divide(numerator, max(colors))
    return len(outputs), sum(sum(map(len, schur(m, data.n).values())) for m in outputs.values())


def skew_suite():
    square = skew((2, 2))
    hook = skew((2, 1))
    single = skew((1,))
    domino = skew((1, 1))
    cases = [
        [square], [square, single], [single, square, single], [square, domino],
        [square, hook], [domino, square, single], [square, square],
        [skew((3, 3), (1,)), skew((1, 1), offset=1)],
        [skew((3, 3, 1), (1,)), single],
        [skew((3, 3, 2), (2, 1)), domino],
        [skew((4, 3), (2,)), single, single],
        [skew((3, 2, 1), (2, 1)), domino, single],
        [domino, domino, domino], [hook, skew((2,)), domino],
        [single]*6
    ]
    for beta in ((2, 1), (2, 2), (3,), (2, 1, 1)):
        for offset in (-1, 0, 1):
            cases.append([skew(beta, offset=offset), single, domino])
    size = entries = 0
    for shapes in cases:
        count, support = skew_test(shapes)
        size += count
        entries += support
    print('Skew tuples, colored shifts, Schur support', len(cases), size, entries, flush=True)


if __name__ == '__main__':
    skew_suite()
