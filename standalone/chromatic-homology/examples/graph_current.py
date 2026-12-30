"""Separate checks with symmetric pairs and the actual wedge differential.

The Lie brackets are calculated in trace words by graph_adjoint.
For current homology the label algebra is Z[t]/t^m.
"""

from collections import Counter
from itertools import product
from math import gcd
from graph_adjoint import Lie, star, smith, invariant_factors


def parts(weight):
    return product(*(range(a + 1) for a in weight))


def leq(a, b):
    return all(x <= y for x, y in zip(a, b))


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


class Pairs:
    def __init__(self, lie, weight):
        self.lie = lie
        self.weight = weight
        self.degrees = {}
        self.basis = {}
        self.brackets = {}
        for w in parts(weight):
            self.degrees[w] = []
            for i, v in enumerate(lie.piece(w).rows.values()):
                self.degrees[w].append((w, i))
                self.basis[w, i] = v

    def bracket(self, a, b):
        if (a, b) not in self.brackets:
            c = Counter()
            for w, s in self.basis[a].items():
                for u, t in self.basis[b].items():
                    c[self.lie.normal(w + u)] += s * t
                    c[self.lie.normal(u + w)] -= s * t
            g = plus(a[0], b[0])
            coords = self.lie.piece(g).coords({w: x for w, x in c.items() if x})
            self.brackets[a, b] = {(g, i): z for i, z in coords.items()}
        return self.brackets[a, b]

    def pairs(self, w):
        for u in self.degrees:
            if leq(u, w):
                for a in self.degrees[u]:
                    for b in self.degrees[minus(w, u)]:
                        if a <= b:
                            yield a, b

    def killing(self):
        index = {t: i for i, t in enumerate(self.pairs(self.weight))}
        cols = []
        for x in self.basis:
            if sum(x[0]) == 1:
                for a, b in self.pairs(minus(self.weight, x[0])):
                    c = Counter()
                    for u, z in self.bracket(x, a).items():
                        c[index[min(u, b), max(u, b)]] += z
                    for u, z in self.bracket(x, b).items():
                        c[index[min(a, u), max(a, u)]] += z
                    cols.append({u: z for u, z in c.items() if z})
        return smith(len(index), cols)

    def wedges(self, d, m):
        for a, b in self.pairs(self.weight):
            for i in range(m):
                j = d - i
                if 0 <= j < m and (a, i) < (b, j):
                    yield (a, i), (b, j)

    def current(self, d, m):
        index = {x: i for i, x in enumerate(self.wedges(d, m))}
        project = []
        for (a, i), (b, j) in index:
            project.append(self.bracket(a, b) if i + j < m else {})
        # Bracket onto g of the prescribed weight, checked via integral Smith.
        h = len(self.degrees[self.weight]) if d < m else 0
        assert smith(h, [{x[1]: v for x, v in t.items()} for t in project]) == (0, [])
        cols = []
        for a in self.basis:
            rem = minus(self.weight, a[0])
            for b, c in self.pairs(rem):
                if a > b:
                    continue
                for i, j in product(range(m), repeat=2):
                    k = d - i - j
                    if not (0 <= k < m and (a, i) < (b, j) < (c, k)):
                        continue
                    triple = ((a, i), (b, j), (c, k))
                    col = Counter()
                    for _ in range(3):
                        (x, r), (y, s), z = triple
                        if r + s < m:
                            for u, t in self.bracket(x, y).items():
                                v = (u, r + s)
                                if v < z:
                                    col[index[v, z]] += t
                                elif v > z:
                                    col[index[z, v]] -= t
                        triple = triple[1:] + triple[:1]
                    check = Counter()
                    for t, p in col.items():
                        for r, x in project[t].items():
                            check[r] += p * x
                    assert not any(check.values())
                    cols.append({u: z for u, z in col.items() if z})
        f, tors = smith(len(index), cols)
        return f - h, tors


def check(lie, weight, truncations):
    assert sum(weight) >= 3
    P = Pairs(lie, weight)
    f, tor, _ = lie.check(weight)[1]
    assert P.killing() == (f, tor)
    h = 0 if any(x % 2 for x in weight) else len(lie.piece(tuple(x // 2 for x in weight)))
    groups = []
    for m in truncations:
        for d in range(2 * m - 1):
            actual = P.current(d, m)
            if 0 < d < m:
                expected = (f, tor)
            elif d == m:
                expected = (
                    0,
                    invariant_factors(
                        [m] * (f - h) + [m // gcd(2, m)] * h + [gcd(m, t) for t in tor]
                    ),
                )
            else:
                expected = (0, [])
            assert actual == expected, (weight, f, tor, h, m, d, actual, expected)
            if d == m:
                groups.append((m, Counter(actual[1])))
    print("pairs", weight, f, tor, h, groups)


if __name__ == "__main__":
    for w in [(1, 2), (2, 2), (2, 3), (2, 4), (4, 4), (6, 2)]:
        check(Lie(2, [(0, 1)]), w, (2, 3, 4))
    for e in [[(0, 1), (1, 2)], [(0, 1), (0, 2), (1, 2)]]:
        check(Lie(3, e), (2, 2, 2), (2, 3, 4))
    for n in (2, 3, 4):
        check(*star(n, 3), (2, 3, 4, 6))
