"""Integral calculations in trace words, without distinct copies or group cohomology.

A weight is a tuple in vertex order. A tuple of vertices denotes a trace
in the greedy normal form or, in an independent-set argument, a face.
All integer row operations are unimodular.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from chromatic_slice import smith, invariant_factors


def subtract(weight, face):
    return tuple(n - int(i in face) for i, n in enumerate(weight))


def add_scaled(v, c, w):
    for i, x in w.items():
        a = v.get(i, 0) + c * x
        if a:
            v[i] = a
        else:
            v.pop(i, None)


class Lattice:
    """A triangular integral basis, retaining nonunit pivot values."""

    def __init__(self, vectors):
        self.rows = {}
        for v in vectors:
            while v:
                i = min(v)
                if v[i] < 0:
                    v = {j: -x for j, x in v.items()}
                if i not in self.rows:
                    self.rows[i] = v
                    break
                w = self.rows[i]
                if v[i] < w[i]:
                    v, w = w, v
                    self.rows[i] = w
                add_scaled(v, -(v[i] // w[i]), w)
        self.index = {i: k for k, i in enumerate(self.rows)}

    def __len__(self):
        return len(self.rows)

    def coords(self, v):
        out = {}
        while v:
            i = min(v)
            w = self.rows[i]
            c, r = divmod(v[i], w[i])
            assert not r
            out[self.index[i]] = c
            add_scaled(v, -c, w)
        return out


class Lie:
    def __init__(self, v, edges):
        self.v = v
        self.conflict = [{i} for i in range(v)]
        for i, j in edges:
            self.conflict[i].add(j)
            self.conflict[j].add(i)
        self.words = {(): ()}
        self.pieces = {}

    def normal(self, word):
        if word not in self.words:
            forbidden = set()
            best = len(self.conflict)
            for j, a in enumerate(word):
                if a not in forbidden and a < best:
                    best, pos = a, j
                    if not best:
                        break
                forbidden.update(self.conflict[a])
            self.words[word] = (best,) + self.normal(word[:pos] + word[pos + 1 :])
        return self.words[word]

    def adjoint(self, i, v):
        out = Counter()
        for w, c in v.items():
            out[self.normal((i,) + w)] += c
            out[self.normal(w + (i,))] -= c
        return {u: c for u, c in out.items() if c}

    def spanning(self, weight):
        for i, n in enumerate(weight):
            if n:
                if sum(weight) == 1:
                    yield {(i,): 1}
                else:
                    lower = self.piece(subtract(weight, (i,)))
                    for v in lower.rows.values():
                        yield self.adjoint(i, v)

    def piece(self, weight):
        if weight not in self.pieces:
            self.pieces[weight] = Lattice(self.spanning(weight))
        return self.pieces[weight]

    def faces(self, weight, j):
        for e in combinations((v for v in range(self.v) if weight[v]), j):
            if all(a not in self.conflict[b] for a, b in combinations(e, 2)):
                yield e

    def matrices(self, weight):
        previous_offsets = {}
        for j in range(self.v + 1):
            cols, offsets = [], {}
            for face in self.faces(weight, j):
                offsets[face] = len(cols)
                piece = self.piece(subtract(weight, face))
                for v in piece.rows.values():
                    col = {}
                    for t, i in enumerate(face):
                        smaller = face[:t] + face[t + 1 :]
                        target = self.piece(subtract(weight, smaller))
                        for r, c in target.coords(self.adjoint(i, v)).items():
                            col[previous_offsets[smaller] + r] = (-1) ** t * c
                    cols.append(col)
            previous_offsets = offsets
            yield cols
        yield []

    def compute(self, weight):
        matrices = list(self.matrices(weight))
        ranks = [0]
        torsion = []
        for after, before in zip(matrices, matrices[1:]):
            for c in before:
                check = {}
                for r, a in c.items():
                    add_scaled(check, a, after[r])
                assert not check
            free, tor = smith(len(after), before)
            torsion.append(tor)
            ranks.append(len(after) - free)
        return [
            (len(m) - ranks[i] - ranks[i + 1], t, len(m))
            for i, (t, m) in enumerate(zip(torsion, matrices))
        ]

    def check(self, weight):
        result = self.compute(weight)
        chi = sum((-1) ** (i + 1) * rank for i, (_, _, rank) in enumerate(result))
        for j, (r, tor, _) in enumerate(result):
            assert r == (chi if j == 1 else 0), (self.conflict, weight, j, result)
            orders = []
            if j:
                for p in range(2, max(weight) + 1):
                    if any(p % i == 0 for i in range(2, p)):
                        continue
                    face = tuple(i for i, n in enumerate(weight) if n % p)
                    if any(a in self.conflict[b] for a, b in combinations(face, 2)):
                        continue
                    d = len(face) - j - 2
                    if d < 0:
                        continue
                    rest = subtract(weight, face)
                    k = 0
                    while any(rest) and all(a % p == 0 for a in rest):
                        k += 1
                        rest = tuple(a // p for a in rest)
                        orders += [p] * (len(self.piece(rest)) * multiplicity(p, k, d))
            assert tor == invariant_factors(orders), (self.conflict, weight, j, result, orders)
        return result


@lru_cache(None)
def multiplicity(p, k, d):
    c = [1] + [0] * d
    for i in range(1, k + 1):
        u = 2 * (p**i - 1)
        for j in range(u, d + 1):
            c[j] += c[j - u]
        if i < k:
            for j in range(d, u, -1):
                c[j] += c[j - u - 1]
    return c[d]


def star(n, s):
    return Lie(1 + s, [(0, i) for i in range(1, s + 1)]), (n,) + (1,) * s


def show(L, weight):
    ans = L.check(weight)
    print(
        weight,
        [r for _, _, r in ans],
        ans[1][0],
        [(j, dict(Counter(tor))) for j, (_, tor, _) in enumerate(ans) if tor],
    )


def connected(v, edges):
    seen = {0}
    for _ in range(v):
        for i, j in edges:
            if i in seen or j in seen:
                seen.update([i, j])
    return len(seen) == v


def sweep():
    for v, total in [(2, 9), (3, 9), (4, 8), (5, 7), (6, 6)]:
        all_edges = list(combinations(range(v), 2))
        weights = [
            w
            for w in combinations_with_replacement(range(1, total - v + 2), v)
            if sum(w) <= total
        ]
        count = Counter()
        graphs = 0
        for e in range(v - 1, len(all_edges) + 1):
            for graph in combinations(all_edges, e):
                if not connected(v, graph):
                    continue
                graphs += 1
                L = Lie(v, graph)
                for weight in weights:
                    a = L.check(weight)
                    count.update([tuple((j, tuple(t)) for j, (_, t, _) in enumerate(a) if t)])
        print("sweep", v, total, graphs, sum(count.values()), dict(count))


def mixed():
    # Mixed repeated weights, including several contributions for one prime.
    for w in [
        (2, 2, 1, 1, 1),
        (2, 2, 3, 1, 1),
        (3, 3, 1, 1, 1),
        (4, 4, 1, 1, 1),
        (2, 2, 1, 1, 1, 1),
    ]:
        L = Lie(len(w), [(0, 1)] + [(i % 2, i) for i in range(2, len(w))])
        show(L, w)
    for w in [(2, 2, 2, 1, 1, 1), (2, 2, 2, 1, 1, 1, 1)]:
        L = Lie(len(w), [(0, 1), (0, 2), (1, 2)] + [(i % 3, i) for i in range(3, len(w))])
        show(L, w)
    for w in [(3, 3, 3, 2), (3, 3, 1, 4), (3, 3, 1, 2), (2, 2, 2, 2)]:
        L = Lie(len(w), [(0, 3), (1, 3), (2, 3)])
        show(L, w)


if __name__ == "__main__":
    sweep()
    mixed()
    for n, s in [
        (2, 3),
        (3, 3),
        (4, 3),
        (5, 3),
        (6, 3),
        (8, 3),
        (9, 3),
        (2, 7),
        (4, 5),
        (4, 6),
        (3, 7),
    ]:
        show(*star(n, s))
