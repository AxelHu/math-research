"""Independent recovery checks by log coefficients and all-length support tests.

No graph libraries. Stop the series at the stated length cutoff. Every lower
bound in the two-scale test is computed by minimizing over connected sets.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations

from graph_adjoint import Lie, connected, multiplicity


def graphs(n):
    possible = list(combinations(range(n), 2))
    for k in range(len(possible) + 1):
        yield from combinations(possible, k)


def independent_sets(n, edges):
    for k in range(n + 1):
        for subset in combinations(range(n), k):
            if all(a not in subset or b not in subset for a, b in edges):
                yield subset


def connected_sets(n, edges):
    for k in range(1, n + 1):
        for subset in combinations(range(n), k):
            hits = {subset[0]}
            for _ in subset:
                for a, b in edges:
                    if a in subset and b in subset and (a in hits or b in hits):
                        hits.update([a, b])
            if len(hits) == k:
                closed = set(subset)
                for a, b in edges:
                    if a in hits or b in hits:
                        closed.update([a, b])
                yield k, closed


def logarithm(faces):
    """Compute the coefficient of -X_w (dP/dX_w) / P for X_w of degree one."""
    terms = [(e, (-1) ** (len(e) + 1)) for e in faces if e]

    @lru_cache(None)
    def rank(root, weight):
        if not weight[root]:
            return 0
        result = 0
        for face, sign in terms:
            if all(weight[i] for i in face):
                if root in face:
                    result += sign * (len(face) == sum(weight))
                else:
                    rest = tuple(a - int(i in face) for i, a in enumerate(weight))
                    result += sign * rank(root, rest)
        return result

    return rank


def order(values):
    degree = -1
    for i in range(len(values)):
        if values[0]:
            degree = i
        values = [b - a for a, b in zip(values, values[1:])]
        assert all(value >= 0 for value in values)
    return degree


def reconstruct(n, edges, faces):
    rank = logarithm(faces)
    found = []
    direct = Lie(n, edges) if n <= 4 else None
    for x in range(n):
        for y in [None] + [v for v in range(n) if v != x]:
            root = next(v for v in range(n) if v != x and v != y)
            axis = []
            for m in range(1, n + 1):
                w = tuple(m if v == x else 2 if v == y else 1 for v in range(n))
                r = rank(root, w)
                if direct is not None:
                    assert r == len(direct.piece(w))
                axis.append(r)
            degree = order(axis)
            if y is None:
                ordinary = degree
            else:
                assert degree - ordinary in (0, 1)
                if ordinary < degree:
                    found.append((x, y))
    assert set(found) == set(edges) | {(y, x) for x, y in edges}


def costs(faces, supports, j):
    result = {}
    for face in faces:
        if len(face) < j + 2:
            continue
        E = set(face)
        for cardinality, closed in supports:
            if cardinality >= result.get(len(E), 10**6):
                break
            if len(E - closed) < j:
                result[len(E)] = cardinality
                break
    return tuple(sorted(result.items()))


@lru_cache(None)
def support(trials, j, p, bound):
    complete = set()
    primary = set()
    secondary = set()
    for e, minimum in trials:
        d = e - j - 2
        for k in range(1, bound.bit_length() + 1):
            if p**k * minimum + e > bound:
                break
            if multiplicity(p, k, d):
                complete.update(range(e + p**k * minimum, bound + 1, p**k))
        if d % (2 * (p - 1)) == 0:
            primary.update(range(e + p * minimum, bound + 1, p))
        if d >= 2 * p - 1 and (d - 2 * p + 1) % (2 * (p - 1)) == 0:
            secondary.update(range(e + p * p * minimum, bound + 1, p * p))
    assert complete == primary | secondary
    return len(complete), len(secondary - primary)


def run():
    for n in range(3, 6):
        recon = 0
        checked = 0
        for edges in graphs(n):
            faces = list(independent_sets(n, edges))
            if len(faces[-1]) < 3:
                continue
            if connected(n, edges):
                reconstruct(n, edges, faces)
                recon += 1
            supports = list(connected_sets(n, edges))
            for j in range(1, len(faces[-1]) - 1):
                trials = costs(faces, supports, j)
                for p in (2, 3, 5):
                    support(trials, j, p, 256)
                    checked += 1
        print("bounded counts", n, recon, checked)
    for leaves in (6, 8, 12, 24, 50, 96):
        # On a star the centre alone hits every leaf.
        shown = Counter()
        for j in range(1, leaves - 1):
            trials = tuple((e, 1) for e in range(j + 2, leaves + 1))
            for p in (2, 3, 5, 7):
                _, second = support(trials, j, p, 1024)
                shown[p] += second
        print("secondary lengths", leaves, dict(shown))


if __name__ == "__main__":
    run()
