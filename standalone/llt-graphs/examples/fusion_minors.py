"""Extreme minors, terminal distances, and reduction in five coordinates.

Use coordinates 0,...,m-1 except for the center i in 1,...,m-1 as
in the paper. The minor of center i crosses the gap i-1 | i.
"""
from collections import Counter
from functools import cache
from itertools import combinations

from fusion_bases import (above, ballot_chains, chord_list, crossings, labels,
                          profile, terminal_order, validate)
from fusion_characters import delete, encode, graph, shorten
from fusion_rules import dominant, padded, partitions, plus


def indices(P, nu, order='letter'):
    """Read the actual leading data (levels, e) from all balanced LR chains."""
    validate(P, nu)
    m = len(P)
    a = tuple((x+1)//2 for x in P if x)
    b = tuple(x//2 for x in P if x >= 2)
    for chain in ballot_chains(a, b, nu):
        path, corr, heights = encode(chain)
        levels = tuple(padded(row, m-1) for row in path)
        V, count, E = graph(path, corr, order)
        e = [[corr.get((i, j), 0) for i in range(m-1)] for j in range(1, m)]
        x = [heights[v] for v in V]
        for i, j in V[:count]:
            low = max(y-d for y, d in zip(x[1:], E[0][1:]))
            k, rem = divmod(x[0]-low, 2)
            assert not rem and 0 <= k <= min(E[0][1:])
            E = delete(E, k)
            e[j-1][i] += k
            x = x[1:]
        yield (levels, tuple(map(tuple, e))), terminal_order(E, m)


def evaluate(index, order):
    """Run a specified index with the minimal preliminary shortening."""
    levels, e = index
    b = shorten(levels)
    V, count, E = graph(levels, b, order)
    for i, j in V[:count]:
        k = e[j-1][i]-b[i, j]
        assert 0 <= k <= min(E[0][1:])
        E = delete(E, k)
    return terminal_order(E, len(levels)-1)


def add(x, y):
    return tuple(tuple(plus(t, u) for t, u in zip(a, b, strict=True))
                 for a, b in zip(x, y, strict=True))


def data(m, i):
    h = min(i, m-i)
    total = tuple(2*int(j < i) for j in range(m))
    schur = tuple(int(j < i-h)+int(j < i+h) for j in range(m))
    return total, schur, h


@cache
def factor(m, i):
    P, nu, h = data(m, i)
    u = i-h
    levels = [[0]*(m-1) for _ in range(m+1)]
    for j in range(1, i+1):
        for a in range(j, m+1):
            levels[a][j-1] = 2 if j <= u else min(2, max(0, a+u+2-2*j))
    e = tuple(tuple(int(x == 1) for x in row) for row in levels[1:-1])
    index = tuple(map(tuple, levels)), e
    [(got, E)] = indices(P, nu)
    assert got == index and not any(map(max, E)) and sum(map(sum, e)) == h
    return index


def needed(P, nu, d, D):
    """Return the four orders forced by the diagonal bounds, clipped at 0."""
    cuts = ((2, 4, 2), (0, 3, 4), (1, 4, 1), (0, 2, 3))
    for i, (a, b, j) in enumerate(cuts, 1):
        f = sum(P[:j])-sum(nu[:j])
        r, rem = divmod(P[a]-P[b]-D[a][b], 2)
        if rem:
            raise ValueError("parity mismatch")
        yield i, max(0, d-f-r)


def obstruction(P, nu, d, D):
    if d < 0 or min(nu) < 0 or not dominant(P) or not dominant(nu):
        return True
    return not above(profile(P), D)


def metric(n, chords):
    points = [tuple(a < i <= b for a, b in chords) for i in range(n)]
    return tuple(tuple(sum(u != v for u, v in zip(x, y)) for y in points)
                 for x in points)


def tree(D):
    """Preserve the sides and terminal diagonal 24 while uncrossing."""
    M = list(chord_list(D))
    n = len(D)
    while pair := next(crossings(M), None):
        i, j = pair
        a, b, c, d = sorted(M[i]+M[j])
        rest = [e for k, e in enumerate(M) if k not in pair]
        for match in [((a, b), (c, d)), ((a, d), (b, c))]:
            trial = rest+list(match)
            H = metric(n, trial)
            if H[1][3] == D[1][3]:
                assert above(D, H) and H != D
                D, M = H, trial
                break
        else:
            raise AssertionError("no permitted uncrossing")
    return D


@cache
def law(P, nu):
    return labels(P, nu)


def count(P, nu, d, D):
    return sum(n for E, n in law(P, nu).get(d, {}).items() if above(E, D))


def reduce_five(P, nu, d, D):
    """The independent calculation by removing factors, then using a tree."""
    assert len(P) == 5
    steps = []
    while not obstruction(P, nu, d, D):
        for i, order in needed(P, nu, d, D):
            if order:
                X, Y, h = data(5, i)
                P = tuple(x-order*y for x, y in zip(P, X))
                nu = tuple(x-order*y for x, y in zip(nu, Y))
                d -= order*h
                steps.extend([i]*order)
                break
        else:
            T = tree(D)
            assert all(D[i][(i+1) % 5] == T[i][(i+1) % 5] for i in range(5))
            return steps, count(P, nu, d, T)
    return steps, 0


def example():
    from fusion_bases import list_rule
    from fusion_basis_check import dimension, prepare
    P, nu, d = (13, 10, 6, 5, 0), (10, 9, 7, 5, 3), 6
    D = metric(5, ((0, 3), (1, 3), (1, 4), (2, 4), (3, 4)))
    assert reduce_five(P, nu, d, D) == ([1, 2, 4], 1)
    splits = [(3, 4, 4, 3, 0), (1, 0, -2, -3, 0), (-1, -2, -4, -3, 0)]
    S = prepare(P, tuple(a-b for a, b in zip(P, nu)), d)
    assert dimension(P, D, S) == 1 and S[0]-len(S[1].pivots) == 11
    assert list_rule(P, nu, d)[1].total() == 7
    for amount, want in enumerate(([5, 2, 3], [1, 3, 1], [1]), 1):
        actual = []
        for group in combinations(splits, amount):
            M = tuple(tuple(max(abs(t[i]-t[j]) for t in group)
                            for j in range(5)) for i in range(5))
            actual.append(dimension(P, M, S))
        assert actual == want
        print(amount, 'splits, dimensions', actual)
    for E, c in law(P, nu)[d].items():
        assert c == 1
        print(''.join(str(E[a][b]) for a, b in combinations(range(5), 2)),
              ''.join(str(int(above(E, profile(t)))) for t in splits))


def check(bound):
    tally = Counter()
    for n in range(bound+1):
        for p in partitions(n, n):
            if len(p) >= 6:
                continue
            for q in partitions(n, p[0] if p else 0):
                if not len(p) <= len(q) <= 6:
                    continue
                m = max(5, len(p)+1, len(q))
                P, nu = padded(p, m), padded(q, m)
                for order in ('letter', 'back', 'row'):
                    for x, E in indices(P, nu, order):
                        for i in range(1, m):
                            y = add(x, factor(m, i))
                            assert evaluate(y, order) == E, (P, nu, i, x, E, order)
                            tally['transfers'] += 1
                if m == 5:
                    for d, tags in law(P, nu).items():
                        for E in tags:
                            steps, got = reduce_five(P, nu, d, E)
                            assert got == count(P, nu, d, E)
                            tally['labels'] += 1
                            tally['divisions'] += len(steps)
        law.cache_clear()
    print('through size', bound, sorted(tally.items()))


if __name__ == '__main__':
    import sys
    example()
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
