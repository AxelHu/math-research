"""Independent exact checks of the branch and matrix rules.

Compute ranks by fraction-free elimination on the PBW symbol equations,
without using graph or matrix rules to choose the pivots. Compare entire
tag distributions as an additional finite check; the paper does not require
agreement of those two distributions.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from random import Random

from fusion_bases import (above, chord_list, combine, gluing_applies, intervals,
                          labels, list_rule, profile, terminal_order)
from fusion_characters import expansion, branches
from fusion_rules import Span, padded, partitions, shift


def simple_terms(M, i):
    """Highest coefficient of each power of the simple variable.

    This variable contributes two shear steps to its highest term and the
    free upper matrix entry is used nowhere else. Hold that exponent fixed
    and expand the two ordinary shears on every other entry.
    """
    terms = [((), 0, 1)]
    for a, b in M:
        if (a, b) == (i, i+1):
            choices = [((a, b), 2, 1)]
        elif a == i:
            choices = [((a, b), 0, 1), ((a+1, b), 1, -1)]
        elif b == i+1:
            choices = [((a, b), 0, 1), ((a, b-1), 1, 1)]
        else:
            choices = [((a, b), 0, 1)]
        terms = [(t+(z,), h+k, c*s) for t, h, c in terms for z, k, s in choices]
    for t, h, c in terms:
        yield (h, tuple(sorted(t))), c


def corner_terms(M, i, j):
    """Choose a nonempty subset of factors to replace by rank-one entries."""
    for mask in range(1, 1 << len(M)):
        left, right, rest = [], [], []
        for k, (a, b) in enumerate(M):
            if mask >> k & 1:
                if not i <= a < b <= j:
                    break
                left.append(a)
                right.append(b)
            else:
                rest.append((a, b))
        else:
            yield (len(left), tuple(left), tuple(sorted(right)), tuple(rest)), 1


def coefficient_rows(Ms, terms):
    rows = defaultdict(Counter)
    for i, M in enumerate(Ms):
        for tag, value in terms(M):
            rows[tag][i] += value
    reduced = defaultdict(Span)
    for tag, row in rows.items():
        if tag[0]:
            reduced[tag[0]].insert({j: x for j, x in row.items() if x})
    return [(d, row) for d in sorted(reduced, reverse=True)
            for row in reduced[d].pivots.values()]


@cache
def relations(difference, degree):
    Ms = intervals(difference, degree)
    m = len(difference)
    simple = {i: coefficient_rows(Ms, lambda x: simple_terms(x, i))
              for i in range(m-1)}
    corners = {(i, j): coefficient_rows(Ms, lambda x: corner_terms(x, i, j))
               for i, j in combinations(range(m), 2)}
    return len(Ms), simple, corners


def prepare(P, difference, degree):
    count, simple, corners = relations(difference, degree)
    S = Span()
    for i, L in simple.items():
        for k, row in L:
            if k > P[i]-P[i+1]:
                S.insert(row)
    return count, S, corners


def dimension(P, D, setup):
    count, S, corners = setup
    Q = Span()
    Q.pivots = S.pivots.copy()
    for (i, j), L in corners.items():
        for k, row in L:
            if 2*k > P[i]-P[j]-D[i][j]:
                Q.insert(row)
    return count-len(Q.pivots)


def check(P, nu, d, setup, L, stats):
    count, S, _ = setup
    actual = count-len(S.pivots)
    assert actual == sum(L.values()), (P, nu, d, actual, L)
    exact, Q = list_rule(P, nu, d)
    assert sum(Q.values()) <= actual
    if exact:
        assert L == Q, (P, nu, d, L, Q)
    stats['matrix exact'] += exact
    stats['spaces'] += 1
    stats['tags'] += len(L)
    stats['max tags'] = max(stats['max tags'], len(L))
    for D in L:
        chord_list(D)
        if P[0] <= 5:
            assert gluing_applies(D)
        want = sum(c for E, c in L.items() if above(E, D))
        got = dimension(P, D, setup)
        assert got == want, (P, nu, d, D, want, got)
        stats['multi-term'] += want != actual


def direct(bound):
    """All pairs in the indicated small range, including multiplicity one."""
    stats = Counter()
    for size in range(1, bound+1):
        for p in partitions(size, size):
            if len(p) >= 6:
                continue
            for t in partitions(size, p[0]):
                if not len(p) <= len(t) <= 6:
                    continue
                m = max(len(p)+1, len(t))
                P, nu = padded(p, m), padded(t, m)
                law = labels(P, nu)
                reference = defaultdict(Counter)
                for (E, d), n in expansion(p, t).items():
                    reference[d][terminal_order(E, m)] += n
                assert law == reference, (P, nu, law, reference)
                stats['shapes'] += 1
                for d, L in law.items():
                    difference = tuple(a-b for a, b in zip(P, nu))
                    check(P, nu, d, prepare(P, difference, d), L, stats)
            expansion.cache_clear()
            branches.cache_clear()
        relations.cache_clear()
    print('direct', bound, sorted(stats.items()), flush=True)


def examples():
    P, nu = (7, 4, 2, 0), (5, 4, 3, 1)
    x, y = profile((1, 2, 2, 0)), profile((1, 2, 0, 0))
    law = labels(P, nu)
    assert len(law[3]) == 3
    assert combine(law, lambda E: above(E, x) and above(E, y))[3] == 1
    setup = prepare(P, (2, 0, -1, -1), 3)
    mx = tuple(tuple(map(max, a, b)) for a, b in zip(x, y))
    assert [dimension(P, D, setup) for D in (x, y, mx)] == [2, 2, 1]
    P, t = (6, 4, 2), (4, 4, 2, 2)
    E = tuple(tuple(2*int(i != j) for j in range(4)) for i in range(4))
    D = tuple(tuple(2*min(abs(i-j), 4-abs(i-j)) for j in range(4)) for i in range(4))
    weight = expansion(P, t, False)
    assert weight[E, 2] == weight[D, 2] == 1
    P, t = (4, 2, 2, 0), (3, 2, 2, 1)
    assert list_rule(P, t, 2) == (False, Counter())
    assert sum(labels(P, t)[2].values()) == 1
    print('examples', 'OK', flush=True)


def sample(m, rng, limit):
    """Draw bounded higher-rank spaces, retaining cases with several tags."""
    stats = Counter()
    for _ in range(limit):
        degree = rng.randint(2, 6)
        moves = rng.choices(list(combinations(range(m), 2)), k=degree)
        difference = (0,)*m
        for i, j in moves:
            difference = shift(difference, j, i)
        Ms = intervals(difference, degree)
        if not 3 <= len(Ms) <= 60:
            continue
        gaps = [max(0, difference[i]-difference[i+1])+rng.randint(0, 3)
                for i in range(m-1)]
        P = tuple(sum(gaps[i:]) for i in range(m))
        nu = tuple(v-u for u, v in zip(difference, P))
        if (P[0] < 6 or min(nu) <= 0
                or sum(sum(difference[:i]) for i in range(m)) > 18):
            continue
        setup = prepare(P, difference, degree)
        if len(Ms)-len(setup[1].pivots) < 2:
            continue
        L = labels(P, nu)[degree]
        assert sum(L.values()) == len(Ms)-len(setup[1].pivots)
        if len(L) >= 2:
            check(P, nu, degree, setup, L, stats)
        if relations.cache_info().currsize > 300:
            relations.cache_clear()
    print('sample', m, limit, sorted(stats.items()), flush=True)


if __name__ == '__main__':
    import sys
    examples()
    direct(int(sys.argv[1]) if len(sys.argv) >= 2 else 10)
    if len(sys.argv) >= 3:
        generator = Random(289)
        for rank in range(5, 9):
            sample(rank, generator, int(sys.argv[2]))
