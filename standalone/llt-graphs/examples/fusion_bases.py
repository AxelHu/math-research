"""Two simultaneous-basis formulas. Zero-based indices throughout.

Pass P, nu of the same length m with P[-1] = 0. The branch labels and
the matrix labels are independent constructions. Distances in this file
are in the terminal order 1,...,m (root last). The theorems of
paper/fusion-bases specify when counts for intersections are exact.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

from fusion_characters import delete, encode, graph
from fusion_rules import dominant, padded, shift


def validate(P, nu):
    if (len(P) < 2 or len(nu) != len(P) or P[-1] != 0
            or not dominant(P) or not dominant(nu)
            or min(nu) < 0 or sum(P) != sum(nu)):
        raise ValueError("pad partitions of the same size to m, with P[m-1] zero")


def ballot_chains(a, b, nu):
    """Grow a skew LR tableau one complete row at a time.

    The preceding letter cannot rely on the current row for ballotness.
    Each chain ends with the strip shapes after inserting the letters of b.
    """
    width = len(a)
    m = len(nu)
    a = padded(a, m)
    b = padded(b, width)
    if any(x < y for x, y in zip(nu, a)):
        return
    start = [a[:i] + (0,)*(m-i) for i in range(width+1)]
    strips = [list(a) for _ in range(width)]

    def grow(i, used):
        if i == m:
            if used == b:
                yield start + [tuple(row) for row in strips]
            return
        limit = [b[j]-used[j] for j in range(width)]
        for j in range(1, width):
            limit[j] = min(limit[j], used[j-1]-used[j])
        remaining = [0]*(width+1)
        for j in reversed(range(width)):
            remaining[j] = remaining[j+1] + limit[j]

        def fill(j, left, counts):
            if j == width:
                if left == 0:
                    yield from grow(i+1, counts)
                return
            endpoint = nu[i]-left
            upper = min(left, limit[j])
            if i:
                above = strips[j-1][i-1] if j else a[i-1]
                upper = min(upper, above-endpoint)
            for count in range(max(0, left-remaining[j+1]), upper+1):
                strips[j][i] = endpoint+count
                yield from fill(j+1, left-count, counts+(used[j]+count,))

        yield from fill(0, nu[i]-a[i], ())

    yield from grow(0, (0,)*width)


def terminal_order(E, m):
    """The companion program stores root first and omits zero rows."""
    indices = [i+1 if i+1 < len(E) else 0 for i in range(m)]
    return tuple(tuple(E[i][j] for j in indices) for i in indices)


def labels(P, nu):
    """All tags via the balanced ordinary LR list, including multiplicities."""
    validate(P, nu)
    a = tuple((x+1)//2 for x in P if x)
    b = tuple(x//2 for x in P if x >= 2)
    law = defaultdict(Counter)
    for chain in ballot_chains(a, b, nu):
        path, correction, heights = encode(chain)
        vertices, count, E = graph(path, correction, 'letter')
        d = sum(correction.values())
        values = [heights[t] for t in vertices]
        for _ in range(count):
            lo = max(v-r for v, r in zip(values[1:], E[0][1:]))
            k, remainder = divmod(values[0]-lo, 2)
            assert not remainder and 0 <= k <= min(E[0][1:])
            E = delete(E, k)
            d += k
            values = values[1:]
        law[d][terminal_order(E, len(P))] += 1
    return law


def above(E, D):
    return all(x >= y for r, t in zip(E, D) for x, y in zip(r, t))


def profile(delta):
    return tuple(tuple(abs(x-y) for y in delta) for x in delta)


def combine(law, predicate):
    """Count a Boolean expression on tags, e.g. lambda E: above(E,D) and ..."""
    return Counter({d: total for d, part in law.items()
                    if (total := sum(n for E, n in part.items() if predicate(E)))})


def chord_list(E):
    """One gap pair per unit split."""
    n = len(E)
    result = []
    for i, j in combinations(range(n), 2):
        u, v = (i+1) % n, (j+1) % n
        count, rem = divmod(E[i][j]+E[u][v]-E[i][v]-E[u][j], 2)
        if count < 0 or rem:
            raise ValueError("not an integral circular split system")
        result.extend([(i, j)]*count)
    return tuple(result)


def crossings(M):
    for a, b in combinations(range(len(M)), 2):
        i, j = M[a]
        k, l = M[b]
        if i < k < j < l or k < i < l < j:
            yield a, b


def gluing_applies(E):
    pairs = list(crossings(chord_list(E)))
    involved = {i for pair in pairs for i in pair}
    return len(involved) <= 3 or any(all(i in p for p in pairs) for i in involved)


@cache
def intervals(difference, d):
    """List interval multisets in sorted order by ordinary root weight."""
    def rec(delta, remaining, first):
        if not remaining:
            if not any(delta):
                yield ()
            return
        if sum(max(x, 0) for x in delta) > remaining:
            return
        for i, j in combinations(range(len(delta)), 2):
            if (i, j) < first or any(delta[:i]) or delta[i] <= 0:
                continue
            for tail in rec(shift(delta, i, j), remaining-1, (i, j)):
                yield ((i, j),)+tail
    if d < 0:
        raise ValueError("negative current degree")
    return tuple(rec(difference, d, (0, 0)))


@cache
def longest(M):
    """Weak increase in both endpoints. M is already lexicographically sorted."""
    best = []
    for _, b in M:
        value = 1 + max((n for y, n in best if y <= b), default=0)
        best.append((b, value))
    return max((n for _, n in best), default=0)


def matrix_tag(P, M):
    """P_i - P_j - twice the corner degree, in the upper triangle."""
    def distance(i, j):
        if i > j:
            return distance(j, i)
        sub = tuple((a, b) for a, b in M if i <= a < b <= j)
        return P[i] - P[j] - 2*longest(sub)
    return tuple(tuple(distance(i, j) for j in range(len(P))) for i in range(len(P)))


def unmatched(first, second):
    available = paired = 0
    for a, b in zip(first, second):
        k = min(available, b)
        available += a-k
        paired += k
    return sum(second)-paired


def shear(M, i, m):
    """The two independent shear degrees at i."""
    next_start, start, end, next_end = [[0]*m for _ in range(4)]
    for a, b in M:
        if a == i+1:
            next_start[b] += 1
        if a == i:
            start[b] += 1
        if b == i:
            end[m-1-a] += 1
        if b == i+1:
            next_end[m-1-a] += 1
    return unmatched(next_start, start), unmatched(end, next_end)


def keep(P, M):
    return all(sum(shear(M, i, len(P))) <= P[i]-P[i+1] for i in range(len(P)-1))


def covered(P, multisets):
    """Exactness test for the matrix rule, including the one-sided cases."""
    for i in range(len(P)-1):
        if all(sum((a == i)+(b == i+1) for a, b in M) <= P[i]-P[i+1]
               for M in multisets):
            continue
        outgoing = any(a == i and b > i+1 for M in multisets for a, b in M)
        incoming = any(b == i+1 and a < i for M in multisets for a, b in M)
        if outgoing and incoming:
            return False
    return True


def list_rule(P, nu, d):
    validate(P, nu)
    multisets = intervals(tuple(a-b for a, b in zip(P, nu)), d)
    tags = Counter(matrix_tag(P, M) for M in multisets if keep(P, M))
    return covered(P, multisets), tags


if __name__ == '__main__':
    P = (7, 4, 2, 0)
    nu = (5, 4, 3, 1)
    x, y = profile((1, 2, 2, 0)), profile((1, 2, 0, 0))
    law = labels(P, nu)
    print('first plane', combine(law, lambda E: above(E, x)))
    print('second plane', combine(law, lambda E: above(E, y)))
    print('intersection', combine(law, lambda E: above(E, x) and above(E, y)))
    print('union of bases', combine(law, lambda E: above(E, x) or above(E, y)))
