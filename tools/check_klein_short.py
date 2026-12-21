#!/usr/bin/env python3
"""The residual four-question check, independent of any short word searches.

All arithmetic is exact. Rows are tuples of four question indices. Index zero
is the base question. Binary labels r+2s are the two coordinates (r,s).
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def ensure(ok):
    if not ok:
        raise ArithmeticError("unexpected four-question configuration")


def pair_types():
    """Two sites with a common low bit. Sort questions and sites separately."""
    types = [(0, 1, 2, 3)]
    for x, y in combinations((1, 2, 3), 2):
        for z in (0, x, y):
            types.append((0, *sorted((x, y, z))))

    def shear(site):
        # Add the common low bit to the high bit at both sites.
        return tuple(sorted(v ^ ((v & 1) << 1) for v in site))

    result = set()
    for a, b in combinations_with_replacement(sorted(types), 2):
        other = tuple(sorted((shear(a), shear(b))))
        result.add(min((a, b), other))
    return sorted(result)


def preimage(labels):
    rows = []
    for x in product(range(4), repeat=4):
        a, b, c, d = (site[s] for site, s in zip(labels, x))
        if a ^ b == 2 * (c & 1) and c ^ d == 2 * (a & 1):
            rows.append(x)
    return rows


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def rank(rows, prime):
    pivots = {}
    for row in rows:
        v = [x % prime for x in row]
        for i, x in enumerate(v):
            if not x:
                continue
            if i not in pivots:
                inv = pow(x, -1, prime)
                pivots[i] = [a * inv % prime for a in v]
                break
            for j in range(i, 12):
                v[j] = (v[j] - x * pivots[i][j]) % prime
    return len(pivots)


def klein(rows):
    """The four matching involutions are translations by an affine plane."""
    if len(rows) != 8:
        return False
    matchings = []
    for page in zip(*rows):
        if any(page.count(s) != 2 for s in range(4)):
            return False
        matchings.append(
            tuple(next(j for j in range(8) if i != j and page[i] == page[j]) for i in range(8))
        )
    for a, b in combinations(matchings, 2):
        if any(a[b[i]] != b[a[i]] for i in range(8)):
            return False
    a, b, c, d = matchings
    if any(a[b[c[i]]] != d[i] for i in range(8)):
        return False
    orbit = {0}
    for p in (a, b, c):
        orbit |= {p[i] for i in orbit}
    return len(orbit) == 8


PAIRS = tuple(combinations((1, 2, 3), 2))


def form(labels):
    return tuple(
        int(site[s] != site[t] and min(site[s], site[t]) != 0)
        for site in labels
        for s, t in PAIRS
    )


def wedge(x, y):
    return tuple(
        int((a, b) == (s, t)) - int((a, b) == (t, s)) for a, b in zip(x, y) for s, t in PAIRS
    )


def verify(labels, stats):
    rows = preimage(labels)
    n = len(rows)
    whole = (1 << n) - 1
    blocks = []
    cuts = []
    for page in zip(*rows):
        site = [sum(1 << i for i, x in enumerate(page) if x == s) for s in range(4)]
        if any(x.bit_count() < 2 for x in site):
            return
        blocks.extend(site)
        cuts.extend(sum(site[s] for s in indices(u)) for u in range(2, 16, 2))

    def enough(mask):
        if mask.bit_count() < 8 or any((mask & b).bit_count() < 2 for b in blocks):
            return False
        # Every symbol occurs. Two different cuts at one site are distinct.
        return max(Counter(mask & cut for cut in cuts).values()) < 3

    if not enough(whole):
        return
    stats["preimages"] += 1
    b = form(labels)
    C = {(i, j): wedge(rows[i], rows[j]) for i, j in combinations(range(n), 2)}

    @lru_cache(None)
    def possible(mask):
        if not enough(mask):
            return False
        vectors = {C[pair] for pair in combinations(indices(mask), 2)}
        # Hadamard gives 2^12 < 10007 for every minor.
        return rank(vectors, 2) < rank(vectors, 10007)

    if not possible(whole):
        return
    stats["rank drop"] += 1
    # Closed neighborhoods, including the self-loop at every vertex.
    graph = [whole] * n
    toggles = [[0] * n for _ in range(12)]
    for (i, j), c in C.items():
        value = sum(x * y for x, y in zip(b, c))
        ensure(value % 2 == 0)
        if value % 4:
            graph[i] ^= 1 << j
            graph[j] ^= 1 << i
        for k, x in enumerate(c):
            if x:
                toggles[k][i] |= 1 << j
                toggles[k][j] |= 1 << i

    def search(mask):
        # A required clique containing i lies inside its closed neighborhood.
        while possible(mask):
            keep = mask
            pivot = None
            worst = 0
            for i in indices(mask):
                around = mask & graph[i]
                if not possible(around):
                    keep ^= 1 << i
                missing = (mask ^ around).bit_count()
                if missing > worst:
                    pivot = i
                    worst = missing
            if keep != mask:
                mask = keep
                continue
            if not worst:
                stats["surviving cliques"] += 1
                ensure(klein([rows[i] for i in indices(mask)]))
                return
            # Cover both possibilities, containing or avoiding this pivot.
            search(mask & graph[pivot])
            mask ^= 1 << pivot

    # d and d+b agree on all pairs, so fix one active coefficient of d to zero.
    toggles.pop(b.index(1))
    for step in range(1 << len(toggles)):
        if step:
            k = (step & -step).bit_length() - 1
            graph[:] = [x ^ y for x, y in zip(graph, toggles[k])]
        search(whole)
    possible.cache_clear()


def main():
    stats = Counter()
    types = pair_types()
    print(f"{len(types)} pair types")
    for first, second in combinations_with_replacement(types, 2):
        stats["patterns"] += 1
        verify(first + second, stats)
    ensure(stats["surviving cliques"] == 4)
    for key, value in stats.items():
        print(f"{key} = {value}")


if __name__ == "__main__":
    main()
