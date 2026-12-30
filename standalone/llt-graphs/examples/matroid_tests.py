"""Exact finite checks for Symmetric statistics of LLT inversions.
No numerical linear algebra or external libraries are used.
"""
from collections import Counter
from itertools import combinations, product
from math import comb


def counts(sizes):
    """Two-row Schur coefficient in a product on disjoint cliques."""
    n = sum(sizes)
    assert n % 2 == 0
    answer = Counter()
    for k in (n // 2, n // 2 - 1):
        for highs in combinations(range(n), k):
            start = 0
            degree = 0
            for size in sizes:
                low = 0
                for pos in reversed(range(start, start + size)):
                    if pos in highs:
                        degree += low
                    else:
                        low += 1
                start += size
            answer[degree] += 1 if k == n // 2 else -1
    assert all(c >= 0 for c in answer.values())
    return +answer


def divide(d, terms):
    """Return coefficients in increasing powers of q after dividing by (q-1)^d."""
    top = max(i for _, a in terms for i in a)
    coef = [sum(k * a[i] for k, a in terms) for i in range(top + 1)]
    for _ in range(d):
        assert sum(coef) == 0
        for i in range(len(coef) - 2, -1, -1):
            coef[i] += coef[i + 1]
        coef = coef[1:]
    assert all(k >= 0 for k in coef)
    return coef


def graphic_partitions(n):
    if n == 0:
        yield ()
        return
    for p in graphic_partitions(n - 1):
        yield p + ((n - 1,),)
        for i, block in enumerate(p):
            yield p[:i] + (block + (n - 1,),) + p[i + 1:]


def mobius_flat_data(flats, n, sizes):
    """Compute top interval Möbius weights by reverse inclusion."""
    weights = {}
    terms = Counter()
    for f in sorted(flats, key=len, reverse=True):
        weight = int(len(f) == n * (n - 1) // 2)
        weight -= sum(value for g, value in weights.items() if f < g)
        weights[f] = weight
        terms[sizes[f]] += weight
    return {s: a for s, a in sorted(terms.items()) if a}


def fano():
    sizes = {}
    for p in graphic_partitions(8):
        edges = frozenset(e for block in p for e in combinations(block, 2))
        sizes[edges] = tuple(sorted(map(len, p), reverse=True))
    assert len(sizes) == 4140
    spaces = {frozenset({0})}
    for z in range(1, 8):
        spaces |= {u | {x ^ z for x in u} for u in spaces}
    assert len(spaces) == 16
    flats = {frozenset((x, y) for x, y in combinations(range(8), 2)
                       if x ^ y in u) for u in spaces}
    assert len(flats) == 16 and flats <= sizes.keys()
    fano_weights = mobius_flat_data(flats, 8, sizes)
    assert fano_weights == {(8,): 1, (4, 4): -7, (2,) * 4: 14, (1,) * 8: -8}
    truncation = {f for f, s in sizes.items() if len(s) >= 6 or len(s) == 1}
    trunc_weights = mobius_flat_data(truncation, 8, sizes)
    print("Fano", fano_weights, "truncation", trunc_weights)
    fano_coef, trunc_coef = [divide(3, [(k, counts(s)) for s, k in weights.items()])
                             for weights in (fano_weights, trunc_weights)]
    diff = [u - v for u, v in zip(trunc_coef, fano_coef, strict=True)]
    assert min(diff) >= 0
    print("Schur (4,4) Fano", fano_coef, "truncation minus Fano", diff)


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *rest = vertices
    for i, b in enumerate(rest):
        for m in matchings(rest[:i] + rest[i + 1:]):
            yield ((a, b),) + m


def separator():
    assert counts([1] * 6) == {0: 5}
    assert counts([2] + [1] * 4) == {0: 3, 1: 2}
    assert counts([2] * 3) == {0: 1, 1: 3, 3: 1}
    assert counts([6]) == {3: 1, 5: 1, 6: 1, 7: 1, 9: 1}
    masks = list(map(set, matchings(range(6))))
    assert len(masks) == 15
    hist = Counter(sum(len(m.intersection(g)) == 2 for m in masks)
                   for g in combinations(combinations(range(6), 2), 6))
    assert sum(hist.values()) == comb(15, 6) and min(hist) > 0
    print("Number of matching witnesses for each simple six-edge graph", sorted(hist.items()))


def octahedron():
    intervals = "015-015 235-235 245-1245 234-2345 145-1345 345-0345 " \
                "045-0245 014-0145 123-12345 023-02345 013-01345 012-012345"
    family = [(set(a), set(b)) for a, b in (v.split("-") for v in intervals.split())]
    assert all(len(a) == 3 and a <= b for a, b in family)
    tally = Counter()
    for bits in product((0, 1), repeat=6):
        chosen = {str(i) for i, bit in enumerate(bits) if bit}
        ok = len(chosen) >= 3 and any(set(p) <= chosen for p in ("01", "23", "45"))
        assert sum(a <= chosen <= b for a, b in family) == ok
        if ok:
            tally[len(chosen)] += 1
    print("Octahedron matching insertion", sorted(tally.items()))


if __name__ == "__main__":
    separator()
    fano()
    octahedron()
