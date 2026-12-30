"""Rational checks for the sharp cohomological bound on a cube of rook strips.

The computation uses the entire flat-chain total complex, before any retraction,
Boolean simplification or Koszul argument. Integer row operations give ranks
over the rationals. No external modules.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb, gcd
from random import Random

from matroid_tests import graphic_partitions


def subsets(items):
    items = sorted(items)
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def graphic(rank_labels, selected):
    """Identify equal colors to allow loops and parallel elements."""
    owner = list(rank_labels)
    for i, j in sorted(selected):
        a, b = owner[i], owner[j]
        if a != b:
            owner = [a if x == b else x for x in owner]
    return len(set(rank_labels)) - len(set(owner))


def det(rows):
    answer = 0
    for p in permutations(range(len(rows))):
        term = 1
        for i, j in enumerate(p):
            term *= rows[i][j] * (-1) ** sum(k > j for k in p[:i])
        answer += term
    return answer


def generic_forms(n, d, edges):
    rng = Random(669)
    while True:
        x = [[rng.randrange(-11, 12) for _ in range(d)] for _ in range(n)]
        forms = {(i, j): tuple(a-b for a, b in zip(x[i], x[j], strict=True)) for i, j in edges}
        if all(det([forms[e] for e in subset])
               for subset in combinations(sorted(edges), d) if graphic(range(n), subset) == d):
            return forms


@cache
def powers(d, j):
    if j < 0:
        return ()
    if d == 0:
        return ((),) if j == 0 else ()
    return tuple((i,) + tail for i in range(j+1) for tail in powers(d-1, j-i))


def matrix_rank(matrix):
    """Exact elimination of sparse integer rows."""
    basis = {}
    order = {k: i for i, k in enumerate({j for row in matrix.values() for j in row})}
    for sparse in matrix.values():
        v = {order[k]: a for k, a in sparse.items() if a}
        while v:
            first = min(v)
            if first not in basis:
                divisor = gcd(*v.values())
                basis[first] = {k: a//divisor for k, a in v.items()}
                break
            w = basis[first]
            a, b = w[first], v[first]
            div = gcd(a, b)
            v = {k: t for k in v.keys() | w.keys()
                 if (t := (a//div)*v.get(k, 0) - (b//div)*w.get(k, 0))}
    return len(basis)


def compose_zero(row, matrix):
    v = Counter()
    for key, a in row.items():
        for i, b in matrix.get(key, {}).items():
            v[i] += a*b
    return not any(v.values())


def check(name, n, rank, moving):
    edges = frozenset(combinations(range(n), 2))
    required = frozenset(moving)
    assert len(moving) == len(required) and required <= edges
    d, t, h = rank(edges), len(required), rank(required)
    nu = t-h
    forms = generic_forms(n, d, edges)
    held = next(S for S in subsets(edges-required) if len(S) == d-h and rank(S | required) == d)
    flats = set()
    for p in graphic_partitions(n):
        F = frozenset(e for block in p for e in combinations(block, 2))
        if all(rank(F | {e}) > rank(F) for e in edges-F):
            flats.add(F)

    @cache
    def chains(F):
        return ((F,),) + tuple(chain+(F,) for H in sorted(flats, key=lambda f: (len(f), sorted(f)))
                               if H < F for chain in chains(H))

    @cache
    def multiplier(factors):
        # Products of the actual specialized differences, with no generic
        # linear maps substituted for the restriction maps.
        poly = {(0,)*d: 1}
        for e in sorted(factors):
            out = Counter()
            for mon, m in poly.items():
                for i, c in enumerate(forms[e]):
                    out[mon[:i]+(mon[i]+1,)+mon[i+1:]] += m*c
            poly = {mon: m for mon, m in out.items() if m}
        return poly

    def add_row(row, J, chain, exponent, factors, sign):
        for mon, c in multiplier(factors).items():
            rem = tuple(x-y for x, y in zip(exponent, mon, strict=True))
            if all(z >= 0 for z in rem):
                row[J, chain, rem] += sign*c

    for internal_degree in range(nu+2):
        matrix = defaultdict(dict)
        for J in subsets(required):
            horizontal = t-len(J)
            missing = required - J
            for chain in chains(edges):
                assert len(chain) <= d+1
                degree = horizontal+len(chain)-1
                active = (held | J) & chain[0]
                for mon in powers(d, internal_degree-len(active)):
                    row = Counter()
                    for e in missing:
                        sign = (-1)**sum(f < e for f in missing)
                        add_row(row, J | {e}, chain, mon, frozenset({e} & chain[0]), sign)
                    for i in range(len(chain)-1):
                        factor = (chain[1]-chain[0]) & (held | J) if i == 0 else frozenset()
                        add_row(row, J, chain[:i]+chain[i+1:], mon, factor, (-1)**(horizontal+i))
                    matrix[degree][J, chain, mon] = row
        for j in range(d+t+1):
            for row in matrix[j].values():
                assert row.keys() <= matrix[j-1].keys()
                assert compose_zero(row, matrix[j-1])
        ranks = [matrix_rank(matrix[j]) for j in range(d+t+2)]
        got = [len(matrix[j])-ranks[j]-ranks[j+1] for j in range(d+t+1)]
        expect = [comb(nu, j-d) if d <= j <= d+nu and j+internal_degree == d+nu else 0
                  for j in range(d+t+1)]
        assert got == expect, (name, internal_degree, got, expect)
        print(name, "degree", internal_degree, "total dimension", sum(map(len, matrix.values())),
              "cohomology", got)
    print(name, "d,t,h", (d, t, h), "held", sorted(held), "flats", len(flats),
          "chains", len(chains(edges)), "OK")


if __name__ == "__main__":
    K3 = list(combinations(range(3), 2))
    K4 = list(combinations(range(4), 2))
    check("independent", 4, lambda a: graphic(range(4), a), [(1, 2), (1, 3)])
    check("triangle", 4, lambda a: graphic(range(4), a), K3)
    check("color", 5, lambda a: graphic([0, 0, 1, 2, 3], a), K3)
    check("zero", 3, lambda a: 0, K3)
    check("truncated", 4, lambda a: min(2, graphic(range(4), a)), K4[:4])
    check("parallel", 4, lambda a: min(1, len(a)), K4)
    check("all", 4, lambda a: graphic(range(4), a), K4)
