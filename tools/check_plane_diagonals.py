#!/usr/bin/env python3
"""Independent finite checks for double diagonal sections on plane curves.

Enumerate small labeled graph families without clique reduction. In
characteristic two compute the ranks of the first normal coefficient
in two arguments directly, on the plane and along smooth test curves.
Only Python's standard library is needed.
"""

from itertools import combinations
from math import comb


def cutoff(m):
    return (m + 2) * (m + 4) // 8


def test_family(e, m, q, free, excluded):
    """Delete candidates whose exchange requirements cannot all be met."""
    edges = list(combinations(range(e), 2))
    incident = [[] for _ in range(e)]
    for j, (a, b) in enumerate(edges):
        incident[a].append(1 << j)
        incident[b].append(1 << j)
    masks = [sum(x) for x in incident]
    D = 2 * (e - 2) - m
    # D + 4 > e - 1 in our range. Up to relabeling the only possible
    # nonzero labels are ones on the first 'free' vertices.
    minimum = [D + 2 if i < free else (D + 1) // 2 for i in range(e)]
    if free > q:
        return 0
    live = set()
    for used in combinations(range(len(edges)), q - free):
        g = ((1 << len(edges)) - 1) ^ sum(1 << i for i in used)
        if all((g & mask).bit_count() >= d for mask, d in zip(masks, minimum)):
            live.add(g)
    original = len(live)
    if excluded is not None and not free:
        b, pairing = excluded
        forbidden = sum(1 << i for i, (u, v) in enumerate(edges)
                        if u < b or (pairing and (u - b) % 2 == 0 and v == u + 1))
        live.remove(forbidden)

    def supported(g):
        for i in range(free, e):
            need = D - (g & masks[i]).bit_count()
            if need <= 0:
                continue
            neighbors = [x for x in incident[i] if g & x]
            for add in incident[i]:
                if not g & add:
                    count = sum((g ^ add ^ remove) in live for remove in neighbors)
                    if count < need:
                        return False
        return True

    while live:
        next_set = {g for g in live if supported(g)}
        if len(next_set) == len(live):
            raise AssertionError((e, m, q, free, excluded, len(live)))
        live = next_set
    return original


def graph_checks():
    tests = candidates = 0
    for e in range(3, 7):
        for m in range(2 * e - 5):
            top = cutoff(m)
            D = 2 * (e - 2) - m
            cases = [(top + 1, None)]
            if m % 2 == 0:
                cases.append((top, (D // 2, False)))
            elif m % 4 == 3:
                cases.append((top, (D // 2, True)))
            for q, forbidden in cases:
                for free in range(e + 1):
                    candidates += test_family(e, m, q, free, forbidden)
                    tests += 1
    print(f"graph checks: {tests} cases, {candidates} initial graphs, no survivor")


def monomials(m):
    return [(a, d - a) for d in range(m + 1) for a in range(d + 1)]


def derivative(f, i):
    if i == 0:
        return {(a - 1, b) for a, b in f if a % 2}
    return {(a, b - 1) for a, b in f if b % 2}


def product(f, g):
    result = set()
    for i, j in f:
        for k, l in g:
            result ^= {(i + k, j + l)}
    return result


def remainder(f, g):
    """Reduce with respect to the leading monomial in graded lexicographic order."""
    key = lambda ab: (sum(ab), ab[0])
    i, j = max(g, key=key)
    f = set(f)
    while True:
        large = [(a, b) for a, b in f if a >= i and b >= j]
        if not large:
            return f
        a, b = max(large, key=key)
        f ^= {(u + a - i, v + b - j) for u, v in g}


def rank(rows):
    pivots = {}
    for row in rows:
        row = set(row)
        while row:
            lead = min(row)
            if lead not in pivots:
                pivots[lead] = row
                break
            row ^= pivots[lead]
    return len(pivots)


def binary_checks():
    count = 0
    for e in range(3, 13):
        # Odd e uses the Fermat curve. For even e use
        # X^(e-1)Y + Y^(e-1)Z + Z^(e-1)X = 0. At a torus critical point
        # the three summands would be equal and nonzero, impossible
        # on the curve. Each coordinate vertex is smooth.
        g = {(e, 0), (0, e), (0, 0)} if e % 2 else {(e - 1, 1), (0, e - 1), (1, 0)}
        gx, gy = derivative(g, 0), derivative(g, 1)
        for m in range(e):
            plane, curve = [], []
            for u, v in combinations(monomials(m), 2):
                # The first normal coefficient of u⊗v + v⊗u is d(uv).
                f = product({u}, {v})
                dx, dy = derivative(f, 0), derivative(f, 1)
                plane.append({(0, a, b) for a, b in dx} | {(1, a, b) for a, b in dy})
                # The tangent vector (g_y,g_x) spans the tangent line.
                curve.append(remainder(product(dx, gy) ^ product(dy, gx), g))
            loss = rank(plane) - rank(curve)
            expected = comb(2 * m - e + 2, 2) if 2 * m >= e else 0
            if loss != expected:
                raise AssertionError((e, m, loss, expected))
            count += 1
    print(f"binary normal coefficient: {count} rank differences checked")


if __name__ == "__main__":
    graph_checks()
    binary_checks()
