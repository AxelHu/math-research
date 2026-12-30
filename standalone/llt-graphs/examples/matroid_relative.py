"""Independent finite checks of the fixed-first cohomology formula.

Enumerate every flat system contained in the graphic lattice of K_n for
n <= 4. Test the flat axioms, compute ranks from covers, and compute the
cohomology of the *relative* fixed-first complex directly over Q. This
does not use any closure retraction or decomposition into matroid links.
A group of changes is a union of single choices in the rank and the hit
maxima, so testing every edge subset suffices here.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from math import comb

from matroid_tests import graphic_partitions
from matroid_mixed import matrix_rank, compose_zero


def submasks(a):
    b = a
    while True:
        yield b
        if b == 0:
            return
        b = (b - 1) & a


def le(a, b):
    return (a & b) == a


def lattice(n):
    edges = list(combinations(range(n), 2))
    flat = [sum(1 << j for j, e in enumerate(edges) if any(set(e) <= set(c) for c in p))
            for p in graphic_partitions(n)]
    assert len(flat) == len(set(flat))
    return sorted(flat)


@dataclass
class Matroid:
    rank: list
    spans: frozenset
    flats: frozenset

    @property
    def d(self):
        return self.rank[-1]


def flat_system(flat):
    ground = flat[-1]
    members = set(flat)
    if any((a & b) not in members for a, b in combinations(flat, 2)):
        return
    heights = {flat[0]: 0}
    for f in flat[:-1]:
        seen = f
        for g in flat:
            if f == g or not le(f, g):
                continue
            if any(h != f and h != g and le(f, h) and le(h, g) for h in flat):
                continue
            if seen & g != f:
                return
            seen |= g
            if heights.setdefault(g, heights[f]+1) != heights[f]+1:
                return
        if seen != ground:
            return
    ranks = [next(heights[f] for f in flat if le(b, f)) for b in range(ground+1)]
    spans = frozenset(b for b, r in enumerate(ranks) if r == ranks[-1])
    return Matroid(ranks, spans, frozenset(members))


def quotients(parts):
    by_rank = defaultdict(list)
    for choice in range(1 << (len(parts)-1)):
        sub = [v for i, v in enumerate(parts[:-1]) if choice & (1 << i)] + [parts[-1]]
        m = flat_system(sub)
        if m is not None:
            by_rank[m.d].append(m)
    return by_rank


def fixed_cohomology(parts, first, ends):
    """Alternating omission in slots 1,...,j with slot 0 fixed."""
    chains = defaultdict(list)

    def visit(chain):
        last = chain[-1]
        if last in ends:
            chains[len(chain)-1].append(chain)
        for f in parts:
            if last != f and le(last, f):
                visit(chain + (f,))

    visit((first,))
    previous, image, result = {}, 0, {}
    for j in range(max(chains, default=-1)+1):
        matrix = {}
        for c in chains[j+1]:
            row = {c[:i]+c[i+1:]: (-1)**i for i in range(1, j+2)
                   if i < j+1 or c[-2] in ends}
            assert all(a in chains[j] for a in row)
            assert compose_zero(row, previous)
            matrix[c] = row
        new_rank = matrix_rank(matrix)
        betti = len(chains[j])-image-new_rank
        assert betti >= 0
        if betti:
            result[j] = betti
        image, previous = new_rank, matrix
    return result


def verify_pair(parts, m, n, hist):
    d = m.d
    assert n is None or (d == n.d and n.spans <= m.spans)
    accepted = m.spans if n is None else m.spans - n.spans
    suffix = {a: fixed_cohomology(parts, a, accepted) for a in parts}
    reachable = {b for a in accepted for b in submasks(a)}
    for t in range(parts[-1]+1):
        hit = [j for a, degrees in suffix.items() if le(t, a) for j in degrees]
        if t not in reachable:
            assert not hit
            hist['invisible'] += 1
            continue
        assert hit
        k = t.bit_count()
        left = k - m.rank[t]
        right = k - n.rank[t] - 1 if n is not None else -1
        by_cohomology = k - d + max(hit)
        assert by_cohomology == max(left, right), (m, n, t, suffix)
        hist['first' if left > right else 'equal' if left == right else 'second'] += 1
        hist[f'amplitude_{by_cohomology}'] += 1
        if n is not None and n.rank[t] < k and left == 0 and right == 0:
            hist['one-loss comparisons'] += 1


def binomial_coefficients(m, moves, available):
    """Mixed sign coefficient of separated pairs by alternating selection."""
    c = Counter()
    for u in submasks(moves):
        for b in submasks(available | u):
            if b in m.spans:
                j = b.bit_count() - m.d
                for i in range(j+1):
                    c[i] += (-1)**(j-i+(moves ^ u).bit_count()) * comb(j, i)
    return {i: a for i, a in c.items() if a}


def check_lifts(parts, systems):
    tests = 0
    for left, right in product(systems, repeat=2):
        if not left.flats <= right.flats:
            continue
        for s in range(right.d-left.d+1):
            ranks = [min(r, l+s) for l, r in zip(left.rank, right.rank, strict=True)]
            h, = [m for m in systems if m.rank == ranks]
            for moves in range(parts[-1]+1):
                if right.rank[moves]-left.rank[moves] < s:
                    continue
                for base in submasks(parts[-1] ^ moves):
                    before = binomial_coefficients(left, moves, base)
                    after = binomial_coefficients(h, moves, base)
                    for i in range(s):
                        after = {j: v for j in range(parts[-1].bit_count()+1)
                                 if (v := after.get(j-1, 0)-after.get(j, 0))}
                    assert before == after
                    tests += 1
    return tests


def run():
    for size in range(1, 5):
        parts = lattice(size)
        systems = quotients(parts)
        hist = Counter()
        for group in systems.values():
            for m in group:
                for n in [None, *group]:
                    if n is None or n.spans <= m.spans:
                        verify_pair(parts, m, n, hist)
                        hist['relative' if n is not None else 'absolute'] += 1
        all_matroids = sum(systems.values(), [])
        print(f'K{size}:', sorted((i, len(g)) for i, g in systems.items()), dict(hist))
        print('lift identities', check_lifts(parts, all_matroids))

    # A comparison where the second term alone gives the upper bound.
    parts = lattice(5)
    m = flat_system(
        [a for a in parts if a.bit_count() <= 1] + [parts[-1]])
    joint = sum(1 << i for i, (u, v) in enumerate(combinations(range(5), 2)) if v < 3)
    n = flat_system([a for a in parts if le(joint, a)])
    hist = Counter()
    verify_pair(parts, m, n, hist)
    assert hist['second'] > 0
    moves = (1 << 0) | (1 << 4)
    base = (1 << 2) | (1 << 3)
    assert binomial_coefficients(m, moves, base) == {2: 1}
    assert binomial_coefficients(n, moves, base) == {2: 1, 1: -2, 0: 1}
    print('K5 contraction of 123:', dict(hist), 'relative sign 2q-1')


if __name__ == '__main__':
    run()
