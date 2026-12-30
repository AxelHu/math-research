"""Paired columns. Compare reflection and the ordered-matching Hilbert formula."""
from collections import Counter
from itertools import combinations, product
from math import comb
from sys import argv

from column_complex import addto, blocks, reflected, applied
from truncated_characters import llt, split
from fusion_rules import partitions, conjugate


def shifts(A, B):
    """Normal form of the relations on the evaluations at A and B."""
    for j in B:
        if j not in A:
            size = sum(i < j for i in A) - sum(i < j for i in B)
            assert size >= 1
            yield size


def ties(L, A):
    return sum(i not in A and j in A and x == y
               for (i, x), (j, y) in combinations(enumerate(L), 2))


def terms(L, R, r):
    d = len(L)
    assert len(R) == d and d <= r and min(L) >= max(R)
    for k in range(d+1):
        for A in combinations(range(d), k):
            for B in combinations(range(d), k):
                if not all(i <= j for i, j in zip(A, B)):
                    continue
                left = tuple(L[i] for i in A)
                right = tuple(R[i] for i in B)
                deg = k*r - comb(k, 2)
                deg += ties(L, A) + ties(R, set(range(d))-set(B))
                coeff = Counter({deg: (-1)**k})
                for h in shifts(A, B):
                    for power, mult in list(coeff.items()):
                        addto(coeff, power+h, -mult)
                yield A, B, left, right, coeff


def formula(L, R, singles=()):
    out = Counter()
    d = len(L)
    heights = L+singles+R
    for A, B, left, right, coeff in terms(L, R, d+len(singles)):
        changed = list(heights)
        for i in A:
            changed[i] += 1
        for j in B:
            changed[len(heights)-d+j] -= 1
        k = len(A)
        delta = sum(i*(u-v) for i, (u, v) in enumerate(
            zip(heights, sorted(changed, reverse=True))))
        assert min(coeff) == delta - k*d + comb(k+1, 2) + k*(d-k)+sum(A)-sum(B)
        for power, mult in coeff.items():
            addto(out, (left, right, power), mult)
    return out


def test_coeffs(end):
    for d in range(1, end+1):
        count = weight = 0
        for a, b in product(blocks(d), repeat=2):
            L = tuple(x+d for x in a)
            p, w = reflected(L, b), formula(L, b)
            assert p == w, (L, b, p-w, w-p)
            count += 1
            weight += len(w)
        print('pairs', d, 'orders', count, 'terms', weight, flush=True)


def test_llt(end):
    for n in range(2, end+1):
        count = weight = 0
        for P in partitions(n, n):
            h = conjugate(P)
            for d in range(1, len(h)//2+1):
                L, R = h[:d], h[-d:]
                euler = applied(h, formula(L, R, h[d:-d]))
                assert euler == llt(split(P, len(h)-d)), (P, d, euler)
                count += 1
                weight += sum(euler.values())
        print('size', n, 'tuples', count, 'fillings', weight, flush=True)


if __name__ == '__main__':
    test_coeffs(int(argv[1]))
    test_llt(int(argv[2]))
