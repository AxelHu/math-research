"""Check the Euler coefficients by adjacent endpoint operations, then compare with fillings."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from sys import argv

from truncated_characters import llt, split, local
from fusion_rules import partitions, conjugate


def addto(total, deg, val):
    if val:
        total[deg] += val
        if not total[deg]:
            del total[deg]


def moves(d):
    return [j for i in reversed(range(d)) for j in range(2*i+1, d+i)]


def step(paths, i, pair):
    result = Counter()
    for (word, degree), count in paths.items():
        a, b = word[i:i+2]
        swapped = word[:i]+(b, a)+word[i+2:]
        if a > b:
            addto(result, (swapped, degree), count)
            addto(result, (word, degree+1), -count)
            if not pair:
                addto(result, (word, degree), count)
        elif a == b:
            if not pair:
                addto(result, (word, degree), count)
        else:
            addto(result, (swapped, degree+1), count)
            if pair:
                addto(result, (word, degree), -count)
    return result


def reflected(L, R):
    d = len(L)
    base = tuple(x for a, b in zip(L, R) for x in (a+1, b))
    states = Counter({(base, 0): 1})
    for i in range(d):
        states = step(states, 2*i, True)
    for i in moves(d):
        states = step(states, i, False)
    coeffs = Counter()
    for (w, c), m in states.items():
        x, y = w[:d], w[d:]
        rises = sum(a < b for block in (x, y) for a, b in combinations(block, 2))
        left = tuple(sorted((a-1 for a in x if a > R[0]), reverse=True))
        right = tuple(sorted((a for a in y if a <= R[0]), reverse=True))
        assert len(left) == len(right)
        addto(coeffs, (left, right, c+rises), m)
    return coeffs


def endpoints(L, R, singles=()):
    """Euler shifts from height changes before sorting back into a partition."""
    d = len(L)
    h = L+singles+R
    all_indices = tuple(range(d))
    coeffs = Counter()

    def term(I, J, delta, sign=1):
        a = tuple(L[i] for i in I)
        b = tuple(R[i] for i in J)
        heights = list(h)
        for i in I:
            heights[i] += 1
        for j in J:
            heights[len(h)-d+j] -= 1
        value = sum(i*(x-y) for i, (x, y) in enumerate(zip(h, sorted(heights, reverse=True))))
        addto(coeffs, (a, b, delta+value), sign*(-1)**len(I))

    for k in range(d+1):
        shift = -k*d+comb(k+1, 2)
        for I in combinations(all_indices, k):
            width = sum(j-i for i, j in enumerate(I))
            if L[0] == L[-1]:
                term(I, I, shift+k*(d-k)-width)
            elif R[0] == R[-1]:
                term(I, I, shift+width)
            elif k == 0 or k == d:
                term(I, I, shift)
            elif k not in (1, d-1):
                raise ValueError('Middle term required')
        if 0 < k < d and L[0] != L[-1] and R[0] != R[-1]:
            for a in range(d):
                for b in range(a, d):
                    if k == 1:
                        I, J = (a,), (b,)
                    else:
                        I = tuple(i for i in all_indices if i != b)
                        J = tuple(i for i in all_indices if i != a)
                    power = shift+d-1-b+a
                    term(I, J, power)
                    if a < b:
                        term(I, J, power+1, -1)
    return coeffs


def blocks(d):
    for bits in product((0, 1), repeat=d-1):
        yield tuple(1+sum(bits[i:]) for i in range(d))


def applied(h, expr):
    result = Counter()
    for (left, right, power), mult in expr.items():
        remaining = Counter(h)
        remaining.subtract(left+right)
        assert min(remaining.values()) >= 0
        heights = tuple(remaining.elements())+tuple(x+1 for x in left)+tuple(y-1 for y in right)
        for degree, num in local(conjugate(heights)).items():
            addto(result, degree+power, mult*num)
    return result


def test_coeffs(end):
    for d in range(1, end+1):
        count = terms = 0
        for a, b in product(blocks(d), repeat=2):
            if d > 3 and a[0] != a[-1] and b[0] != b[-1]:
                continue
            L = tuple(x+d for x in a)
            p, w = reflected(L, b), endpoints(L, b)
            assert p == w, (L, b, p, w)
            count += 1
            terms += len(w)
        print('pairs', d, 'order types', count, 'coefficient terms', terms, flush=True)


def test_llt(end):
    for n in range(2, end+1):
        count = terms = 0
        for P in partitions(n, n):
            h = conjugate(P)
            for d in range(1, len(h)//2+1):
                L, R = h[:d], h[-d:]
                if d > 3 and L[0] != L[-1] and R[0] != R[-1]:
                    continue
                p = endpoints(L, R, h[d:-d])
                q = applied(h, p)
                if len(h) == 2*d:
                    assert p == reflected(L, R)
                assert q == llt(split(P, len(h)-d)), (P, d, q)
                terms += sum(q.values())
                count += 1
        print('size', n, 'tuples', count, 'fillings', terms, flush=True)


if __name__ == '__main__':
    test_coeffs(int(argv[1]))
    test_llt(int(argv[2]))
