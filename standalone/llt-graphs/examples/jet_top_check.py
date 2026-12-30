"""Independent checks for the extremal symbol, using complete descent distributions."""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd
from sys import argv
from fusion_rules import partitions, fusion, dimension, pbw, yam
from truncated_characters import split
from jet_top import balanced_top, grid, lead, least_alphabet


def best(pieces):
    r = len(pieces)
    slots = [(c, i, j) for c, shape in enumerate(pieces)
             for i, w in enumerate(shape) for j in range(w)]
    n = len(slots)

    def key(slot):
        c, i, j = slot
        return (j-i)*r+c, j

    slots.sort(key=key)
    bits = {s: 1 << j for j, s in enumerate(slots)}
    prev = [bits.get((c, i-1, j), 0) | bits.get((c, i, j-1), 0) for c, i, j in slots]
    edges = [sum(bits[y] for y in slots if 0 < key(y)[0]-key(x)[0] < r)
             for x in slots]
    base = sum(1 for i, x in enumerate(slots) for y in slots
               if edges[i] & bits[y] and x[1] > y[1])

    @cache
    def future(mask):
        if mask.bit_count() == n:
            return 0
        return max(cost+future(new) for _, new, cost in steps(mask))

    def steps(mask):
        for j in range(n):
            if mask & (1 << j) or (prev[j] & mask) != prev[j]:
                continue
            yield j, mask | (1 << j), (edges[j] & mask).bit_count()

    @cache
    def readings(mask, last):
        if mask.bit_count() == n:
            return Counter({0: 1})
        ans = Counter()
        for j, new, cost in steps(mask):
            if future(mask) == future(new)+cost:
                mark = 1 << (mask.bit_count()-1) if j < last else 0
                for D, c in readings(new, j).items():
                    ans[D | mark] += c
        return ans

    result = future(0)-base, readings(0, -1)
    future.cache_clear()
    readings.cache_clear()
    return result


@cache
def schur(nu):
    return best((nu,))[1]


def initials(max_size):
    for n in range(1, max_size+1):
        total = coeff = summands = fillings = 0
        for p in partitions(n, n):
            for r in range(1, p[0]+1):
                pieces = split(p, r)
                top = grid(pieces)
                path = balanced_top(p, r)
                threshold = least_alphabet(p, r)
                assert top == path and max(path.values()) == 1, (p, r, top, path)
                assert min(map(len, path)) == threshold
                assert not balanced_top(p, r, threshold-1)
                assert balanced_top(p, r, threshold) == Counter({
                    nu: x for nu, x in path.items() if len(nu) <= threshold})
                d, descents = best(pieces)
                assert d == sum(c*sum(q) for c, q in enumerate(pieces)), (p, r)
                check = Counter()
                for nu, x in top.items():
                    for D, y in schur(nu).items():
                        check[D] += x*y
                assert descents == check, (p, r, top, descents-check, check-descents)
                total += 1
                fillings += sum(check.values())
                coeff += len(top)
                summands += sum(top.values())
        print('LLT', n, total, coeff, summands, fillings)
        lead.cache_clear()


def pairs(max_size):
    for n in range(2, max_size+1):
        total = coeff = summands = 0
        for d in range(1, n//2+1):
            for a in partitions(n-d, n):
                if len(a) > 5:
                    continue
                for b in partitions(d, d):
                    m = min(7, max(len(a), len(b)+1)+2)
                    if len(b) > m or dimension(b, m) > 1000:
                        continue
                    if dimension(a, m)*dimension(b, m) > 300000:
                        continue
                    f = fusion(a, b, m)
                    top = grid((a, b), m)
                    check = Counter({tuple(t for t in w if t): x for (w, k), x in f.items() if k == d})
                    assert all(k <= d for _, k in f)
                    assert check == top, (a, b, m, top, check)
                    total += 1
                    coeff += len(top)
                    summands += sum(top.values())
        print('PBW', n, total, coeff, summands)
        pbw.cache_clear()
        lead.cache_clear()
    a, b = (3, 2), (1,)
    print('nested but unbalanced', fusion(a, b, 3), yam(a, b, 3))


def thresholds(limit):
    n = 0
    for m, r in product(range(1, limit+1), repeat=2):
        vals = [k for k in range(r-1, -1, -1) for _ in range(m)]
        d = [sum(vals[:r*i])-i*r*(r-1)//2 for i in range(1, m)]
        assert 12*sum(d) == m*m*r*r-m*m-r*r+gcd(m, r)**2
        n += 1
    print('radial identity', n)


if __name__ == '__main__':
    initials(int(argv[1]))
    pairs(int(argv[2]))
    thresholds(int(argv[3]))
