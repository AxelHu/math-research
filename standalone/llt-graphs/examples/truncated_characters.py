"""Compare the local Weyl character identities and normalized LLT counts."""
from collections import Counter
from functools import cache
from math import factorial, prod
from sys import argv
from fusion_rules import partitions, conjugate


def split(P, r):
    return tuple(tuple((x+r-1-i)//r for x in P if x > i) for i in range(r))


def hooks(Q):
    return prod(a-j+sum(x > j for x in Q[i+1:])
                for i, a in enumerate(Q) for j in range(a))


def target(P, r):
    return factorial(sum(P))//prod(hooks(q) for q in split(P, r))


@cache
def local(P):
    """Multilinear Hilbert polynomial in the current grading."""
    if not P:
        return Counter({0: 1})
    dst = Counter()
    for j, row in enumerate(conjugate(P)):
        R = P[:row-1]+(P[row-1]-1,)+P[row:]
        if not R[-1]:
            R = R[:-1]
        for power, count in local(R).items():
            dst[power+P[row-1]-1-j] += count
    return dst


def move(h, i, j):
    heights = list(h)
    heights[i] += 1
    heights[j] -= 1
    assert heights == sorted(heights, reverse=True)
    return tuple(heights)


def expression(h, r):
    p = len(h)
    yield 1, 0, h
    if r >= p:
        return
    outer = move(h, 0, -1)
    yield -1, p-1, outer
    if r == p-1:
        return
    assert r == p-2 and p >= 4
    if h[-2] > h[-1]:
        yield -1, r, move(h, 0, -2)
        yield 1, r+1, outer
    if h[0] > h[1]:
        yield -1, r, move(h, 1, -1)
        yield 1, r+1, outer
    yield -1, r, outer
    yield 1, 2*r-1, move(outer, 1, -2)


def predicted(P, r):
    ans = Counter()
    for sign, shift, h in expression(conjugate(P), r):
        for d, c in local(conjugate(h)).items():
            ans[d+shift] += sign*c
    assert sum(ans.values()) == target(P, r)
    assert all(c >= 0 for c in ans.values())
    return +ans


def llt(pieces):
    """Count standard fillings by increasing label, via order ideals."""
    r = len(pieces)
    cells = [(c, y, x) for c, Q in enumerate(pieces)
             for y, row in enumerate(Q) for x in range(row)]
    content = [r*(x-y)+c for c, y, x in cells]
    index = {z: 1 << i for i, z in enumerate(cells)}
    prev = [index.get((c, y, x-1), 0) | index.get((c, y-1, x), 0)
            for c, y, x in cells]
    later = [[j for j, v in enumerate(content) if u < v < u+r] for u in content]
    edges = [sum(1 << j for j in row) for row in later]
    shift = sum(cells[i][1] > cells[j][1] for i, row in enumerate(later) for j in row)
    current = {0: Counter({-shift: 1})}
    for _ in cells:
        nxt = {}
        for used, hist in current.items():
            for i, req in enumerate(prev):
                if (used >> i & 1) or req & ~used:
                    continue
                inc = (used & edges[i]).bit_count()
                target_hist = nxt.setdefault(used | (1 << i), Counter())
                for d, c in hist.items():
                    target_hist[d+inc] += c
        current = nxt
    return current[(1 << len(cells))-1]


def check(n):
    shapes = Counter()
    fills = Counter()
    for P in partitions(n, n):
        for t in (1, 2):
            r = P[0]-t
            if r < t:
                continue
            a = predicted(P, r)
            b = llt(split(P, r))
            assert a == b, (P, r, a, b)
            shapes[t] += 1
            fills[t] += sum(a.values())
    return n, shapes[1], fills[1], shapes[2], fills[2]


if __name__ == '__main__':
    print('size one-step fillings two-step fillings')
    for n in range(2, int(argv[1])+1):
        print(*check(n), flush=True)
