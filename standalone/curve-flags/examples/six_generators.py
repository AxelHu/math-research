"""Exact rank test for the first correction to the six-point generator formula.

All arithmetic on coefficients uses integers. We translate the first point
to zero and use D_2^2 D_4^2 D_6, with D_j ranging over determinants on
the first j points. We count the products with and without an extra positive
degree factor in total degree 20, two beyond the minimum.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd, prod
import sys

from flags import part
from nested import primitive


def pack(point, pair):
    # Five bits per exponent suffice in total degree twenty.
    i, j = pair
    return (i+32*j) << (10*(point-2))


@lru_cache(None)
def determinants(length):
    # The constant column is forced by the first, zero row. After
    # removing it the remaining columns have strictly positive degree.
    # Even with two extra degrees no individual column can exceed four.
    generators = []
    monomials = [(i, d-i) for d in range(1, 5) for i in range(d+1)]
    minimum = {4:4, 6:8}[length]
    for columns in combinations(monomials, length-1):
        excess = sum(i+j for i,j in columns)-minimum
        if excess > 2:
            continue
        pol = {}
        for row in permutations(columns):
            term = sum(pack(p, pair) for p, pair in enumerate(row,2))
            sign = prod(-1 if x>y else 1 for x,y in combinations(row,2))
            pol[term] = sign
        generators.append((excess,sum(i for i,j in columns),pol))
    return generators


@lru_cache(None)
def four_pair(i, j):
    p, q = determinants(4)[i][2], determinants(4)[j][2]
    out = defaultdict(int)
    for a, x in p.items():
        for b, y in q.items():
            out[a+b] += x*y
    return {m:v for m,v in out.items() if v}


def batches(left):
    free = [(i, pack(p, (i,1-i))) for p in range(2,7) for i in range(2)]
    fourth = determinants(4)
    for extra in (2,1,0):
        shifts = defaultdict(set)
        for k in range(3):
            for rest in combinations_with_replacement(free,extra):
                power = k+sum(i for i,m in rest)
                shifts[power].add(pack(2, (k,2-k))+sum(m for i,m in rest))
        for i,j in combinations_with_replacement(range(len(fourth)),2):
            gap = 2-extra-fourth[i][0]-fourth[j][0]
            if gap<0:
                continue
            for r, t, p in determinants(6):
                if r!=gap:
                    continue
                hit = left-t-fourth[i][1]-fourth[j][1]
                if hit in shifts:
                    yield extra, four_pair(i,j), p, sorted(shifts[hit])


def insert(rows, vector):
    # Pivot at the largest packed monomial. Keep sparse rows and clear
    # denominators, never reducing modulo a prime.
    while vector:
        lead = max(vector)
        pivot = rows.get(lead)
        if pivot is None:
            rows[lead] = primitive(vector)
            return
        a, b = pivot[lead], vector[lead]
        g = gcd(a,b)
        a, b = a//g, b//g
        if a!=1:
            for m in vector:
                vector[m] *= a
        for m,v in pivot.items():
            c = vector.get(m,0) - b*v
            if c:
                vector[m] = c
            elif m in vector:
                del vector[m]
        if abs(a)>1 and vector:
            vector = primitive(vector)


def ranks(left):
    rows = {}
    quotienting = True
    lower = 0
    for extra, f, g, shifts in batches(left):
        if quotienting and not extra:
            lower = len(rows)
            quotienting = False
        for shift in shifts:
            pol = defaultdict(int)
            for a, x in f.items():
                for b, y in g.items():
                    pol[a+b+shift] += x*y
            insert(rows, {m:v for m,v in pol.items() if v})
    if quotienting:
        lower = len(rows)
    return lower, len(rows)


def check(indices):
    weights = (5,5,3,3,1,1)
    generator = part(weights, 2)
    h0, h1, h2 = (part(weights, j, False) for j in range(3))
    for left in indices:
        if not 0 <= left <= 10:
            raise ValueError("choose x-degrees from zero through ten")
        lower, full = ranks(left)
        # The H series includes translation. Multiply by (1-t)(1-q)
        # to compare with ideals on the five pairs of differences.
        expected = h2[left]-h1[left]
        if left:
            expected += h0[left-1]-h1[left-1]
        missing = int(left in (9,10))
        print("x-degree", left, "ranks", lower, full, "generators", full-lower,
              "F", generator[left], "correction", missing, flush=True)
        assert full == expected
        assert full-lower == generator[left]+missing


if __name__ == '__main__':
    check(map(int,sys.argv[1:]) if sys.argv[1:] else range(11))
