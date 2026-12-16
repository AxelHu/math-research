"""Read all retained quadrics and check the small geometric list in Section 5."""

from collections import Counter
from itertools import permutations, product
from sys import stdin

from sympy import Matrix, Poly, Symbol, discriminant

P = 11
mon = [e for e in product(range(3), repeat=4) if sum(e) == 2]


def burnside():
    total = 0
    for s in permutations(range(4)):
        left = set(mon)
        sizes = []
        while left:
            e = min(left)
            n = 0
            while e in left:
                left.remove(e)
                e = tuple(e[i] for i in s)
                n += 1
            sizes.append(n)
        for u in range(1, P):
            d = sum(pow(u, n, P) == 1 for n in sizes)
            total += (P**d - 1) // (P - 1)
    assert total % 24 == 0
    return total // 24


def rank(a):
    a = [row[:] for row in a]
    r = 0
    for j in range(4):
        i = next((i for i in range(r, 4) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        for i in range(r+1, 4):
            u = a[i][j] * pow(a[r][j], -1, P)
            a[i] = [(x-u*y) % P for x, y in zip(a[i], a[r])]
        r += 1
    return r


def classify(q):
    A = [[0]*4 for _ in range(4)]
    for e, v in zip(mon, q):
        i, j = [i for i, n in enumerate(e) for _ in range(n)]
        A[i][j] = (A[i][j]+6*v) % P
        A[j][i] = (A[j][i]+6*v) % P
    r = rank(A)
    counts[r] += 1
    if r > 2:
        exceptional[r].append(q)
        return
    # Normalize at a vector u of value 1. Thus Q = (Au)^2 - C
    # with C a quadratic form of rank at most 1.
    u = (0, 0, 1-A[3][3], 1)
    ell = [sum(x*y for x, y in zip(row, u)) % P for row in A]
    assert sum(x*y for x, y in zip(ell, u)) % P == 1
    C = [[(s*t-x) % P for t, x in zip(ell, row)] for s, row in zip(ell, A)]
    if r == 1:
        assert not any(map(any, C))
        planes = [ell, ell]
    else:
        j = next(i for i in range(4) if C[i][i])
        v, d = C[j], C[j][j]
        assert all((s*t-d*x) % P == 0 for s, row in zip(v, C) for t, x in zip(v, row))
        roots = [k for k in range(P) if (d*k*k-1) % P == 0]
        if not roots:
            # Both geometric factors have exactly this support and
            # neither can be a pairing plane (all those here are rational).
            assert sum(bool(s or t) for s, t in zip(ell, v)) <= 3
            return
        assert len(roots) == 2
        planes = [[(s+k*t) % P for s, t in zip(ell, v)] for k in roots]
    patterns = []
    for f in planes:
        h = [i for i, a in enumerate(f) if a]
        assert 1 <= len(h) <= 3
        if len(h) == 2 and f[h[0]] == f[h[1]]:
            patterns.append(set(h))
    if len(patterns) == 2:
        paired[len(patterns[0] & patterns[1])] += 1


def conic():
    t = Symbol("t")
    w = 2+t+5*t**2
    y = -6*t-8
    z = 4*w+t*y
    assert Poly(w*w-z*w+5*z*z+4*y*w+y*z+2*y*y, t, modulus=P).is_zero
    h = Poly(y**7+z**7+w**7, t, modulus=P)
    assert h.degree() == 14 and h.gcd(h.diff()).degree() == 0


def quartics():
    x, y = Symbol("x"), Symbol("y")
    expected = [
        None,
        (1+x)+(1+x+x*x)*y+x*(1+x)*y*y,
        (1+x+x*x)*(1+y*y)+x*y,
    ]
    for r, E in zip([3, 4, 5], expected):
        for i in range(5):
            basis = list(product(range(i+1), range(5-i)))
            rows = [[int((a+k*b) % 7 == j)-int((a+k*b) % 7 == 6)
                     for a, b in basis] for k in (2, r) for j in range(6)]
            ker = Matrix(rows).nullspace()
            if i != 2 or E is None:
                assert not ker
                continue
            assert len(ker) == 1
            poly = sum(c*x**a*y**b for c, (a, b) in zip(ker[0], basis))
            assert (poly-E).expand() == 0
            D = discriminant(poly, y)
            assert Poly(D, x).degree() == 4
            assert discriminant(D, x) == {4: -7168, 5: 26880}[r]


quartics()
counts = Counter()
paired = Counter()
exceptional = {3: [], 4: []}
seen = set()
for line in stdin:
    d, k, *q = map(int, line.split())
    assert (d, k) == (7, 2) and len(q) == 10 and all(0 <= x < P for x in q)
    assert tuple(q) not in seen
    seen.add(tuple(q))
    classify(q)
assert burnside() == 108582697
assert counts == {1: 5, 2: 215, 3: 1, 4: 1}
assert paired == {0: 1, 1: 1, 2: 1}
assert exceptional[3] == [[1, 10, 5, 4, 1, 2, 0, 0, 0, 0]]
assert exceptional[4] == [[0, 1, 0, 0, 0, 0, 0, 0, 10, 0]]
conic()
print("orbits", burnside(), "retained", len(seen), "by rank", dict(counts))
print("paired factors by support intersection", dict(paired))
print("exceptional sections and squarefree conic restriction verified")
