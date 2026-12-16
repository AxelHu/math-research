"""Affine leading forms in the quotient by W. Print orbit and Cartier data."""

import sys
from itertools import product, permutations
import numpy as np
from sympy import symbols, Poly
from prepare import exps, factors

p = 7
X = symbols("x y z w")
x, y, z, w = X
W = sum(X)
a, b, c = x + y - z - w, x - y + z - w, x - y - z + w
U = (a, b, c)


def coeff(g, e):
    h = Poly(g, *X, modulus=7)
    return [int(h.coeff_monomial(t)) % 7 for t in exps(e)]


def mon(e):
    return [x**i * y**j * z**k * w**l for i, j, k, l in exps(e)]


def basis(M):
    G = [coeff(u * W, 4) for u in mon(3)] + [coeff(u * M, 4) for u in mon(2)]
    B = np.array(G)
    i = 0
    for j in range(B.shape[1]):
        for m in range(i, len(B)):
            if B[m, j]:
                B[[i, m]] = B[[m, i]]
                v = B[i] * pow(int(B[i, j]), -1, p) % p
                B = (B - B[:, j, None] * v[None, :]) % p
                B[i] = v
                i += 1
                break
    assert i == 26 and not B[i:].any()
    return B[:i]


def projective(L):
    k = next(x for x in L if x % 7)
    return tuple(int(x) * pow(int(k), -1, 7) % 7 for x in L), int(k) % 7


def systems(j):
    M = b * c if j == 34 else a * a + b * b + c * c
    B = basis(M)
    Ls = [
        v
        for v in product(range(7), repeat=3)
        if any(v) and next(t for t in v if t) == 1
    ]
    actions = []
    for perm in permutations(range(4)):
        if j == 34 and {perm[0], perm[1]} not in ({0, 1}, {2, 3}):
            continue
        perm10 = [exps(2).index(tuple(t[k] for k in perm)) for t in exps(2)]
        perm20 = [exps(3).index(tuple(t[k] for k in perm)) for t in exps(3)]
        actions.append((perm10, perm20))
    assert len(actions) == (8 if j == 34 else 24)
    V = {L: coeff(sum(v * x for v, x in zip(L, U)) * M, 3) for L in Ls}
    dic = {projective(f)[0]: (L, projective(f)[1]) for L, f in V.items()}
    assert len(dic) == 57
    ans = []
    for L in Ls:
        orb = set()
        G = []
        for P, Q in actions:
            h, k = projective([V[L][i] for i in Q])
            t, u = dic[h]
            orb.add(t)
            if t == L:
                G.append((P, u * pow(k, -1, 7) % 7))
        assert len(orb) * len(G) == len(actions)
        if L == min(orb):
            ans.append((L, G))
    print(j, len(ans))
    for r in B:
        print(*r)
    for g in mon(2):
        print(*coeff(W * g, 3))
    for i, (L, G) in enumerate(ans):
        print(*L, len(G), *V[L])
        for P, u in G:
            print(*P, u)
        print(j, i, L, len(G), file=sys.stderr)


factors(7, 31)
for j in [34, 35]:
    systems(j)
