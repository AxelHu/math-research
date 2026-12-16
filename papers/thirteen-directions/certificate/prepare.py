"""Prepare projective checks and Frob factors for the two affine searches."""

import sys
from collections import Counter
from functools import cache
from itertools import product
from math import comb

import numpy as np
from sympy import Poly, Symbol, cyclotomic_poly, symbols

from lattice import classes, families, lines


@cache
def exps(k):
    return [e for e in product(range(k + 1), repeat=4) if sum(e) == k and e[0] < 5]


@cache
def cut(p, k, idx, o):
    """Coefficient of h^o, indexed by T degree, reduced in the field of fifth roots."""
    f, a, b = lines[idx]
    (i, j), (l, m) = families[f]
    M = exps(k)
    A = np.zeros((k + 1 + 5 * o, 5, len(M)), dtype=np.int64)
    for r, e in enumerate(M):
        z = (a * e[i] + b * e[l]) % 5
        y = (-1) ** (e[i] + e[l])
        for t in range(o + 1):
            u = sum(
                (-1) ** (t - c) * comb(t, c) * comb(e[i] + 5 * c, o)
                for c in range(t + 1)
            )
            A[e[i] + e[j] + 5 * t, z, r] = u * y
            if t < o:
                y = (-y * (e[l] - 5 * t) * pow(5 * (t + 1), -1, p)) % p
    if p == 11:
        return (np.array([pow(-2, r, p) for r in range(5)]) @ A) % p
    assert p in (3, 7, 13)
    return ((A[:, 1:, :] - A[:, :1, :]) % p).reshape(-1, A.shape[-1])


def basis(p, k, I):
    V = np.eye(len(exps(k)), dtype=np.int64)
    for l, m in Counter(I).items():
        for t in range(m):
            for r in cut(p, k, l, t):
                v = r @ V % p
                if not v.any():
                    continue
                i = np.argmax(v != 0)
                V = (V - V[:, i, None] @ (v * pow(int(v[i]), -1, p))[None, :]) % p
                V = np.delete(V, i, 1)
                if V.shape[1] == 0:
                    return V
    return V


def factors(p, g):
    X = Symbol("X")
    n = 2 * g * g
    phi = list(range(n + 1))
    for r in range(2, n + 1):
        if phi[r] == r:
            for i in range(r, n + 1, r):
                phi[i] -= phi[i] // r
    m = [i for i in range(1, n + 1) if i % p and phi[i] <= g]
    print(1 + len(m))
    print(1, 0, 1)
    for i in m:
        f = Poly(cyclotomic_poly(i, X), X)
        print(f.degree(), *(int(c) % p for c in reversed(f.all_coeffs())))


def prime(j):
    if j in (4, 8):
        return 11
    return 13 if j in (6, 15, 16, 22, 23, 25, 26, 27, 28, 30) else 7


def accelerated(j):
    return j in (22, 23, 25, 26, 27, 28, 29, 30, 31, 32)


def systems(p, group):
    rows = []
    for j, g, k, I in classes():
        if j >= 34:
            continue
        if (j == 33) != (group == "big"):
            continue
        if p != prime(j) or accelerated(j):
            continue
        B = basis(p, k, I).T
        print("case", j, "degree", k, "dimension", len(B), file=sys.stderr)
        if len(B):
            rows.append((k, j, B))
    factors(p, max(1 + 5 * k * (k + 1) // 2 for k, j, B in rows))
    print(len(rows))
    for k, j, B in sorted(rows):
        print(j, k, *B.shape, 0)
        for v in B:
            print(*v)


def take_nonzero():
    """Case 33: skip the sections divisible by W (covered by quadrics)."""
    x, y, z = symbols("x y z")
    H = [
        Poly(x**a * y**b * z**c * (-x - y - z) ** d, x, y, z, modulus=7)
        for a, b, c, d in exps(3)
    ]
    V = np.array(
        [
            [int(f.coeff_monomial(e)) for f in H]
            for e in product(range(4), repeat=3)
            if sum(e) == 3
        ]
    )
    for row in sys.stdin:
        j, k, *u = map(int, row.split())
        assert (j, k) == (33, 3) and len(u) == 20
        if (V @ u % 7).any():
            print(row.strip())


if __name__ == "__main__":
    p = int(sys.argv[1])
    operation = sys.argv[2]
    assert operation in ("filter", "big", "small")
    if operation == "filter":
        assert p == 7
        take_nonzero()
    else:
        systems(p, operation)
