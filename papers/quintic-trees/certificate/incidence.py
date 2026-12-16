"""Geometric tests over F_11 and F_121. Run from the certificate directory."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

import numpy as np
import sympy as S

from lattice import families, catalog
from sections import X, monomials

p = 11
mu = [a for a in range(1, p) if pow(a, 5, p) == 1]
minus = [a for a in range(1, p) if pow(a, 5, p) == 10]
lines = list(product(range(3), minus, minus))
conics = [(1, *t) for t in product(mu, repeat=3)]
ALL = lines + conics
DATA = [
    list(map(int, row.split()))
    for row in Path("survivors.txt").read_text().splitlines()
]
assert [r[0] for r in DATA] == [2] * 34 + [3] * 5 + [4]


def form(i):
    k, *c = DATA[i]
    V = (
        [a * b for a, b in combinations_with_replacement(X, 2)]
        if k == 2
        else [S.prod(x**v for x, v in zip(X, e)) for e in monomials(k)]
    )
    assert len(c) == len(V)
    return sum(a * b for a, b in zip(c, V))


def sos(h):
    H = S.Poly(h, *X, modulus=p)
    return [
        int(H.coeff_monomial(a * b)) % p for a, b in combinations_with_replacement(X, 2)
    ]


def same_quadric(i, Q):
    # A specified easier presentation of one of the quadrics.
    u = np.zeros((4, 4), dtype=int)
    u[np.triu_indices(4)] = sos(Q)
    target = DATA[i][1:]
    r = np.array(list(permutations(range(4))))
    V = np.array([(1, *a) for a in product(mu, repeat=3)])
    h = (u + u.T)[r[:, :, None], r[:, None, :]]
    h = (h[:, None, :, :] * (V[:, :, None] * V[:, None, :])[None, :, :, :]) % p
    a, b = np.triu_indices(4)
    h = h.reshape((-1, 4, 4))[:, a, b]
    h[:, [0, 4, 7, 9]] = h[:, [0, 4, 7, 9]] * 6 % p
    piv = next(j for j, m in enumerate(target) if m)
    assert ((h * target[piv] - h[:, piv, None] * target) % p == 0).all(axis=1).any()


# Elements a+b*i, i^2=-1, are stored as a+11*b.
def mul(x, y):
    return (x % p * (y % p) - x // p * (y // p)) % p + p * (
        (x % p * (y // p) + x // p * (y % p)) % p
    )


def lin(x, h):
    return (x % p @ h % p) + p * ((x // p) @ h % p)


T = np.arange(p * p)
IV = ((mul(T[:, None], T[None, :]) == 1) * T[None, :]).sum(axis=1)
assert (mul(IV, T) == (T != 0)).all()


@cache
def rows(c):
    if len(c) == 3:
        i, a, b = c
        (u, v), (r, s) = families[i]
        m = np.zeros((122, 4), dtype=int)
        m[:121, u] = mul(T, a)
        m[:121, v] = T
        m[:121, r] = b
        m[:121, s] = 1
        m[-1, u] = a
        m[-1, v] = 1
    else:
        m = np.array(
            [(0, 1, y, z) for y in T for z in T]
            + [(0, 0, 1, t) for t in T]
            + [(0, 0, 0, 1)]
        )
        m[:, 0] = lin(m, -np.array(c))
        m = m[lin(mul(m, m), np.array(c) ** 2) == 0]
    m = mul(m, IV[m[np.arange(len(m)), (m != 0).argmax(axis=1)]][:, None])
    data = set(map(tuple, m.tolist()))
    assert len(data) == 122
    return data


@cache
def rational(c):
    pts = np.array([a for a in rows(c) if max(a) < p], dtype=int)
    assert len(pts) == 12
    return pts


def components(G):
    g = S.Poly(G, *X, modulus=p).as_expr()
    fn = S.lambdify(X, g, "numpy")
    # At most eight zeros on the normalization unless the restriction is zero.
    cs = [c for c in ALL if not (np.asarray(fn(*rational(c).T)) % p).any()]
    return cs


def multiple(G, c):
    assert S.Poly(G, *X).total_degree() == 2
    pts = rational(c)
    Y = S.Matrix([G.diff(x) for x in X]).jacobian(X)
    d = pts @ np.array(Y, dtype=int) % p
    v = pts**4 % p
    # Used only on lines, or the square of a plane.  On a conic the
    # minors have degree ten on P^1; twelve samples still suffice.
    return not (
        (d[:, :, None] * v[:, None, :] - v[:, :, None] * d[:, None, :]) % p
    ).any()


def equations(c):
    if len(c) == 4:
        v = np.array(c)
        return [
            sum(t * x for t, x in zip(c, X)),
            sum(t * t * x * x for t, x in zip(c, X)),
        ]
    i, a, b = c
    (u, v), (r, s) = families[i]
    return [X[u] - a * X[v], X[r] - b * X[s]]


@cache
def tangents(c, pt):
    h = S.Matrix(equations(c)).jacobian(X).T
    return [
        np.array(
            [
                lin(
                    np.asarray((1, *pt)),
                    np.array(
                        [int(S.Poly(h[i, j], *X).coeff_monomial(y)) for y in (1, *X)]
                    ),
                )
                for i in range(4)
            ]
        )
        for j in range(2)
    ]


@cache
def overlap(c, d):
    R = {}
    for P in rows(c) & rows(d):
        x = np.array(tangents(c, P) + tangents(d, P), dtype=int)
        z = 0
        for k in range(4):
            for j in range(z, 4):
                if x[j, k]:
                    x[[z, j]] = x[[j, z]]
                    x[z] = mul(x[z], IV[x[z, k]])
                    x[z + 1 :] = lin(
                        np.stack([x[z + 1 :], mul(x[z + 1 :, k, None], x[z])], axis=-1),
                        np.array([1, -1]),
                    )
                    z += 1
                    break
        assert z in (2, 3)
        R[P] = 4 - z
    assert sum(R.values()) <= 2
    return R


def profile(cs):
    hits = {}
    for c, d in combinations(sorted(set(cs)), 2):
        for pt, n in overlap(c, d).items():
            hits.setdefault(pt, []).append((c, d, n))
    z = []
    for pt, ls in hits.items():
        supp = set(x for c, d, n in ls for x in (c, d))
        assert len(supp) * (len(supp) - 1) == 2 * len(ls)
        z.append((len(supp), max(n for c, d, n in ls), sum(cs.count(x) for x in supp)))
    return sorted(q for q in z if q[0] > 2 or q[1] > 1)


def report():
    for i in range(40):
        G = form(i)
        cs = components(G)
        mult = []
        if i < 34:
            mult = [c for c in cs if multiple(G, c)]
            cs += mult
        else:
            base = catalog()[-1 if i < 39 else -2][2]
            for j, a, b in base:
                cs.remove((j, -pow(3, a, p) % p, -pow(3, b, p) % p))
        L = sum(len(c) == 3 for c in cs)
        C = len(cs) - L
        print(i, L, C, len(mult), dict(Counter(profile(cs))))


if __name__ == "__main__":
    report()
