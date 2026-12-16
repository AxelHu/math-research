"""Identify every residual cycle surviving the finite tests (see README)."""

from collections import Counter
from functools import cache
from itertools import product
from math import prod
from sys import argv, stdin

import numpy as np
from sympy import Poly, symbols

from lattice import classes, families, lines, meet
from prepare import cut, exps

X = symbols("x y z w")
x, y, z, w = X
presentations = {j: (k, I) for j, g, k, I in classes()}


def phases(i):
    return (0, i // 25, i // 5 % 5, i % 5)


@cache
def conic_matrix(p, k):
    # Substitute coordinates scaled by zeta^t. Reduce by W and sum X_i^2.
    D = Poly(x * x + y * y + z * z + (x + y + z) ** 2, x, y, z, modulus=p)
    G = [
        Poly(x**a * y**b * z**c * (-x - y - z) ** d, x, y, z, modulus=p).rem(D)
        for a, b, c, d in exps(k)
    ]
    M = sorted(set(e for g in G for e in g.monoms()))
    coeff = np.array([[int(g.coeff_monomial(e)) for g in G] for e in M])
    powers = np.array([phases(i) for i in range(125)]) @ np.array(exps(k)).T % 5
    if p == 11:
        return (coeff[None, :, :] * np.array([1, 9, 4, 3, 5])[powers[:, None, :]]) % p
    V = (
        coeff[None, :, None, :]
        * np.eye(5, dtype=np.int64)[powers].transpose(0, 2, 1)[:, None, :, :]
    )
    return ((V[:, :, 1:, :] - V[:, :, :1, :]) % p).reshape(125, -1, len(G))


def conics(p, k, a):
    return np.flatnonzero(((conic_matrix(p, k) @ a) % p == 0).all(axis=1)).tolist()


def factor_lines(p, k, a, I):
    L = []
    for i in range(75):
        m = I.count(i)
        for o in range(m + 4):
            if (cut(p, k, i, o) @ a % p).any():
                break
            if o >= m:
                L.append(i)
        else:
            raise ValueError("Unexpected multiplicity", i)
        assert o >= m
    return L


def stars(L):
    C = Counter()
    for i in L:
        f, a, b = lines[i]
        C[f, 0, a] += 1
        C[f, 1, b] += 1
    return max(C.values(), default=0)


def norm(v, p):
    c = pow(next(x for x in v if x), -1, p)
    return tuple(t * c % p for t in v)


def coefficients(g, k, p):
    h = Poly(g, *X, modulus=p)
    return norm([int(h.coeff_monomial(e)) for e in exps(k)], p)


def point_check(a):
    # At the two exceptions count smooth F7 points of the full intersection.
    m = 0
    for i in range(4):
        for tail in product(range(7), repeat=3 - i):
            V = (0,) * i + (1,) + tail
            if sum(t**5 for t in V) % 7:
                continue

            def ev(e):
                return prod(t**s for t, s in zip(V, e))

            if sum(c * ev(e) for c, e in zip(a, exps(3))) % 7:
                continue
            m += 1
            assert (
                (V[0] + V[2]) % 7 == 0
                and (V[1] + V[3]) % 7 == 0
                or sum(V) % 7 == 0
                and sum(t * t for t in V) % 7 == 0
            )
            dg = [
                sum(
                    c * e[r] * ev([s - int(b == r) for b, s in enumerate(e)])
                    for c, e in zip(a, exps(3))
                    if e[r]
                )
                % 7
                for r in range(4)
            ]
            assert any(
                (V[r] ** 4 * dg[s] - V[s] ** 4 * dg[r]) % 7
                for r in range(4)
                for s in range(r)
            )
    assert m == 16


def line_conic_points(i, q):
    # In the coordinates of the unscaled conic. Only rational intersections
    # of two lines matter, and both surviving pairs have nonzero entries.
    t = phases(q)
    f, a, b = lines[i]
    (l, m), (n, o) = families[f]
    a = (a - t[l] + t[m]) % 5
    b = (b - t[n] + t[o]) % 5
    V = set()
    for h in range(1, 11):
        v = [0] * 4
        v[l] = -h * pow(-2, a, 11)
        v[m] = h
        v[n] = -pow(-2, b, 11)
        v[o] = 1
        if sum(v) % 11 or sum(z * z for z in v) % 11:
            continue
        V.add(tuple(z * pow(v[0], -1, 11) % 11 for z in v))
    return V


def at11(L, Q):
    assert len(Q) <= 1 and stars(L) < 11
    if not Q:
        return 0
    E = {}
    for l in set(L):
        for pt in line_conic_points(l, Q[0]):
            E.setdefault(pt, []).append(l)
    triples = [v for v in E.values() if len(v) > 1]
    if triples:
        assert len(triples) == 1 and len(triples[0]) == 2
        assert sum(L.count(l) for l in triples[0]) <= 3
    return int(bool(triples))


def shape(L, Q):
    if not Q:
        return ()
    assert max(Counter(Q).values()) <= 3
    if set(Q) == {0}:
        return (4,)
    T = phases(next(q for q in Q if q))
    orbit = {tuple(r * t % 5 for t in T) for r in range(5)}
    assert all(phases(q) in orbit for q in Q) and len(set(Q)) == len(Q)
    partition = tuple(sorted(Counter(T).values(), reverse=True))
    if partition == (1, 1, 1, 1):
        assert max(Counter(L).values(), default=0) + 2 < 7
    return partition


def check(p):
    total = Counter()
    events = Counter()
    S = Counter()
    quadrics = set()
    for row in stdin:
        j, k, *a = map(int, row.split())
        assert len(a) == len(exps(k))
        key = "".join(map(str, norm(a, p)))
        if p == 7 and k == 2:
            assert j == 5
            quadrics.add(key)
            continue
        if p == 7:
            assert k == 3
            I = {33: [25, 25, 50], 34: [25], 35: [0, 25, 50]}[j]
        else:
            assert k == presentations[j][0]
            assert (p == 11) == (j in (29, 31))
            I = presentations[j][1]
        total[j if p == 7 else k] += 1
        L = factor_lines(p, k, a, I)
        Q = conics(p, k, a)
        if j == 34:
            Q.remove(0)
        r = 12 - len(L) - 2 * len(Q)
        if r and p == 13 and Q == [0]:
            # Residual of degree two meets Q0 negatively.
            assert r == 2
            contact = (
                k * 2
                + 4
                - sum(
                    1 - sum(meet(lines[t], lines[i]) for i in (0, 25, 50))
                    for t in I + L
                )
            )
            assert contact == -4
            Q.append(0)
            r -= 2
            events["double conic"] += 1
        if r:
            assert r == 12
            if p == 13:
                G = (
                    (x * x + y * y) * (z * z + w * w)
                    - 3 * (x * y * (z * z + w * w) + z * w * (x * x + y * y))
                    + 4 * x * y * z * w
                )
                assert j == 28 and norm(a, p) == coefficients(G, 4, p)
                events["two sextics"] += 1
                continue
            assert p == 7 and j == 34
            assert "".join(map(str, a)) in (
                "15236126515551552523",
                "32545255232522525254",
            )
            point_check(a)
            events["no residual points"] += 1
            continue
        highest = max(Counter(L).values(), default=0)
        assert highest <= 3
        if p == 11:
            events["triple"] += at11(L, Q)
            continue
        S[shape(L, Q)] += 1
        if p == 7 and stars(L) >= 7:
            # Doubled substar in pairing 1 (the second pairing),
            # simple substar in pairing 2, each omitting its central line.
            assert j == 33 and not Q
            assert any(
                Counter(L) == Counter({**{i: 2 for i in A}, **{i: 1 for i in B}})
                for A in ((30, 35, 40, 45), (26, 27, 28, 29))
                for B in ((55, 60, 65, 70), (51, 52, 53, 54))
            )
            events["doubled four"] += 1
        else:
            assert stars(L) < p
    print("Counts:", sorted(total.items()))
    print("Events:", sorted(events.items()))
    print("Conic types:", sorted(S.items()))
    if p == 7:
        print("Quadrics:", sorted(quadrics))
        assert quadrics == set(
            """0000106000 0010116000 0001101100 0000100111 0010110111
        0000010021 0001111121 1212212221 0000130163 0101555155""".split()
        )
        for key in ("0010116000", "0010110111"):
            v = conics(7, 2, list(map(int, key)))
            assert len(v) == 5
            print(key, v, shape([], v))
    print("Check complete.")


if __name__ == "__main__":
    check(int(argv[1]))
