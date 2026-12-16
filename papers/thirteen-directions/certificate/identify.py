"""Identify every residual cycle surviving the finite tests (see README)."""

from collections import Counter
from functools import cache
from itertools import product, permutations, combinations_with_replacement
from sys import argv, stdin

import numpy as np
from sympy import Poly, symbols

from lattice import classes, families, image, lines, meet
from prepare import cut, exps, prime

X = symbols("x y z w")
x, y, z, w = X
presentations = {j: (k,I) for j,g,k,I in classes()}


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
        for o in range(m + 8):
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



def plane(p):
    """If c_i^4 are rational and c_i lie in F_p(mu4) after scaling."""
    roots = {}
    for a in range(p):
        for b in range(7 if p == 7 else 1):
            if a == b == 0:
                continue
            u, v = a * a - b * b, 2 * a * b
            if u * v % p == 0:
                roots.setdefault((u * u - v * v) % p, []).append((a, b))
    assert all(len(r) == 4 for r in roots.values())
    copied = 0
    for C in combinations_with_replacement(sorted(roots), 3):
        n = sum(
            (1 + a + b + c) % p == (x + y + z) % p == 0
            for (a,x), (b,y), (c,z) in product(*(roots[r] for r in C))
        )
        if n >= 6:
            assert all(u % 2 == 0 for u in Counter(C + (1,)).values())
        copied += 1
    assert copied == (56 if p == 7 else 10)
    print("plane triples", copied)


def marked(q):
    t = phases(q)
    return [
        25*i + 5*((t[k]-t[l])%5) + (t[a]-t[b])%5
        for i, ((k,l),(a,b)) in enumerate(families)
    ]


N = np.array([[meet(u,v) for v in lines] for u in lines])
H = np.array([1 - N[marked(q)].sum(axis=0) for q in range(125)])


def previous(v, L):
    """Identify the residual twelve by contacts, up to coordinate permutations."""
    for J, I in [(21,[31,34,37,38,42,43,46,49]),
                 (28,[7,8,11,14,16,19,22,23]),
                 (30,[1,2,3,4,8,11,19,22])]:
        for perm in permutations(range(4)):
            f = lambda t: lines.index(image(lines[t], perm))
            if (v == 4 - N[list(map(f,I))].sum(axis=0)).all():
                return J
    assert False, (L,v)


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



def orbit(G, p):
    T = exps(3)
    a = list(map(int,G))
    return {
        tuple(c * a[T.index(tuple(e[i] for i in perm))] % p for e in T)
        for perm in permutations(range(4)) for c in range(1,p)
    }


def classify(j, k, a):
    p = prime(j)
    assert 0 <= j <= 35 and p in (7, 13)
    assert len(a) == len(exps(k)) and any(a)
    expected_k,I = (3,[]) if j == 35 else presentations[j]
    assert expected_k == k
    L = factor_lines(p,k,a,I)
    Q = conics(p,k,a)
    if j == 35:
        Q.remove(0)
    r = 13 - len(L) - 2*len(Q)
    v = k - N[I+L].sum(axis=0)
    for q in Q + ([0] if j == 35 else []):
        v -= H[q]
    while r >= 2:
        for q in range(125):
            if sum(v[marked(q)]) > r:
                Q.append(q)
                v -= H[q]
                r -= 2
                break
        else:
            break
    if r == 5 and (v==1).all():
        return "plane"
    if j in (23,25,27,30) and r >= 11:
        l = {23:0,25:25,27:0,30:50}[j]
        assert not Q and l in L
        D = v + N[[u for u in L if u != l]].sum(axis=0)
        assert L.count(l) == 1
        case = previous(D,l)
        if case == 28:
            assert L == [l]
        return "previous " + str(case)
    if j in (33,34) and r == 9:
        assert not Q and any((v == 2 - N[i]).all() for i in (25,50))
        return "quadric"
    if j == 35 and r == 12:
        assert not Q and L in ([0],[25],[50])
        for i,G in enumerate(['15236126515551552523', '32545255232522525254']):
            if tuple(a) in orbit(G,p):
                return "special " + str(i+1)
    assert r == 0 and not v.any(), (j,r,L,Q,a)
    assert max(Counter(L).values(),default=0) <= 3
    shape(L,Q)
    if stars(L) < p:
        return "tame"
    assert p == 7
    S = Counter((f,i,t) for h in L for f,a,b in [lines[h]] for i,t in enumerate((a,b)))
    assert sum(n >= 7 for n in S.values()) == 1
    if Q:
        assert set(Q) == {0}
        return "wild Q"
    if j == 33:
        for T,U in ((x+z,y+w),(y+w,x+z)):
            for poly,tag in ((T**3,"cube"),(T*T*U,"opposite")):
                pT = Poly(poly,*X)
                if any(all((q * int(pT.coeff_monomial(e)) - c)%p == 0
                           for e,c in zip(exps(3),a)) for q in range(1,p)):
                    return tag
    if max(Counter(L).values()) <= 2:
        assert len(set(lines[h][0] for h in L)) > 1
        return "wild double"
    assert stars(L) == 7, (j,L,a)
    [(f,i,t)] = [s for s,n in S.items() if n >= 7]
    here = [l for l in L if lines[l][0]==f and lines[l][i+1]==t]
    assert len(here) == 7 and sorted(Counter(here).values()) == [1,1,1,1,3]
    assert all(lines[l][0]!=f for l in L if l not in here)
    return "wild triple"


if __name__ == "__main__":
    for p in (7,13):
        plane(p)
    count = Counter()
    for row in stdin:
        j,k,*a = map(int,row.split())
        count[j,classify(j,k,a)] += 1
    for j in range(36):
        print(j, sum(n for (i,s),n in count.items() if i==j),
              sorted((s,n) for (i,s),n in count.items() if i==j))
