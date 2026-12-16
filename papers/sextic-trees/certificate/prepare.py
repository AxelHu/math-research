"""Print cyclotomic factors and the complete list of nonempty systems."""
from collections import Counter
import sys
from sympy import Poly, Symbol, cyclotomic_poly
import numpy as np
from geometry import basis, classes, cut, exps, image, lines, motions, p, zeta


def factors():
    X = Symbol('x')
    N = 2*145**2
    phi = list(range(N+1))
    for r in range(2, N+1):
        if phi[r] == r:
            for i in range(r, N+1, r):
                phi[i] -= phi[i]//r
    L = [m for m in range(1, N+1) if m % p and phi[m] <= 145]
    print(1+len(L))
    print(1, 0, 1)  # X
    for m in L:
        f = Poly(cyclotomic_poly(m, X), X)
        print(f.degree(), *(int(a) % p for a in reversed(f.all_coeffs())))


def stabilizer(line, B):
    L = []
    M = exps(2)
    for perm, shift in motions():
        if image(lines[line], perm, shift) != line:
            continue
        idx, mu = [], []
        for e in M:
            h = tuple(e[perm.index(t)] for t in range(4))
            idx.append(M.index(h))
            mu.append(pow(zeta, -sum(a*b for a, b in zip(shift, e)) % 12, p))
        assert sorted(idx) == list(range(10))
        assert not (cut(2, line, 0) @ (B[:, idx]*np.array(mu)).T % p).any()
        L.append(idx+mu)
    assert len(L) == 48
    return L


def systems():
    rows = []
    for j, d, g, k, I in classes():
        V = basis(k, I)
        if V.shape[1]:
            rows.append((k, j, I, V.T))
    print(len(rows))
    print("Nonempty systems:", sorted(Counter(row[0] for row in rows).items()), file=sys.stderr)
    for k, j, I, B in sorted(rows):
        T = stabilizer(I[0], B) if k == 2 and len(I) == 1 else []
        print(j, k, *B.shape, len(T))
        for row in T:
            print(*row)
        for b in B:
            print(*b)


if __name__ == "__main__":
    factors()
    systems()
