"""RREF basis of degree k+1 adjoints vanishing on the fixed part."""

import sys
from prepare import basis, classes, factors, prime, accelerated


def reduced(A, p):
    T = A.copy()
    i = 0
    for j in range(A.shape[1]):
        for m in range(i, len(A)):
            if T[m, j]:
                T[[i, m]] = T[[m, i]]
                v = T[i] * pow(int(T[i, j]), -1, p) % p
                T = (T - T[:, j, None] * v[None, :]) % p
                T[i] = v
                i += 1
                break
    assert i == len(A)
    return T


p = int(sys.argv[1])
rows = []
for j, g, k, I in classes():
    if not accelerated(j) or prime(j) != p:
        continue
    U = basis(p, k, I).T
    R = reduced(basis(p, k + 1, I).T, p)
    print(j, g, k, len(U), len(R), file=sys.stderr)
    assert len(R) == g + 4 and 2 <= len(U) <= 7
    rows.append((k, j, U, R))

factors(p, max(1 + 5 * k * (k + 1) // 2 for k, j, U, R in rows))
print(len(rows))
for k, j, U, R in sorted(rows):
    print(j, k, *U.shape, *R.shape)
    for r in U:
        print(*r)
    for r in R:
        print(*r)
