"""Build the five input streams for sieve.cpp; see README."""

from collections import Counter
from itertools import permutations, product
import sys

from sympy import Poly, Symbol, cyclotomic_poly, symbols
from params import basis, classes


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


def septic(d):
    factors(19, 36)
    x, y, z, w = variables = symbols("x y z w")
    A, B = x + y, z + w
    mon = [e for e in product(range(3), repeat=4) if sum(e) == 2]
    if d == 12:
        sections = [A * (x + z)] + [(A + B) * v for v in variables]
        group = []
    elif d == 13:
        sections = [
            A * A,
            A * B,
            B * B,
            A * (x - y),
            B * (x - y),
            A * (z - w),
            B * (z - w),
        ]
        group = [p for p in permutations(range(4)) if p[0] // 2 == p[1] // 2]
    else:
        raise ValueError(d)
    print(1)
    print(7, 2, len(sections), 10, len(group))
    for perm in group:
        print(*(mon.index(tuple(e[i] for i in perm)) for e in mon), *([1] * 10))
    for g in sections:
        h = Poly(g, *variables)
        print(*(int(h.coeff_monomial(e)) % 19 for e in mon))


def sextic(d):
    rows = []
    for j, dg, g, k, I in classes():
        if dg != d or k == 2:
            continue
        V = basis(k, I)
        if V.shape[1]:
            rows.append((k, j, V.T))
    factors(13, max(1 + 3 * k * (k + 2) for k, j, B in rows))
    print("Systems:", sorted(Counter(k for k, j, B in rows).items()), file=sys.stderr)
    print(len(rows))
    for k, j, B in sorted(rows):
        print(j, k, *B.shape, 0)
        for b in B:
            print(*b)


if __name__ == "__main__":
    D, d = map(int, sys.argv[1:])
    if D == 6 and d == 0:
        factors(13, 25)
    elif D == 6 and d in (12, 13):
        sextic(d)
    elif D == 7 and d in (12, 13):
        septic(d)
    else:
        raise ValueError((D, d))
