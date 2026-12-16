"""List the test factors for septic quadric sections over the field of order 11."""
from sympy import Poly, Symbol, cyclotomic_poly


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


factors(11, 36)
