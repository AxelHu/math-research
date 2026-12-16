"""Feed monic factors in ascending order, followed by the two bases."""

from sympy import Poly, Symbol, cyclotomic_poly, totient
from sections import NET3, NET4, vec

T = Symbol("T")
# ϕ(m)^2 >= m/2.  The largest arithmetic genus needed is 51.
ns = [m for m in range(1, 2 * 51**2 + 1) if m % 11 and totient(m) <= 51]
print(1 + len(ns))
print(1, 0, 1)
for m in ns:
    f = Poly(cyclotomic_poly(m, T), T)
    print(f.degree(), *(int(z) % 11 for z in reversed(f.all_coeffs())))
for k, F in ((3, NET3), (4, NET4)):
    M = vec(F, k)
    print(len(F))
    print(*(n % 11 for n in M))
