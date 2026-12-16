#!/usr/bin/env python3
"""Reproduce the two monic conic searches in the higher powers section.

Only arithmetic in the prime residue fields is used. The test evaluates
polynomials in F_p[x]/(x^2+u*x+v) by repeated multiplication, rather
than factoring a polynomial or interpolating over its roots.
"""
from itertools import product


def divisible(p, d, sign, a, b, c, u, v):
    """Is (a*x+b)^d + x^d + sign*c divisible by x^2+u*x+v?"""
    def raised(i, j):
        h, k = 1, 0
        for _ in range(d):
            h, k = (h*j - v*k*i) % p, (h*i + k*j - u*k*i) % p
        return h, k

    h, k = raised(a, b)
    r, s = raised(1, 0)
    return (h+r+sign*c) % p == (k+s) % p == 0


def solutions(p, d, sign):
    field = range(p)
    choices = {
        (a, b): [(u, v) for u, v in product(field, repeat=2)
                 if divisible(p, d, sign, a, b, 1, u, v)]
        for a, b in product(field, repeat=2)
    }
    for a, b, c in product(field, repeat=3):
        for (u, v), (w, z), t in product(choices[a, b], choices[a, c], field):
            if not (4*v*z + t*u*w - t*t - v*w*w - z*u*u) % p:
                continue
            if all(divisible(p, d, sign, a, b+i*c, 1+i**d,
                             u+i*w, v+i*t+i*i*z)
                   for i in range(1, d+1)):
                yield a, b, c, u, v, w, z, t


def verify(p, d, sign, expected):
    found = set(solutions(p, d, sign))
    if found != expected:
        raise ValueError(f"d={d}: unexpected symmetric difference {found ^ expected}")
    print(f"d={d}, p={p}: {len(found)} smooth monic tests passed")
    for row in sorted(found):
        print(" ", row)


if __name__ == "__main__":
    verify(11, 4, -1, {(a, b, c, a*b % 11, 2, a*c % 11, 2, 3*b*c % 11)
                       for a, b, c in product((1, 10), repeat=3)})
    verify(7, 5, 1, {(6, 6, 6, 1, 1, 1, 1, 1)})
