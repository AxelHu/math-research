#!/usr/bin/env python3
"""Exact regression checks for the inserted-word construction in Section 4."""

from fractions import Fraction as Q
from itertools import product

A, B = 2, 5
K, M, E = 6, 3, 1
ZERO = (Q(0), Q(0))
ID = (Q(1), Q(0)), ZERO
Z = (Q(1, A), Q(0)), ZERO
H = (Q(A, B), Q(0)), ZERO
C = (Q(B, A**K), Q(0)), ZERO


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def multiply(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


def compose(outer, inner):
    a, (u, v) = outer
    b, translation = inner
    x, y = multiply(a, translation)
    return multiply(a, b), (x + u, y + v)


def power(f, n):
    g = ID
    while n:
        if n % 2:
            g = compose(g, f)
        f = compose(f, f)
        n //= 2
    return g


def rotation(sign):
    return (Q(3, B**(M + 1)), Q(4 * sign, B**(M + 1))), ZERO


def letters():
    yield "C", C
    for kind, linear, base in (("H", H[0], B), ("L", Z[0], A)):
        for i, j in product(range(base), repeat=2):
            yield kind, (linear, (Q(i, base), Q(j, base)))
    yield "R", rotation(1)
    yield "R", rotation(-1)


def return_map(word, spacing):
    n = len(word)
    b0 = (2 * M + E + 2) * n
    spans = [kind for kind, _ in word]
    h, low, b, s = (spans.count(k) for k in "HLCR")
    h0 = b0 - h - 2 * M * s + b
    require(h0 >= 0, "negative number of compensating high letters")
    zeros = power(Z, spacing)
    g = power(compose(zeros, C), b0)
    g = compose(g, zeros)
    for _, f in word:
        g = compose(g, f)
    for kind, f in reversed(word):
        if kind == "R":
            opposite = rotation(-1 if f[0][1] > 0 else 1)
            g = compose(g, compose(zeros, opposite))
    g = compose(g, power(compose(zeros, H), h0))
    final_zeros = 900 * n * spacing
    g = compose(g, power(Z, final_zeros))
    inserted = spacing * (b0 + 1 + s + h0) + final_zeros
    m = K * (b0 + b) + low + inserted - h - h0
    require(m > n, "effective scale too short")
    require(g[0] == (Q(1, A**m), 0), "rotation or scalar factor did not cancel")
    for t in g[1]:
        require((t * A**(m - m // 3)).denominator == 1, "nonzero final digit")


def main():
    alphabet = list(letters())
    require(len(alphabet) == 32, "wrong alphabet")
    count = 0
    for n in (1, 2):
        for w in product(alphabet, repeat=n):
            return_map(w, 2)
            count += 1
    for step in (1, 3, 7, 15, 17):
        word = [alphabet[(31 + i * step) % len(alphabet)] for i in range(7)]
        return_map(word, 3)
        count += 1
    print(f"Verified {count} rational returns, including both rotation signs.")


if __name__ == "__main__":
    main()
