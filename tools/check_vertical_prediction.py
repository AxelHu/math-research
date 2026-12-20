#!/usr/bin/env python3
"""Exact finite checks for Vertical prediction from joint eigenfunctions.

Run with Python 3.10 or later. No third-party packages are needed.
These examples do not enter the proof.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def check(condition, description):
    if not condition:
        raise ValueError(description)


def vanishes(exponents, q):
    """For q a power of two, the cyclotomic polynomial is X^(q/2)+1."""
    counts = Counter(x % q for x in exponents)
    return all(counts[t] == counts[(t + q // 2) % q] for t in counts)


def check_shell(t):
    q = 2**t
    period = q // 4
    orbit = [pow(3, j, q) for j in range(period)]
    check(set(orbit) == {r for r in range(q) if r % 8 in (1, 3)}, "phase orbit")
    for power in [1, 2]:
        check(vanishes((power * u for u in orbit), q), "nonzero phase moment")

    # Translation reduces a row pair to the relative shift. Odd powers
    # of a primitive q-th root preserve all these cancellation tests.
    nonzero = []
    for shift, residue in enumerate(orbit):
        if not vanishes(((residue - 1) * u for u in orbit), q):
            nonzero.append(shift)
            check(shift % (q // 32) == 0, "Gram support")
    check(len(nonzero) <= 8, "Gram row count")
    return len(nonzero)


def convolution(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def kernel(m):
    # Fourier coefficients of |1 + z + ... + z^(m-1)|^16.
    coefficients = [1]
    for _ in range(16):
        coefficients = convolution(coefficients, [1] * m)
    middle = 8 * (m - 1)
    return [Fraction(c, coefficients[middle]) for c in coefficients[middle:]]


def filtered(k, m, factors):
    # All locations in this check are +1 or -1, possibly repeated.
    # Work with rational Taylor coefficients, including the full
    # truncated inverse before applying the finite convolution kernel.
    weights = kernel(m)
    degree = len(weights) - 1
    w, g = [1], [1]
    check(k * sum(delta for _, delta in factors) <= 1, "gap budget")
    for point, delta in factors:
        rho = 1 - delta
        forward = [1] + [
            -delta * point**i * rho**(i - 1) for i in range(1, degree + 1)
        ]
        inverse = [1] + [delta * point**i for i in range(1, k)]
        w = convolution(w, forward)[: degree + 1]
        g = convolution(g, inverse)[:k]
    raw = convolution(w, g)
    answer = [c * wgt for c, wgt in zip(raw, weights)]
    check(answer[:k] == [1] + [0] * (k - 1), "lost prediction gap")
    check(sum(map(abs, g)) <= 3, "inverse coefficient sum")
    return answer


def evaluate(poly, x):
    return sum(a * x**i for i, a in enumerate(poly))


def check_gap():
    factors = [(1, Fraction(1, 16)), (-1, Fraction(1, 32)), (1, Fraction(1, 32))]
    values = []
    for m in (8, 16, 32):
        poly = filtered(8, m, factors)
        values.append([abs(evaluate(poly, p)) for p in (1, -1)])
    for i in (0, 1):
        check(values[-1][i] < values[0][i], "example lacks attenuation")
    return values


def check_packet():
    # Repeated frequencies and different polynomial lengths are allowed.
    packets = [(2, [1, -3]), (-1, [2, 4, -1]), (2, [5]), (3, [])]
    total = 0
    for r, s in product(range(16), repeat=2):
        direct = sum(
            w**(r + s) * evaluate(poly, r + s) for w, poly in packets
        )
        separated = sum(
            w**r * r**i * w**s * sum(
                c * comb(k, i) * s**(k - i) for k, c in enumerate(poly) if k >= i
            )
            for w, poly in packets for i in range(len(poly))
        )
        check(direct == separated, "Hankel factorization")
        total += 1
    return total


def check_averages():
    # Assign a positive residual which is orthogonal to all components.
    for m in range(1, 65):
        weights = [Fraction(1, i * (i + 1)) for i in range(1, m + 1)]
        residuals = [1]
        for weight in weights:
            residuals.append(residuals[-1] - weight)
        average = sum(residuals[:-1]) / m
        weighted = residuals[-1] + sum(
            i * weight for i, weight in enumerate(weights, start=1)
        ) / m
        check(average == weighted, "weighted residual identity")


def check_decoder():
    # Uniform invariant laws on complete odd grids with gcd(q,6)=1.
    for q in (5, 7, 11, 25, 35, 49, 101):
        for n in range(1, 11):
            k = 8
            frequencies = Counter()
            for r in range(q):
                prefix, tail = divmod(2**k * r, q)
                suffix = 2**n * tail // q
                frequencies[suffix, prefix % 2] += 1
            direct = Counter(((2 * r % q) * 2**n // q, 2 * r // q) for r in range(q))
            check(frequencies == direct, "suffix stationarity")
            if 2**n >= q:
                check(len({b for b, _ in frequencies}) == q, "exact decoding")


def main():
    rows = [check_shell(t) for t in range(7, 13)]
    print("nonzero correlations per period", rows)
    print("Hankel entries checked", check_packet())
    values = check_gap()
    print("gap filter at M = 32, absolute values rounded for display",
          [round(float(x), 6) for x in values[-1]])
    check_averages()
    check_decoder()
    print("all finite checks passed")


if __name__ == "__main__":
    main()
