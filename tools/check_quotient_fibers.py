#!/usr/bin/env python3
"""Independent checks of the three exceptional quotient maps.

Recover matrices from their permutations, build the actual trace
quotient C/(z^p - z), and inspect all its critical fibers over F_(p^2).
Use integer arithmetic throughout. No other scripts or data are read.
"""

from collections import Counter, defaultdict
from itertools import product
from math import comb, gcd


def project(a, b, p):
    return a * pow(b, -1, p) % p if b % p else p


def action(m, p):
    a, b, c, d = m
    return tuple(project(a * i + b, c * i + d, p) for i in range(p)) + (project(a, c, p),)


def matrix(sigma, p):
    def column(image):
        return (image, 1) if image < p else (1, 0)

    a, c = column(sigma[p])
    b, d = column(sigma[0])
    x, y = column(sigma[1])
    k = (c * x - a * y) * pow(b * y - d * x, -1, p) % p
    result = (a, b * k % p, c, d * k % p)
    assert action(result, p) == sigma
    return result


def group(p, b, c):
    identity = tuple(range(p + 1))
    gens = (action((0, 1, -1, 0), p), action((2, b, c, -1), p))
    pending = [identity]
    seen = {identity}
    for elt in pending:
        for gen in gens:
            perm = tuple(elt[i] for i in gen)
            if perm not in seen:
                seen.add(perm)
                pending.append(perm)
            assert len(seen) <= p + 1
    assert sorted(elt[p] for elt in seen) == list(identity)
    return [matrix(elt, p) for elt in pending]


def independent_rows(rows, p):
    basis = []
    for v in rows:
        for pivot, u in basis:
            if v[pivot]:
                v = [(a - v[pivot] * b) % p for a, b in zip(v, u)]
        if any(v):
            index = next(i for i, a in enumerate(v) if a)
            scale = pow(v[index], -1, p)
            yield v
            basis.append((index, [scale * a % p for a in v]))


def interpolation_degree(matrices, p):
    coords = tuple(zip(*matrices))
    basis = [[1] * len(matrices)]
    for degree in range(1, p - 1):
        rows = [[u * v % p for u, v in zip(f, g)] for f in basis for g in coords]
        basis = list(independent_rows(rows, p))
        if degree == 1:
            assert len(basis) == 4
        if len(basis) == len(matrices):
            return degree
    raise AssertionError("interpolation failed")


def add(a, b, p):
    out = list(a) + [0] * max(0, len(b) - len(a))
    for i, v in enumerate(b):
        out[i] = (out[i] + v) % p
    return out


def multiply(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    terms = [(i, c) for i, c in enumerate(b) if c]
    for j, v in enumerate(a):
        if v:
            for i, c in terms:
                out[i + j] += c * v
    return [t % p for t in out]


def trace_quotient(matrices, p):
    denom = [0, p - 1] + [0] * (p - 2) + [1]
    numerator = [0]
    poles = []
    for a, b, c, d in matrices:
        if c:
            # Homogeneous denominator has degree p+1, affine degree p.
            pole = -d * pow(c, -1, p) % p
            poles.append(pole)
            quotient = [0] * p
            carry = denom[-1]
            for j in range(p - 1, -1, -1):
                quotient[j] = carry * pow(c, -1, p) % p
                carry = (denom[j] - d * quotient[j]) % p
            assert carry == 0
        else:
            poles.append(p)
            quotient = [(x * pow(d, -1, p)) % p for x in denom]
        numerator = add(numerator, multiply(quotient, [b, a], p), p)
    assert sorted(poles) == list(range(p + 1))
    assert len(numerator) == p + 2 and numerator[-1] == 1
    return numerator, denom


def analyze_critical_points(C, D, p):
    # For p = 3 (mod 4), write a + i*b as (a,b), with i*i = -1.
    assert p % 4 == 3

    def mul(x, y):
        a, b = x
        c, d = y
        return (a * c - b * d) % p, (a * d + b * c) % p

    def sub(x, y):
        return (x[0] - y[0]) % p, (x[1] - y[1]) % p

    def inverse(x):
        a, b = x
        norm = pow(a * a + b * b, -1, p)
        return a * norm % p, -b * norm % p

    def evaluate(poly, x, order=0):
        a, b = 0, 0
        for j in range(len(poly) - 1, order - 1, -1):
            a, b = mul((a, b), x)
            a = (a + poly[j] * comb(j, order)) % p
        return a, b

    derivative = [j * C[j] % p for j in range(1, len(C))]
    wronskian = add(multiply(derivative, D, p), C, p)
    assert len(wronskian) == 2 * p + 1 and wronskian[-1] != 0
    zero = (0, 0)
    fibers = defaultdict(list)
    for x in product(range(p), repeat=2):
        if evaluate(wronskian, x) != zero:
            continue
        y = mul(evaluate(C, x), inverse(evaluate(D, x)))
        index = next(
            j for j in range(1, p + 2) if evaluate(C, x, j) != mul(y, evaluate(D, x, j))
        )
        assert index >= 2 and gcd(index, p) == 1
        fibers[y].append(index)
    assert sum(e - 1 for values in fibers.values() for e in values) == 2 * p
    assert all(sum(values) == p + 1 and len(set(values)) == 1 for values in fibers.values())

    R = [(1, 0)]
    for y, values in fibers.items():
        exponent = (p + 1) // values[0] - 1
        for _ in range(exponent):
            R = [sub(a, mul(y, b)) for a, b in zip([zero] + R, R + [zero])]
    assert len(R) == p + 1 and R[p - 1] == zero
    assert all(imag == 0 for _, imag in R)
    return {y: values[0] for y, values in fibers.items()}, [a for a, _ in R], wronskian


def substitute(form, C, D, p):
    out = [form[-1]]
    d_power = [1]
    for coefficient in reversed(form[:-1]):
        d_power = multiply(d_power, D, p)
        out = add(multiply(out, C, p), multiply(d_power, [coefficient], p), p)
    return out


def verify(p, b, c, signature):
    matrices = group(p, b, c)
    degree = interpolation_degree(matrices, p)
    C, D = trace_quotient(matrices, p)
    fibers, R, wronskian = analyze_critical_points(C, D, p)
    assert sorted(fibers.values()) == signature
    product_form = multiply(substitute(R, C, D, p), wronskian, p)
    assert all(j % p == 0 for j, a in enumerate(product_form) if a)

    W = [0] * (p + 2)
    for j, a in enumerate(R):
        if a:
            W[j + 1] = a * pow(j + 1, -1, p) % p
    pullback = substitute(W, C, D, p)
    assert all(j % p in (0, 1) for j, a in enumerate(pullback) if a)
    print(f"p={p}, |J|={len(matrices)}, interpolation degree={degree}")
    print(f"  (real,imaginary):ramification index = {fibers}")
    print(f"  C nonzero terms (degree, coeff) = {[(i, a) for i, a in enumerate(C) if a]}")
    print(f"  pullback residues = {Counter(i % p for i, a in enumerate(pullback) if a)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable Python assertions")
    verify(11, 5, 6, [2, 3, 3])
    verify(23, 6, 11, [2, 3, 4])
    verify(59, 2, 28, [2, 3, 5])
