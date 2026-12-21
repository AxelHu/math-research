"""Finite checks of algebraic identities in the local backward transfer note.

Run with Python 3.10 or newer. Only the standard library is used. The checks
are independent examples, not a proof of the asymptotic statements.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def det(matrix):
    if not matrix:
        return 1
    return sum(
        (-1) ** j * x * det([row[:j] + row[j + 1:] for row in matrix[1:]])
        for j, x in enumerate(matrix[0])
    )


def product(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            result[j + k] += x * y
    return result


def power(a, n):
    result = [1]
    for _ in range(n):
        result = product(result, a)
    return result


def evaluate(a, z):
    return sum(x * z**j for j, x in enumerate(a))


def hasse(a, j):
    return [comb(k, j) * a[k] for k in range(j, len(a))]


def add_polynomial(a, b, scale=1):
    result = list(a) + [0] * max(0, len(b) - len(a))
    for j, y in enumerate(b):
        result[j] += scale * y
    return result


def source(m, i, j):
    return [0] * j + product(power([1, 1], 2 * m - 1 - i), power([1, -1], m))


def jet(a, j, z):
    return (z * (1 - z**2))**j * evaluate(hasse(a, j), z)


def interpolation():
    m = 7
    original = [source(m, 4, 3), source(m, 4, 4), source(m, 10, 14)]
    first = add_polynomial(original[0], original[1], -1)
    merged = [first, [0] + first, original[2], [0] + original[2]]
    units = [original[0]] * 2 + [original[2]] * 2
    test = [(-1)**i * (i*i + 2) for i in range(16)]
    nonzero, checks = 0, 0
    for q in (5, 9, 13):
        integerized = product([q, 1], test)
        for point in (-4, -2, 2, 3):
            z = F(point)
            b = z * (1 - z*z)
            for rows in ((0, 1, 2, 3), (0, 1, 4, 5), (0, 2, 3, 5)):
                def p(i, a):
                    return jet(merged[a], i, z) / evaluate(units[a], z)

                matrix = [[p(i, a) for a in range(4)] for i in rows]
                minor = det(matrix)
                nonzero += bool(minor)
                operators = []
                for a in range(4):
                    cramer = [row.copy() for row in matrix]
                    for idx, i in enumerate(rows):
                        cramer[idx][a] = jet(integerized, i, z)
                    operators.append(det(cramer))
                for subset in combinations(range(5), 3):
                    indices = subset + (max(subset) + 1,)
                    n = indices[-1]
                    matrix0 = [
                        [jet(f, i, z) / evaluate(f, z) for f in original]
                        for i in indices
                    ]
                    coeff = [0] * (n + 1)
                    for idx, i in enumerate(indices):
                        coeff[i] = (-1)**(idx + 3) * det(matrix0[:idx] + matrix0[idx+1:])
                    target = minor * (q + z)**(n + 1) * sum(
                        coeff[i] * jet(test, i, z) for i in indices
                    )
                    # Clear denominators in (Q+z)^(N+1) T (Q+z)^(-1).
                    conjugate = [
                        sum(
                            coeff[i] * (-b)**(i - j) * (q + z)**(n - i + j)
                            for i in indices if i >= j
                        ) for j in range(n + 1)
                    ]
                    total = 0
                    for j, x in enumerate(conjugate):
                        current = minor * jet(integerized, j, z)
                        current -= sum(p(j, a) * operators[a] for a in range(4))
                        total += x * current
                    for a in (0, 2):
                        total += sum(conjugate[j] * p(j, a) for j in range(n + 1)) * (
                            operators[a] - q * operators[a+1]
                        )
                    check(total == target, "low-height interpolation")
                    checks += 1
    check(nonzero >= 24, "too few invertible jet samples")
    return checks


def heat():
    tests = 0
    for h in (3, 4, 9, 17):
        u, v = 1 - h, 1 - 2 * h
        for m in (2, 4, 6):
            y = F(11, 127)
            def x(i, j):
                r = u**i * v**(10 * m - j) * y
                return r - (r + F(1, 2)) // 1
            bottom = [x(0, j) for j in range(10*m + 1)]
            top = [x(2*m, j) for j in range(10*m + 1)]
            kernel = product([1, 0, -1], [1, 1])
            check(sum(map(abs, power(kernel, 2))) == 12, "filter contraction")
            lhs = product(power(kernel, m), bottom)
            rhs = [2**(2*m) * a for a in product(power([1, -1], m), top)]
            for i in range(2*m):
                for j in range(10*m + 1):
                    e = 2*x(i+1, j) - x(i, j) - x(i, j-1)
                    check(e.denominator == 1, "integrality of carry")
                    if e:
                        rhs = add_polynomial(rhs, source(m, i, j), -2**i * e)
            for a in range(3*m + 1, 10*m + 1):
                check(lhs[a] == rhs[a], "heated identity")
                check((lhs[a-1] - v * lhs[a]).denominator == 1, "integerization")
                tests += 1
    return tests


def geometric_extraction():
    rng = Random(240)
    tests = 0
    for n in range(8):
        for v in (-5, -7, -33, -127):
            sample = F(17, 37)
            z = [0, 1, 0, -1]
            coeffs = [product(power(z, i), [rng.randint(-4, 5) for _ in range(6)])
                      for i in range(n + 1)]
            a = 50
            # Direct coefficient computation in the doubly indexed input.
            def seq(j):
                y = sample * F(v)**(a - j)
                return y - (y + F(1, 2)) // 1
            def val(u):
                return sum(x * comb(u + i - k, i) * seq(u + i - k)
                           for i, poly in enumerate(coeffs)
                           for k, x in enumerate(poly))
            result = sum((-1)**(n - t) * comb(n, t) * v**t * val(a + t)
                         for t in range(n + 1))
            expected = sample * evaluate(coeffs[-1], F(v)) / v**n
            check((result - expected).denominator == 1, "leading jet extraction")
            # The conjugated recurrence has the advertised characteristic root.
            values = [F(v)**(-i) * (i + 1)**n for i in range(2*n + 4)]
            recurrence = product(power([-v, 1], n + 1), values)
            check(not any(recurrence[n+1:len(values)]), "geometric recurrence")
            tests += 1
    return tests


if __name__ == "__main__":
    print("heated coefficients", heat())
    print("interpolation identities", interpolation())
    print("geometric recurrences and leading jets", geometric_extraction())
