#!/usr/bin/env python3
"""Exact checks for every mode and the observation cutoffs in mixed-pressure.tex.

The orbit-integral side counts Taylor terms with integer multiplicities.
It does not use first returns, the pole equation, or a spectral expansion.
The prediction side sums ordered compositions of the frequency.
"""

from collections import defaultdict
from fractions import Fraction
from math import comb, factorial


def advance(states, base, degree):
    """Count consecutive digits in the original, unnormalized orbit integral.

    The value at (h,m,d) is the d-th derivative of the weight at zero.
    Keep all carries, including those larger than the remaining degree.
    Carry base, for instance, can return through 1 with total cost one.
    """
    result = defaultdict(int)
    for (h, m, d), weight in states.items():
        left = degree - d
        lo = -((left - h) // base)
        hi = (left + h) // base
        for k in range(lo, hi + 1):
            b = base * k - h
            for a in range(abs(b), left + 1, 2):
                choices = comb(d + a, a) * comb(a, (a + b) // 2)
                result[k, m + k, d + a] += weight * choices
    return result


def log_integral(states, degree):
    """Differentiate Z' = Z (log Z)' with Laurent polynomial coefficients."""
    raw = [dict() for _ in range(degree + 1)]
    for (h, m, d), count in states.items():
        if h == 0:
            raw[d][m] = count
    assert raw[0] == {0: 1}
    result = [{}]
    for n in range(1, degree + 1):
        row = defaultdict(int, raw[n])
        for j in range(1, n):
            scale = comb(n - 1, j - 1)
            for u, a in result[j].items():
                for v, b in raw[n - j].items():
                    row[u + v] -= scale * a * b
        result.append({m: a for m, a in row.items() if a})
    return result


def difference(a, b):
    return [
        {
            m: x.get(m, 0) - y.get(m, 0)
            for m in x.keys() | y.keys()
            if x.get(m, 0) != y.get(m, 0)
        }
        for x, y in zip(a, b)
    ]


def parity(rows):
    return [2 * sum(a for m, a in row.items() if m % 2) for row in rows]


def increments(base, length, degree):
    states = {(0, 0, 0): 1}
    previous = log_integral(states, degree)
    for _ in range(length):
        states = advance(states, base, degree)
        current = log_integral(states, degree)
        yield difference(current, previous)
        previous = current


def leading(base, m, cutoff):
    """Contribution B_{m,cutoff} from ordered compositions of m."""

    def extend(left, last, length, denominator):
        if left == 0:
            if last == 1 and length >= cutoff:
                return Fraction(1, denominator)
            return Fraction(0)
        total = Fraction(0)
        for h in range(1, left + 1):
            index = base * h - last
            if index >= 0:
                total += extend(left - h, h, length + 1, denominator * factorial(index))
        return total

    return extend(m, 0, 0, 1)


def check(base, modes):
    assert modes >= 3 and modes % 2 == 1
    degree = (base - 1) * modes + 3
    samples = list(increments(base, modes + 2, degree))
    pressure = samples[-1]
    assert samples[-2] == pressure
    for m in range(1, modes + 1):
        d = (base - 1) * m + 2
        for sign in (1, -1):
            assert all(sign * m not in row for row in pressure[:d])
            assert pressure[d][sign * m] == factorial(d) * leading(base, m, 1)
            assert sign * m not in pressure[d + 1]

        omitted = difference(pressure, samples[m - 1])
        value = Fraction(factorial(d), factorial(base) * factorial(base - 1) ** (m - 1))
        assert all(not row for row in omitted[:d])
        assert omitted[d] == {m: value, -m: value}
        assert not omitted[d + 1]

        gap = parity(omitted)
        odd = m if m % 2 else m + 1
        first = (base - 1) * odd + 2
        assert not any(gap[:first])
        assert gap[first] == 4 * factorial(first) * leading(base, odd, m)
        assert gap[first + 1] == 0

    if base == 3:
        gap = parity(pressure)
        assert [Fraction(gap[d], factorial(d)) for d in range(4, 11, 2)] == [
            Fraction(2, 3),
            Fraction(-5, 6),
            Fraction(179, 180),
            Fraction(-6017, 3780),
        ]
    print(f"base {base}, frequencies and cutoffs 1 to {modes}, degree {degree}: OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    for s in range(3, 8):
        check(s, 7)
