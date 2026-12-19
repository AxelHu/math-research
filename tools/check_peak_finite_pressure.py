"""Independent short-time pressure coefficients using integer balanced sums.

No fitted floats or numerical transfer eigenvectors enter the coefficients.
An array stores n! times the coefficient of t^n. The integration constraint
is imposed one digit at a time by the integer carry j, leaving zero carry.
"""

from fractions import Fraction as Q
from math import comb, factorial
import csv
from pathlib import Path


def convolution(x, y):
    return [
        sum(comb(n, k) * x[k] * y[n - k] for k in range(n + 1)) for n in range(len(x))
    ]


def logseries(z):
    assert z[0] == 1
    out = [0]
    for n in range(1, len(z)):
        out.append(
            z[n] - sum(comb(n - 1, j - 1) * out[j] * z[n - j] for j in range(1, n))
        )
    return out


def coeff(k, order):
    return [
        comb(n, (n - k) // 2) if abs(k) <= n and (n - k) % 2 == 0 else 0
        for n in range(order + 1)
    ]


def local_pressure(s, eps, d):
    K = d // s
    carry = {0: [1] + [0] * d}
    times = []
    for N in range(1, 11):
        nxt = {}
        for j in range(-K, K + 1):
            block = [0] * (d + 1)
            for k, a in carry.items():
                shift = s * j - k
                if abs(shift) > d:
                    continue
                c = convolution(a, coeff(shift, d))
                for q, v in enumerate(c):
                    block[q] += v
            if eps == -1 and j % 2:
                block = [-v for v in block]
            nxt[j] = block
        carry = nxt
        times.append(logseries(carry[0]))
    differences = [[b - a for a, b in zip(x, y)] for x, y in zip(times, times[1:])]
    assert differences[-1] == differences[-2] == differences[-3]
    return differences[-1]


def ratio(x, y):
    assert y[0] == 1
    z = []
    for i, v in enumerate(x):
        z.append(v - sum(comb(i, k) * y[k] * z[i - k] for k in range(1, i + 1)))
    return z


def check(s):
    d = 3 * s + 2
    difference = [
        a - b for a, b in zip(local_pressure(s, 1, d), local_pressure(s, -1, d))
    ]
    pressure = [Q(c, factorial(j)) for j, c in enumerate(difference)]
    main = ratio(
        convolution(coeff(1, d), coeff(s, d)), convolution(coeff(0, d), coeff(0, d))
    )
    corrections = [
        Q(c - 4 * base, factorial(k))
        for k, (c, base) in enumerate(zip(difference, main))
    ]
    first = next(k for k, c in enumerate(corrections) if c)
    constant = 4 * (
        Q(1, factorial(s) * factorial(s - 1) ** 2)
        + Q(1, factorial(s - 2) * factorial(2 * s))
    )
    assert first == 3 * s - 1 and corrections[first] == constant, (
        s,
        first,
        corrections[first],
        constant,
    )
    expected = [
        Q(1),
        Q(1, s + 1) - Q(3, 2),
        Q(19, 12)
        - Q(3, 2 * (s + 1))
        + Q(1, 2 * (s + 1) * (s + 2))
        + (Q(31, 120) if s == 3 else Q(0)),
    ]
    actual = [pressure[degree] / Q(4, factorial(s)) for degree in (s + 1, s + 3, s + 5)]
    assert actual == expected, (s, actual, expected)
    assert all(not v for k, v in enumerate(pressure) if (k - s - 1) % 2 != 0)
    return dict(
        base=s,
        max_degree=d,
        first_extra_degree=first,
        extra_exact=str(corrections[first]),
        normalized_t2=str(actual[1]),
        normalized_t4=str(actual[2]),
        normalized_t6=str(pressure[s + 7] / Q(4, factorial(s))),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    results = [check(s) for s in range(3, 16)]
    with Path("pressure-exact.tsv").open("w", newline="") as f:
        w = csv.DictWriter(f, list(results[0]), delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(results)
    for r in results:
        print(*r.values())
