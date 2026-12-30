"""Reconstruct the exceptional order-three tables from split.cpp.
Check every ordering and affine image, using modular arithmetic only.
"""

from collections import Counter
from itertools import permutations
from pathlib import Path


def product(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return tuple(out)


def polynomial(zeros, leading, p):
    result = (leading,)
    for z in zeros:
        result = product(result, (-z, 1), p)
    return result


def scale(a, v, p):
    return tuple((a * x) % p for x in v)


def pencil(p, groups):
    u, v, w = [polynomial(g, 1, p) for g in groups]
    j = next(i for i in range(len(u)) if u[i] != w[i])
    k = (v[j] - u[j]) * pow(w[j] - u[j], -1, p) % p
    coefficients = ((k - 1) % p, 1, (-k) % p)
    assert all(coefficients)
    for column in zip(u, v, w):
        assert sum(c * x for c, x in zip(coefficients, column)) % p == 0
    return coefficients


def difference(x, y, line, p):
    """Sum of imaginary parts of i**(signed hit count) over ratios and cosets."""
    total = 0
    for ratio in range(1, p):
        counts = Counter()
        for i in range(3):
            for sign, j in [(1, i), (-1, (i + 1) % 3)]:
                top = x[i][-1] + ratio * y[j][-1]
                coset = tuple(
                    (a + ratio * b - top * c) % p for a, b, c in zip(x[i], y[j], line)
                )
                counts[coset] += sign
        total += sum([0, 1, 0, -1][n % 4] for n in counts.values())
    return total


def tally(p, rows):
    degree = (p + 1) // 3
    nonsquare = next(t for t in range(2, p) if pow(t, (p - 1) // 2, p) == p - 1)
    line = (1,)
    for _ in range(degree // 2):
        line = product(line, (-nonsquare, 0, 1), p)
    zero = (0,) * (degree + 1)
    counts = Counter()
    for row in rows:
        m = degree - 1
        assert sorted(row) == list(range(2, p))
        groups = [row[j * m : (j + 1) * m] for j in range(3)]
        coefficients = pencil(p, groups)
        for a in range(p):
            for step in range(1, p):
                b = (a + step) % p
                roots = [
                    polynomial(((z * step + a) % p for z in group), c, p)
                    for group, c in zip(groups, coefficients)
                ]
                for r0, r1, r2 in permutations(roots):
                    x = (
                        zero,
                        scale(-1, product((-a, 1), r0, p), p),
                        product((-a, 1), r2, p),
                    )
                    y = (
                        zero,
                        scale(-1, product((-b, 1), r1, p), p),
                        product((-b, 1), r0, p),
                    )
                    delta = (
                        sum(
                            (x[i][1] + y[i][1]) ** 2
                            - (x[i][1] + y[(i + 1) % 3][1]) ** 2
                            for i in range(3)
                        )
                        % p
                    )
                    assert delta
                    counts[difference(x, y, line, p)] += 1
    assert sum(counts.values()) == len(rows) * 6 * p * (p - 1)
    return counts


if __name__ == "__main__":
    expected = {
        5: (1, {2, 4}),
        11: (4, {2}),
        17: (1, set()),
        23: (1, set()),
        29: (0, set()),
    }
    data = {p: [] for p in expected}
    for line in (
        Path(__file__)
        .with_name("normalized.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ):
        p, *row = map(int, line.split())
        assert row not in data[p]
        data[p].append(row)
    for p, (number, nonzero) in expected.items():
        assert len(data[p]) == number
        counts = tally(p, data[p])
        assert {abs(j) for j in counts if j} == nonzero
        print(
            "prime",
            p,
            "pencils",
            number,
            "signed sine sum and frequency",
            sorted(counts.items()),
            flush=True,
        )
