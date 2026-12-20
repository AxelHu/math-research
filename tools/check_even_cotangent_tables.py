#!/usr/bin/env python3
"""Reconstruct the four data tables of EvenCotangentTop/SevenData.lean.

Run after check_even_cotangent.py has been installed beside this script.
No external package, build artifact, or Lean executable is needed.
"""
from pathlib import Path
import re

from check_even_cotangent import minor, require

P = 7
N = 48
RADIX = 10000
SOURCE = Path(__file__).resolve().parents[1] / "formal/EvenCotangentTop/SevenData.lean"


def identity():
    return [[int(i == j) for j in range(N)] for i in range(N)]


def add_multiple(row, other, factor):
    return [(x + factor * y) % P for x, y in zip(row, other)]


def product(first, second):
    columns = list(zip(*second))
    return [[sum(x * y for x, y in zip(row, col)) % P for col in columns]
            for row in first]


def factorize(matrix):
    """Produce pre * matrix = lower * upper, without swapping rows."""
    upper = [row[:] for row in matrix]
    pre, lower = identity(), identity()
    for j in range(N):
        if upper[j][j] == 0:
            k = next(i for i in range(j + 1, N) if upper[i][j])
            upper[j] = add_multiple(upper[j], upper[k], 1)
            pre[j][k] = 1
            # Earlier pivots have already removed the first j entries.
            # Add back the corresponding coefficients in the lower factor.
            for i in range(j):
                lower[j][i] = (lower[j][i] + lower[k][i]) % P
        inverse = pow(upper[j][j], -1, P)
        for i in range(j + 1, N):
            multiplier = upper[i][j] * inverse % P
            lower[i][j] = multiplier
            upper[i] = add_multiple(upper[i], upper[j], -multiplier)
    require(product(pre, matrix) == product(lower, upper), "factorization mismatch")
    return pre, lower, upper


def check_table(source, name, rows):
    body = source.split(f"def {name} : Rows", 1)[1].split("| _ =>", 1)[0]
    entries = re.findall(r"^\s*\| (\d+) => (\d+)$", body, re.MULTILINE)
    expected = []
    for i, row in enumerate(rows):
        require(len(row) == N and all(0 <= x < P for x in row), "invalid row")
        packed = sum(v * RADIX**j for j, v in enumerate(row))
        expected.append((str(i), str(packed)))
    require(len(entries) == N and entries == expected, f"bad table {name}")


def main():
    matrix = minor()
    data = (matrix, *factorize(matrix))
    source = SOURCE.read_text(encoding="utf-8")
    for name, rows in zip(("minorRows", "preRows", "lowerRows", "upperRows"), data):
        check_table(source, name, rows)
    print("Verified all four tables, 192 packed rows, 9216 entries")


if __name__ == "__main__":
    main()
