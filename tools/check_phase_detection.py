#!/usr/bin/env python3
"""Reproduce Example 6.1 by enumerating input tables, with exact integer counts.

A histogram indexed by the exponent gives a representative in Z[z]/(z^5-1).
Eliminating z^4 via 1+z+...+z^4=0 checks the two moments without rounding.
"""

from collections import Counter
from itertools import product


P = 5
POINTS = range(P)
IDENTITY = (0, 1, 2)


def evaluate(row):
    a, b, c = row
    return tuple((a + b * t + c * t * t) % P for t in POINTS)


def phase(row):
    return row[1] ** 2 % P


def wirings():
    x = evaluate((1, 1, 3))
    y = evaluate((1, -1, 3))
    z = evaluate((1, 0, -1))
    t = evaluate((1, 0, 1))
    first = [IDENTITY]
    for j in range(1, P):
        assert (x[j] == 0) != (y[j] == 0)
        assert (z[j] == 0) != (t[j] == 0)
        # Output 0 reads the nonzero entry from rows z,t.
        src = 1 if z[j] else 2
        # Input 0 supplies the nonzero entry for rows x,y.
        dst = 1 if x[j] else 2
        perm = [src, None, None]
        perm[dst] = 0
        perm[3 - dst] = 3 - src
        first.append(tuple(perm))
    second = list(first)
    second[0] = (0, 2, 1)
    return first, second


def enumerate_solutions(first, second):
    words = {evaluate(row): phase(row) for row in product(POINTS, repeat=3)}
    assert len(words) == P**3
    assert all(sorted(pi) == list(IDENTITY) for pi in first + second)
    assert second[1:] == first[1:]
    counts = Counter()
    refined = Counter()
    for inputs in product(words, repeat=3):
        output_phase = 0
        for i in IDENTITY:
            output = tuple(inputs[pi[i]][j] for j, pi in enumerate(first))
            if output not in words:
                break
            output_phase += words[output]
        else:
            defect = (sum(words[row] for row in inputs) - output_phase) % P
            counts[defect] += 1
            if all(inputs[first[0][i]][0] == inputs[second[0][i]][0] for i in IDENTITY):
                refined[defect] += 1
    return counts, refined


def coefficients(histogram, multiplier):
    result = [0] * P
    for exponent, count in histogram.items():
        result[exponent * multiplier % P] += count
    return tuple(a - result[-1] for a in result[:-1])


def verify():
    first, second = wirings()
    counts, refined = enumerate_solutions(first, second)
    denominator = P**9
    print("First permutations (zero-based)", first)
    print("Refined second permutations", second)
    print("Common denominator", denominator)
    for name, data in [("Original", counts), ("Refined", refined)]:
        print(name, "counts", [data[i] for i in POINTS])
        for multiplier in (0, 1, 2):
            print("  multiplier", multiplier, "coefficients", coefficients(data, multiplier))
    assert coefficients(counts, 0) == (3125, 0, 0, 0)
    assert coefficients(counts, 1) == coefficients(counts, 2) == (625, 0, 0, 0)
    assert coefficients(refined, 0) == (625, 0, 0, 0)
    # sqrt(5) = 1 + 2 z + 2 z^4 = -1 - 2 z^2 - 2 z^3 at z=exp(2 pi i/5).
    assert coefficients(refined, 1) == (125, 0, 250, 250)
    assert coefficients(refined, 2) == (-125, 0, -250, -250)
    print("Exact moment check passed.")


if __name__ == "__main__":
    verify()
