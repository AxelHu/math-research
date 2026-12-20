#!/usr/bin/env python3
"""Exhaustive finite checks for the sparse reset bound. Standard library only."""

from collections import Counter
from itertools import product
from math import comb

SYMBOLS = (0, 1, 4, 6)
LABEL = {0: 0, 1: 0, 4: 1, 6: 1}
TOLERANCE = 2
LENGTH = 8
ALPHABET = tuple(sorted(set(LABEL.values())))
EMPTY = -1


def encode(sample, lag):
    """Emit a label exactly when a chain resets, including at equality."""
    code = []
    carry = [0] * len(sample)
    jumps = 0
    equality = 0
    for i, value in enumerate(sample):
        if i >= lag:
            jump = abs(value - sample[i - lag])
            jumps += jump
            path = carry[i - lag] + jump
            equality += path == TOLERANCE
            if path < TOLERANCE:
                code.append(EMPTY)
                carry[i] = path
                continue
        code.append(LABEL[value])
    used = len(code) - code.count(EMPTY)
    assert TOLERANCE * used <= TOLERANCE * min(len(code), lag) + jumps
    return tuple(code), carry, equality


def check_chains(lag):
    # The extremal values of x_i - carry_i and x_i + carry_i in a class
    # test the two-sided additive estimate simultaneously for every pair.
    classes = {}
    equality = 0
    for sample in product(SYMBOLS, repeat=LENGTH):
        code, carry, hits = encode(sample, lag)
        equality += hits
        if code not in classes:
            classes[code] = ([-100] * LENGTH, [100] * LENGTH)
        upper, lower = classes[code]
        for i, value in enumerate(sample):
            length = carry[i]
            assert 0 <= length < TOLERANCE
            upper[i] = max(upper[i], value - length)
            lower[i] = min(lower[i], value + length)
            assert upper[i] - lower[i] <= TOLERANCE
    if lag < LENGTH:
        assert equality > 0
    print("lag", lag, "distinct words", len(classes), "ties", equality)
    return len(SYMBOLS) ** LENGTH


def check_weights():
    # Weight r^{-s} for s nonempty entries, scaled throughout by r^n.
    words = 0
    for n in range(LENGTH + 1):
        counts = Counter(n - w.count(EMPTY)
                         for w in product((EMPTY,) + ALPHABET, repeat=n))
        size = len(ALPHABET)
        assert all(counts[s] == comb(n, s) * size ** s for s in range(n + 1))
        for r in (2, 3, 7, 11):
            scale = (r + size) ** n
            assert sum(m * r ** (n - s) for s, m in counts.items()) == scale
            cumulative = 0
            for s in range(n + 1):
                cumulative += counts[s]
                assert cumulative * r ** (n - s) <= scale
        words += sum(counts.values())
    return words


def main():
    assert all(abs(x - y) <= TOLERANCE for x in SYMBOLS for y in SYMBOLS
               if LABEL[x] == LABEL[y])
    count = sum(check_chains(lag) for lag in (1, 2, 3, 5, LENGTH + 1))
    print("chains", count, "weighted words", check_weights())
    print("PASS budgets, pairwise coding errors, exact weighted counts")


if __name__ == "__main__":
    main()
