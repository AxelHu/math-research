#!/usr/bin/env python3
"""Verify the characteristic-two identity by relabelling finite directed graphs.

A monomial is a product of six matrix entries, indexed on six vertices.
We identify endpoints of equalities. A strict comparison is stored from
its smaller to its larger endpoint, independent of the original orientation.
Canonicalization uses at most 3! permutations of the three vertex pairs.
It does not use identities for traces or the two types of walks.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path

ABC = "abcABC"
CYCLIC = tuple(str.maketrans(ABC, letters) for letters in ("abcABC", "bcaBCA", "cabCAB"))
COMPARISONS = "<=>"
NEXT = {"T": (1, 2, 0, 4, 5, 3), "H": (1, 2, 3, 4, 5, 0)}


def normal_graph(kind, word, comparisons):
    # A key specifies the entire summation including its matrix factors.
    forms = []
    for order in permutations(range(3)):
        renamed = [None] * 6
        strict = []
        for label, pos in enumerate(order):
            comp = comparisons[pos]
            low = 2 * label
            high = low if comp == "=" else low + 1
            strict.append(high != low)
            if comp == ">":
                low, high = high, low
            renamed[pos], renamed[pos + 3] = low, high
        factors = tuple(sorted((letter, renamed[i], renamed[j])
                               for i, (letter, j) in enumerate(zip(word, NEXT[kind]))))
        forms.append((tuple(strict), factors))
    return min(forms)


def equation_words(word):
    # Sum over the vertex between the first two edges.
    first, second = word[:2]
    assert first == "a" and second in ("b", "B")
    prefixes = ("ab", "ba") if second == "b" else ("aB", "Ba", "Ab", "bA")
    return tuple(prefix + word[2:] for prefix in prefixes)


def verify(path):
    counts = Counter()
    rules = 0
    for line in path.read_text(encoding="ascii").splitlines():
        word, *actions = line.split()
        assert len(word) == 6 and all(letter in ABC for letter in word)
        for kind, left, right in actions:
            assert left in COMPARISONS and right in COMPARISONS
            rules += 1
            for rename in CYCLIC:
                for term in equation_words(word):
                    for middle in COMPARISONS:
                        key = normal_graph(kind, term.translate(rename),
                                           left + middle + right)
                        counts[key] += 1
    residual = {key for key, number in counts.items() if number % 2}
    target = Counter()
    for a, b, c in permutations("abc"):
        word = (a + b + c.upper()) * 2
        target[normal_graph("T", word, "=<=")] += 1
    assert len(target) == 6
    assert residual == {key for key, number in target.items() if number % 2}
    print(f"{rules} rules x 3 cyclic relabellings, {sum(counts.values())} summands")
    print(f"{len(counts)} graph keys, {len(residual)} with odd multiplicity")
    print("Verified the six ordered carry terms.")


if __name__ == "__main__":
    verify(Path(__file__).with_name("six-edges.txt"))
