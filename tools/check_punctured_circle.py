"""Finite checks of the one-jump conditioning in preprint 224's addendum.

Exact branch probabilities are used. No finite simulation of an infinite
Radon measure or the small-intensity limit is claimed.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def branch(b, point):
    return int(b * (point % 1))


def translated_fibers():
    translations = laws = 0
    for b in range(2, 12):
        for denominator in (3, 7, 11):
            # Y models the image of the one jump, supported away from zero.
            # Vary the conditional branch weights, allowing some zero weights.
            weights = {}
            for i in range(1, denominator):
                y = F(i, denominator)
                row = [(i + 2*j + 1)**2 if (i + j) % 3 else 0 for j in range(b)]
                total = sum(row)
                weights[y] = tuple(F(w, total) for w in row)
            outside = [F(0), F(1, b), F(-1, 2*b), F(3, 7), F(4*b - 1, 4*b)]
            # Include a shift forcing the total image to be zero.
            outside.append(-F(1, b * denominator))
            conditional = defaultdict(Counter)
            for y, w in product(weights, outside):
                permutation = []
                for j, probability in enumerate(weights[y]):
                    z = (y + j) / b
                    total = (z + w) % 1
                    image = b * total % 1
                    check((image - b * w) % 1 == y, "one image recovered")
                    new_label = branch(b, total)
                    permutation.append(new_label)
                    conditional[image, w][new_label] += probability
                    translations += 1
                check(sorted(permutation) == list(range(b)), "fiber permutation")
            for (image, w), row in conditional.items():
                y = (image - b * w) % 1
                normalizer = sum(row.values())
                actual = sorted(row.get(j, F(0)) / normalizer for j in range(b))
                check(actual == sorted(weights[y]), "conditional branch law")
                laws += 1
    print("translated branch labels", translations)
    print("conditional probability vectors", laws)


def finite_digits():
    # Check the coding identity used in the probability input even at endpoints.
    checks = 0
    for b in range(2, 9):
        for n in range(1, 6):
            points = {F(i, 41) for i in range(41)}
            points.update(F(i, b**n) for i in range(min(80, b**n)))
            for y in points:
                word = 0
                for j in range(n):
                    word = b * word + branch(b, b**j * y)
                check(word == int(y * b**n), "base-b half-open cells")
                checks += 1
    print("digit and endpoint cases", checks)


if __name__ == "__main__":
    translated_fibers()
    finite_digits()
