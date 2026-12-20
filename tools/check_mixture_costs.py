#!/usr/bin/env python3
"""Exact checks for the assignment formula and the three directions at order two."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def squared_norm(load):
    return sum(value * value for value in load)


def best_assignment(rows):
    """Row entries are the masses times the square roots of the tests."""
    choices = [[i for i, entry in enumerate(row) if entry] for row in rows]
    best = -1
    best_load = None
    for assignment in product(*choices):
        load = [0] * len(rows[0])
        for row, index in zip(rows, assignment):
            load[index] += row[index]
        value = squared_norm(load)
        if value > best:
            best = value
            best_load = load
    return best, best_load


def support(rows, direction):
    return sum(max(x * y for x, y in zip(row, direction)) for row in rows)


def check_duality(rows):
    best, load = best_assignment(rows)
    require(support(rows, load) == best, "the maximizing load must expose its own assignment")
    for direction in product(range(4), repeat=len(load)):
        value = support(rows, direction)
        require(value * value <= best * squared_norm(direction), "directional upper bound")
    return best


def root_bounds(value):
    """Outward rational enclosure from a single integer square root."""
    scale = 1 << 80
    low = isqrt((value.numerator * scale * scale) // value.denominator)
    require(low * low <= value * scale * scale < (low + 1) ** 2, "root enclosure")
    return Fraction(low, scale), Fraction(low + 1, scale)


def upper_root(value):
    return root_bounds(Fraction(value))[1]


def check_directions():
    times = [Fraction(i, 4) for i in (1, 2, 3)]
    directions = [(upper_root(t), upper_root(1 - t)) for t in times]
    max_sum = Fraction(119, 60)
    for first, second in combinations(directions, 2):
        vector = [x + y for x, y in zip(first, second)]
        require(squared_norm(vector) < max_sum**2, "pair of exposed directions")

    count = 0
    for left, right in product(range(1, 5), repeat=2):
        for a, b, both in product(range(4), range(4), range(1, 4)):
            rows = [(a * left, 0), (0, b * right), (both * left, both * right)]
            rows = [row for row in rows if any(row)]
            best, _ = best_assignment(rows)
            loads = [((a + both) * left, b * right), (a * left, (b + both) * right)]
            require(max(map(squared_norm, loads)) == best, "two overlap choices")
            bounds = []
            for direction in directions:
                exposed = max(sum(x*y for x, y in zip(direction, load)) for load in loads)
                require(exposed == support(rows, direction), "winners give the support value")
                bounds.append(exposed**2 / best)
            require(min(bounds) <= Fraction(119, 120)**2, "three-direction deficit")
            count += 1
    print("PASS rational lower bound 1/120 and", count, "indicator examples")


def main():
    models = (
        [(3, 4), (0, 6), (5, 12), (8, 0)],
        [(2, 3, 6), (0, 4, 3), (6, 2, 3), (3, 4, 0)],
        [(1, 1, 1, 1), (0, 3, 4, 0), (4, 0, 0, 3), (2, 6, 3, 0)],
    )
    for rows in models:
        best = check_duality(rows)
        # With equal probabilities and equal weights the row norms are integral.
        lengths = [isqrt(squared_norm(row)) for row in rows]
        require(all(r*r == squared_norm(row) for r, row in zip(lengths, rows)), "row norm")
        ratio = Fraction(sum(lengths)**2, len(rows[0]) * best)
        print("PASS orders and dual directions for", len(rows[0]), "labels, N/D =", ratio)
    check_directions()


if __name__ == "__main__":
    main()
