"""Independent exact finite-tree checks for the correlated example."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod


# Work in units of log(2). An entire family uses the same displacement.
OUTCOMES = ((-1, 2, Q(1, 8)), (1, 2, Q(1, 2)), (0, 0, Q(3, 8)))


def check(condition, details):
    if not condition:
        raise ArithmeticError(details)


def direct(height, slope):
    """Enumerate labels at all internal vertices, including unused ones."""
    vertices = 2**height - 1
    total = Q(0)
    for labels in product(OUTCOMES, repeat=vertices):
        frontier = [(0, 0)]
        for level in range(1, height + 1):
            next_frontier = []
            for address, old in frontier:
                step, count, _ = labels[address]
                position = old + step
                if position <= slope * level:
                    for child in range(count):
                        next_frontier.append((2 * address + 1 + child, position))
            frontier = next_frontier
        if frontier:
            total += prod(label[2] for label in labels)
    return total


@lru_cache(maxsize=None)
def recursive(height, slope, offset):
    if offset > 0:
        return Q(0)
    if height == 0:
        return Q(1)
    left = recursive(height - 1, slope, offset - 1 - slope)
    right = recursive(height - 1, slope, offset + 1 - slope)
    return Q(1, 8) * (1 - (1 - left)**2) + Q(1, 2) * (1 - (1 - right)**2)


def main():
    tilted = [(step, count * mass * Q(2)**(-step))
              for step, count, mass in OUTCOMES]
    moments = [sum(mass * step**order for step, mass in tilted)
               for order in range(3)]
    check(moments == [1, 0, 1], moments)
    print("Tilted moments in units of log(2) =", *moments)
    slopes = [Q(0), Q(1, 4), Q(1, 3), Q(1, 2), Q(2, 3), Q(1)]
    count = 0
    for slope in slopes:
        probabilities = []
        for height in range(4):
            exact = direct(height, slope)
            check(exact == recursive(height, slope, Q(0)), (height, slope, exact))
            probabilities.append(exact)
            count += 3**(2**height - 1)
        check(probabilities == sorted(probabilities, reverse=True), slope)
        print(f"slope/log(2) = {str(slope):>3}  P_0 through P_3 =", *probabilities)
    check(recursive(1, Q(1), Q(0)) == Q(5, 8), "equality at the boundary")
    check(recursive(1, Q(0), Q(0)) == Q(1, 8), "shared sibling displacement")
    print(f"EXACT_CHECK_PASS {count} labelled trees across 24 horizon/slope pairs")


if __name__ == "__main__":
    main()
