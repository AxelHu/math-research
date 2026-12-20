"""Finite checks for the grid and the first obstruction in Section 8.

Run with Python 3.10 or later. Uses only integer comparisons.
"""

from functools import cache
from itertools import combinations, product
from math import prod


def coordinate_le(x, y):
    return all(u <= v for u, v in zip(x, y))


def grid(shape):
    return list(product(*(range(n + 1) for n in shape)))


def longest(shape):
    """Longest increasing list with coordinate order at distance >= 2."""
    points = grid(shape)
    n = len(points)
    index = {x: i for i, x in enumerate(points)}
    allowed = [[i for i, y in enumerate(points) if coordinate_le(x, y)]
               for x in points]

    @cache
    def tail(earlier_max, last):
        merged = tuple(max(a, b) for a, b in
                       zip(points[earlier_max], points[last]))
        merged_index = index[merged]
        best = 0
        for i in allowed[earlier_max]:
            if i > last:
                best = max(best, 1 + tail(merged_index, i))
        return best

    # Every previous entry except the last must be dominated.
    answer = max(1 + tail(0, i) for i in range(n))
    tail.cache_clear()
    return answer


def compositions(n):
    if n == 0:
        yield ()
    for i in range(1, n + 1):
        for rest in compositions(n - i):
            yield (i,) + rest


def check_grids():
    cases = 0
    for total in range(1, 11):
        for shape in compositions(total):
            if prod(n + 1 for n in shape) > 128:
                continue
            actual = longest(shape)
            predicted = total + 1 + min(total // 2, total - max(shape))
            assert actual == predicted, (shape, actual, predicted)
            cases += 1
    print("Ordered shapes checked:", cases)


def transitive(edges, n):
    return all((a, b) not in edges or (b, c) not in edges or (a, c) in edges
               for a, b, c in combinations(range(n), 3))


def fits(order, kept, n, labels):
    def search(prefix):
        j = len(prefix)
        if j == n:
            return True
        for v in labels:
            if all((i, j) not in order or
                   (coordinate_le(prefix[i], v) if (i, j) in kept
                    else prefix[i] < v) for i in range(j)):
                if search(prefix + (v,)):
                    return True
        return False

    return search(())


def lost_steps(order, kept, n):
    length = [0] * n
    for j in range(n):
        for i in range(j):
            if (i, j) in order:
                length[j] = max(length[j], length[i] + ((i, j) not in kept))
    return max(length)


def check_small_orders():
    labels = grid((1, 1))
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        cases = failed = 0
        for data in product(range(3), repeat=len(pairs)):
            order = {e for e, c in zip(pairs, data) if c > 0}
            kept = {e for e, c in zip(pairs, data) if c == 2}
            if not transitive(order, n) or not transitive(kept, n):
                continue
            if lost_steps(order, kept, n) >= len(labels):
                continue
            cases += 1
            if not fits(order, kept, n, labels):
                failed += 1
        print("n, eligible pairs, obstructions:", n, cases, failed)
        assert (failed > 0) == (n == 5)
    order = set(combinations(range(5), 2))
    kept = {(1, 2), (1, 3)}
    assert lost_steps(order, kept, 5) == 3
    assert not fits(order, kept, 5, labels)


if __name__ == "__main__":
    check_grids()
    check_small_orders()
    print("All checks passed.")
