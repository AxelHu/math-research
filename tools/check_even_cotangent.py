#!/usr/bin/env python3
"""The eight-line sign obstruction and seven-line minor in preprint 204.

The path calculation uses rational coordinates. For seven lines
use y = i*x + i**2 and calculate modulo seven. The equations are necessary over characteristic zero, specialize
with invertible denominators and give a minor of determinant one.
"""

from fractions import Fraction
from itertools import combinations
from math import prod


P = 7
EDGES = tuple(combinations(range(7), 2))
COLUMNS = (*range(46), 48, 51)
SWAPS = ((0, 0), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5))
# Six fixed edges, line, new node candidates, candidate to solve for.
# The fifth relation uses the previous four and is retained as a row.
STEPS = (
    ((7, 9, 15, 18, 19, 20), 6, (1, 2, 3), 2),
    ((7, 14, 15, 18, 19, 20), 5, (1, 2, 3), 2),
    ((2, 4, 15, 18, 19, 20), 6, (0, 2, 3), 2),
    ((2, 14, 15, 18, 19, 20), 5, (0, 2, 3), 2),
    ((13, 14, 15, 18, 19, 20), 3, (0, 1, 2, 5, 6), None),
)


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def edge(i, j):
    require(i != j, "loop")
    return (min(i, j), max(i, j))


def neighbors(selected, i):
    return {a + b - i for a, b in selected if i in (a, b)}


def admissible(omitted):
    degree = [0] * 8
    for i, k in omitted:
        degree[i] += 1
        degree[k] += 1
    return min(degree) >= 2 and all(max(degree[i], degree[k]) > 2 for i, k in omitted)


def abscissa(i, k):
    def intercept(a):
        return 11 if a == 2 else a*a

    return Fraction(intercept(k) - intercept(i), i - k)


def walk(path):
    """Each graph here gives omitted nodes on eight lines."""
    omitted = {(0, 1), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7)}
    omitted.update((0, i) for i in range(3, 8))
    factors = []
    ratio = Fraction(1)
    for i, j, k in path:
        adjacent = neighbors(omitted, i)
        require(len(adjacent) == 2 and k in adjacent and j not in adjacent, "move")
        other, = adjacent - {k}
        omitted.add(edge(i, j))
        require(not admissible(omitted - {edge(i, other)}), "alternative survives")
        omitted.remove(edge(i, k))
        require(admissible(omitted), "forbidden graph")
        old = abscissa(i, j)
        new = abscissa(i, k)
        root = abscissa(i, other)
        factors.append((new - root) / (old - root))
        ratio *= factors[-1]
        for b in set(range(8)) - {i, j, k, other}:
            fixed = abscissa(i, b)
            ratio *= ((new - fixed) / (old - fixed))**2
    return omitted, factors, ratio


def check_eight():
    for i in range(8):
        coords = {abscissa(i, k) for k in range(8) if k != i}
        require(len(coords) == 7, "coincident nodes")
    path_a = [(3, 6, 0), (4, 6, 0), (5, 3, 0), (7, 3, 0), (0, 5, 6)]
    path_b = [(3, 5, 0), (4, 5, 0), (6, 3, 0), (7, 3, 0), (4, 6, 5)]
    graph_a, signs_a, ratio_a = walk(path_a)
    graph_b, signs_b, ratio_b = walk(path_b)
    require(graph_a == graph_b, "different endpoints")
    require(ratio_a < 0 < ratio_b and ratio_a / ratio_b == Fraction(-10, 11), "ratios")
    print("First factors on path A", *(str(x) for x in signs_a))
    print("First factors on path B", *(str(x) for x in signs_b))
    print(f"Eight lines, same endpoint, quotient of path products {ratio_a / ratio_b}")


def node(i, j):
    return -(i + j), -i * j


def saturated_value(selected):
    """Return the linear form in the 63 coefficients of the restrictions."""
    require(len(selected) == 7, "wrong number of selected nodes")
    adjacent = [neighbors(selected, i) for i in range(7)]
    if any(len(group) > 3 for group in adjacent):
        return [0] * 63
    full = [i for i, group in enumerate(adjacent) if len(group) == 3]
    pairs = [(i, j) for i, j in combinations(full, 2) if (i, j) not in selected]
    require(len(pairs) == 1, "missing or ambiguous two-line restriction")
    i, j = pairs[0]
    other, = [e for e in selected if i not in e and j not in e]
    x, y = node(*other)
    scale = 1
    for line in (i, j):
        points = [node(line, k)[0] for k in adjacent[line]]
        scale *= prod((a - b)**2 for a, b in combinations(points, 2))
        scale *= prod(a - node(i, j)[0] for a in points)
        scale *= (y - line * x - line**2)**2
    require(scale % P != 0, "vanishing restriction factor")
    start = 3 * EDGES.index((i, j))
    result = [0] * 63
    result[start:start + 3] = [scale * c % P for c in (x, y, 1)]
    return result


def relation(permutation):
    solved = {}
    for ids, line, candidates, target in STEPS:
        fixed = frozenset(edge(permutation[a], permutation[b])
                          for a, b in (EDGES[r] for r in ids))
        i = permutation[line]
        old = neighbors(fixed, i)
        free = [permutation[k] for k in candidates]
        require(len(free) + 2 * len(old) == 7, "wrong interpolation length")
        require(i not in free and not old.intersection(free), "invalid candidates")
        row = [0] * 63
        unknown = None
        for j in free:
            # On line i, x_ij - x_ik = k - j.
            denominator = prod((k - j)**2 for k in old)
            denominator *= prod(k - j for k in free if j != k)
            coefficient = pow(denominator, -1, P)
            selected = fixed | {edge(i, j)}
            if target is not None and j == permutation[target]:
                unknown = selected
                multiplier = -denominator
                continue
            value = solved.get(selected)
            if value is None:
                value = saturated_value(selected)
            row = [(a + coefficient * b) % P for a, b in zip(row, value)]
        if target is None:
            return [row[k] for k in COLUMNS]
        require(unknown is not None and unknown not in solved, "bad elimination")
        solved[unknown] = [multiplier * v % P for v in row]
    raise ArithmeticError("missing relation")


def minor():
    result = []
    for i, j in SWAPS:
        labels = list(range(7))
        labels[i], labels[j] = labels[j], labels[i]
        count = 3 if (i, j) in ((1, 3), (1, 5)) else 7
        for shift in range(count):
            permutation = [(v + shift) % 7 for v in labels]
            result.append(relation(permutation))
    return result


def determinant(rows):
    require(len(rows) == 48 and all(len(row) == 48 for row in rows), "shape")
    value = 1
    for j in range(48):
        pivot = next((i for i in range(j, 48) if rows[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            value = -value
        value = value * rows[j][j] % P
        inv = pow(rows[j][j], -1, P)
        for i in range(j + 1, 48):
            c = rows[i][j] * inv % P
            rows[i] = [(x - c*y) % P for x, y in zip(rows[i], rows[j])]
    return value


def main():
    check_eight()
    value = determinant(minor())
    require(value == 1, "unexpected determinant")
    print(f"Seven lines, 48 by 48 minor, determinant {value} modulo {P}")


if __name__ == "__main__":
    main()
