"""Finite checks for the arithmetic and low-entropy spectral arguments.

All groups are small finite orbits of doubling and tripling on the circle.
Only integer and rational arithmetic is used. Run with Python 3.10+.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def cycle(p, k):
    start = 1 % k
    values = [start]
    while values[-1] * p % k != start:
        check(len(values) < k, "not a unit")
        values.append(values[-1] * p % k)
    return values


@lru_cache(maxsize=None)
def orbit(k):
    return {i * j % k for i in cycle(2, k) for j in cycle(3, k)}


def basis(k):
    c = len(cycle(3, k))
    for u in range(1, k + 1):
        for b in range(c):
            if pow(2, u, k) * pow(3, b, k) % k == 1 % k:
                check(u * c == len(orbit(k)), "row index")
                return (u, b), (0, c)
    raise ArithmeticError("no basis")


def difference(row):
    i, j = row
    return 2**max(i, 0) * 3**max(j, 0) - 2**max(-i, 0) * 3**max(-j, 0)


def index_after(rows, index, row):
    # The index of a rank-two lattice is the gcd of the signed areas.
    i, j = row
    return gcd(index, *(i * y - j * x for x, y in rows))


def arithmetic():
    groups = defaultdict(list)
    lattice_checks = 0
    for k in range(5, 351):
        if gcd(k, 6) != 1:
            continue
        first, second = basis(k)
        c = gcd(difference(first), difference(second))
        check(c % k == 0 and gcd(c, 6) == 1, "saturation")
        for v in product(range(-9, 10), repeat=2):
            b = difference(v)
            check((b % k == 0) == (b % c == 0), "same congruence")
            lattice_checks += 1
        size = len(orbit(k))
        scale = 1 << (size.bit_length() - 1)
        groups[scale].append((k, c, first, second))

    families = 0
    for scale, entries in groups.items():
        for stride in (1, 2, 3):
            for offset in range(stride):
                batch = entries[offset::stride]
                if not batch:
                    continue
                rows = list(batch[0][2:])
                index = len(orbit(batch[0][0]))
                for _, _, first, second in batch[1:]:
                    for v in (first, second):
                        reduced = index_after(rows, index, v)
                        if reduced < index:
                            check(2 * reduced <= index, "index decrease")
                            rows.append(v)
                            index = reduced
                d = gcd(*(c for _, c, _, _ in batch))
                check(gcd(*map(difference, rows)) == d, "common denominator")
                check(len(rows) <= 2 + (2 * scale).bit_length() - 1, "row count")
                check(index <= min(len(orbit(k)) for k, *_ in batch), "sum of lattices")
                for _, _, first, second in batch:
                    for v in (first, second):
                        check(index_after(rows, index, v) == index, "span")
                        check(difference(v) % d == 0, "grid inclusion")
                families += 1

    single = 0
    for p in (2, 3, 6, 12):
        batches = defaultdict(list)
        for k in range(5, 175):
            if gcd(k, 6) == 1:
                r = len(cycle(p, k))
                batches[r.bit_length()].append(r)
        for orders in batches.values():
            check(gcd(*(p**r - 1 for r in orders)) == p**gcd(*orders) - 1,
                  "single-axis gcd")
            single += 1
    print("signed lattice comparisons", lattice_checks)
    print("common grids", families, "single-axis families", single)


def characters():
    checks = shifts = 0
    for k in range(1, 89):
        if gcd(k, 6) != 1:
            continue
        (u, b), (_, c) = basis(k)
        m = u * c
        representatives = list(product(range(u), range(c)))
        points = {2**s * 3**t % k for s, t in representatives}
        check(points == orbit(k), "fundamental rectangle")
        # Frequencies in the annihilator are stored as integer pairs over m.
        dual = {((i*c - b*j) % m, u*j % m) for i, j in representatives}
        check(len(dual) == m, "dual size")
        for x, y in dual:
            check((u * x + b * y) % m == 0 and c * y % m == 0, "dual equations")
            phases = Counter((s*x + t*y) % m for s, t in representatives)
            order = m // gcd(m, x, y)
            # For every nontrivial character this makes the sum of roots zero.
            check(phases == Counter({j * (m // order): m // order for j in range(order)}),
                  "uniform complete-orbit phases")
            checks += 1

        p2, p3 = len(cycle(2, k)), len(cycle(3, k))
        for n in {5, 11, 37, 2 * max(p2, p3) + 1}:
            distribution = Counter()
            for i in range(n):
                for j in range(n):
                    distribution[pow(2, i, k) * pow(3, j, k) % k] += 1
            twice_tv = sum(abs(F(distribution[x], n*n) - F(1, m)) for x in points)
            bound = 2 * F(n*n - (n - n % p2) * (n - n % p3), n*n)
            check(twice_tv <= bound, "common time shift")
            shifts += 1
    print("complete-orbit character sums", checks, "finite shifts", shifts)


def cells():
    measures = []
    for denominators in ((1, 5, 7), (5, 13), (7, 17, 25)):
        weights = Counter()
        for k in denominators:
            for v in orbit(k):
                weights[F(v, k)] += F(1, len(denominators) * len(orbit(k)))
        measures.append(weights)
    centers = 0
    for weights, bound in product(measures, (2, 3, 7, 12, 15, 24, 48, 64)):
        n = 16 * bound
        table = Counter()
        for x, mass in weights.items():
            table[(2**n * x) // 1] += mass
        covered = set()
        for digit, mass in table.items():
            if bound * mass < 1:
                continue
            z = next(x for x in weights if (2**n * x) // 1 == digit)
            for p in (2, 3):
                first = next((j for j in range(1, bound + 1)
                              if (2**n * (p**j * z % 1)) // 1 == digit), None)
                check(first is not None, "one-axis return")
                check((p**first - 1) % z.denominator == 0, "center denominator")
            for u in orbit(z.denominator):
                point = z * u % 1
                check(weights[point] * bound >= 1, "orbit mass")
                covered.add(point)
            centers += 1
        check(len(covered) <= bound, "joint count of centers")
    print("heavy cells and complete orbits", centers)


if __name__ == "__main__":
    arithmetic()
    characters()
    cells()
