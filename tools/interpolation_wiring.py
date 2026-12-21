"""Construct an actual seven-site test and decode only its final permutations.

The decoder verifies the feed-forward and terminal structure of this family.
It is not intended as an algorithm for arbitrary permutation moments.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import isqrt

from check_height import BLOCK, FLIP, POINTS, SITES, I, multiply, transition, weight

ANCHOR = 2
S_SITES = (2, 0, 3, 4, 5, 6)
T_SITES = tuple(FLIP[j] for j in S_SITES)


def digits(n, m, a, b):
    """A prescribed-length homogeneous expansion, including the carry."""
    x, y = sorted((abs(a), b), reverse=True)
    assert x > y > 0 and 0 <= n <= x**m
    remaining = n
    result = []
    for k in range(m, 0, -1):
        # Inversion takes place in the integer digit calculation only.
        residue = (-remaining * pow(y, -k, x)) % x
        remaining, check = divmod(remaining + residue * y**k, x)
        assert check == 0
        result.append(-residue)
    result.append(remaining)
    if b > abs(a):
        result.reverse()
    if a < 0:
        result[1::2] = [-v for v in result[1::2]]
    assert max(map(abs, result)) <= 1 + x * x
    assert sum(v * a**i * b ** (m - i) for i, v in enumerate(result)) == n
    return result


def first_permutation(sites, site, reverse):
    """Map each output index in the three-row test to its input index."""
    if site not in sites:
        return (0, 1, 2)
    h = sites.index(site)
    if h < 3:
        step = -h if reverse else h
        return tuple((i + step) % 3 for i in range(3))
    return tuple((h - i) % 3 for i in range(3))


class Wiring:
    """Rows zero and one are the free origin and seed."""

    def __init__(self):
        self.rows = [{}, {}]
        self.tests = []

    def row(self, inputs):
        assert len(inputs) == 4 and all(0 <= i < len(self.rows) for i in inputs.values())
        self.rows.append(inputs)
        return len(self.rows) - 1

    def add(self, x, y):
        if not x or not y:
            return x or y
        u = self.row({2: x, 1: 0, 3: 0, 4: 0})
        v = self.row({2: y, 0: 0, 3: 0, 4: 0})
        return self.row({0: u, 1: v, 3: 0, 4: 0})

    def negate(self, x):
        if not x:
            return 0
        u = self.row({2: x, 1: 0, 3: 0, 4: 0})
        v = self.row({2: 0, 0: u, 3: 0, 4: 0})
        return self.row({0: 0, 1: v, 3: 0, 4: 0})

    def repeated_sum(self, x, k):
        """Skip an empty run of k groups by binary doubling."""
        total = 0
        for bit in bin(k)[2:]:
            total = self.add(total, total)
            if bit == "1":
                total = self.add(total, x)
        return total

    def assemble(self, powers, coefficients):
        def positive_part(sign):
            groups = {}
            for power, digit in zip(powers, coefficients):
                key = sign * digit
                if key > 0:
                    groups[key] = self.add(groups.get(key, 0), power)
            total = running = 0
            keys = sorted(groups, reverse=True)
            for key, lower in zip(keys, keys[1:] + [0]):
                running = self.add(running, groups[key])
                total = self.add(total, self.repeated_sum(running, key - lower))
            return total

        return self.add(positive_part(1), self.negate(positive_part(-1)))

    def multiplier(self, start, blocks):
        history = []
        for block in range(blocks):
            for sites, delays in BLOCK:
                inputs = {}
                for site, d in zip(map(int, sites), delays):
                    if block % 2:
                        site = FLIP[site]
                    source = len(history) - d
                    if d == 0:
                        inputs[site] = 0
                    elif source < 0:
                        inputs[site] = start if (site, source) == (ANCHOR, -1) else 0
                    else:
                        inputs[site] = history[source]
                        assert site not in self.rows[history[source]]
                history.append(self.row(inputs))
        return history[-1]

    def permutations(self):
        """Encode all input equalities by one cycle per class per site."""

        def join(relative, i, j):
            # Each new index i is still a singleton at this site.
            assert relative[i] == i and i > j
            relative[i], relative[j] = relative[j], i

        size = len(self.rows) + 3 * len(self.tests)
        result = []
        for site in SITES:
            first = list(range(size))
            relative = list(range(size))

            for i, row in enumerate(self.rows):
                if site in row:
                    join(relative, i, row[site])
            for index, (sites, reverse, target) in enumerate(self.tests):
                start = len(self.rows) + 3 * index
                perm = first_permutation(sites, site, reverse)
                first[start : start + 3] = [start + j for j in perm]
                if site not in sites:
                    join(relative, start + 1, start)
                    join(relative, start + 2, start)
                if site == ANCHOR:
                    join(relative, start, 0)
                    join(relative, start + 1, target)
            result.append((first, [relative[i] for i in first]))
        return result


def construct(a, b, blocks):
    assert blocks > 0 and (a or b)
    matrix = I
    base = transition()
    for _ in range(blocks):
        matrix = multiply(matrix, base)
    g = matrix[2][2]
    height = max(abs(g.numerator), g.denominator)
    u = isqrt(max(abs(a), abs(b)))
    m = 0
    while height**m < 2 * u + 2:
        m += 1

    wiring = Wiring()
    powers = [1]
    for _ in range(m):
        powers.append(wiring.multiplier(powers[-1], blocks))
    for target, sites in [(a, S_SITES), (b, T_SITES)]:
        v, r = divmod(abs(target), u)
        numbers = (u + v, u - v, r + 1, r - 1)
        for i, n in enumerate(numbers):
            coefficients = digits(abs(n), m, g.numerator, g.denominator)
            row = wiring.assemble(powers, coefficients)
            reverse = (target < 0) != (i % 2 == 1)
            wiring.tests.append((sites, reverse, row))
    return wiring.permutations(), g, m


def class_labels(pair):
    """Recover the first index of each equality class from tau pi^{-1}."""
    first, second = pair
    order = len(first)
    assert sorted(first) == sorted(second) == list(range(order))
    relative = dict(zip(first, second))
    labels = [-1] * order
    for i in range(order):
        if labels[i] != -1:
            continue
        j = i
        while labels[j] == -1:
            labels[j] = i
            j = relative[j]
        assert j == i
    return labels


def decode(pairs):
    """Use only the permutations. Normalize the starting difference to one."""
    size = len(pairs[0][0])
    end = size - 24
    assert len(pairs) == 7 and end >= 2
    for first, second in pairs:
        assert len(first) == len(second) == size
        assert first[:end] == list(range(end))
    labels = [class_labels(pair) for pair in pairs]
    assert all(lab[:2] == [0, 1] for lab in labels)

    # Exactly four links to earlier rows determine every scalar row.
    # The seed's other six values are free and must never be read.
    values = [{i: Q(0) for i in SITES}, {ANCHOR: Q(1)}]
    for row in range(2, end):
        basis = [i for i in SITES if labels[i][row] < row]
        assert len(basis) == 4
        z = {i: values[labels[i][row]][i] for i in basis}
        for j in SITES:
            if j not in basis:
                z[j] = sum(weight(i, j, basis) * z[i] for i in basis)
        values.append(z)

    # Check both the Latin matching and the precise additional equalities.
    output = [Q(0), Q(0)]
    for row in range(end, size, 3):
        alternatives = []
        for channel, sites in enumerate([S_SITES, T_SITES]):
            for reverse in (False, True):
                if all(
                    tuple(i - row for i in pairs[j][0][row : row + 3])
                    == first_permutation(sites, j, reverse)
                    for j in SITES
                ):
                    alternatives.append((channel, sites, reverse))
        ((channel, sites, reverse),) = alternatives
        for i in SITES:
            classes = labels[i][row : row + 3]
            if i == ANCHOR:
                assert classes[0] == 0 and classes[1] < end and classes[2] == row + 2
                signal = values[classes[1]][i]
            elif i in sites:
                assert classes == list(range(row, row + 3))
            else:
                assert classes == [row] * 3
        output[channel] += (-1 if reverse else 1) * signal**2
    return output


def verify_probe():
    """Check the unit-scale cubic table, including orientation and defect."""
    U = [(-2, 2), (0, -1), (2, -1)]
    V = [(3, -6), (-8, -4), (5, 10)]

    def product(i, j):
        a, b = U[i]
        c, d = V[j]
        return (a * c, a * d + b * c, b * d, 0)

    inputs = [product(i, i) for i in range(3)]
    outputs = [tuple(a - b for a, b in zip(inputs[0], product(-j, j))) for j in range(3)]

    def evaluate(row, x, y):
        return sum(c * x ** (3 - i) * y**i for i, c in enumerate(row))

    for j, (x, y) in enumerate(POINTS):
        perm = first_permutation(S_SITES, j, False)
        assert [evaluate(inputs[i], x, y) for i in perm] == [evaluate(v, x, y) for v in outputs]
        if j not in S_SITES:
            assert all(evaluate(row, x, y) == 0 for row in inputs)
    assert sum(inputs[1]) - sum(inputs[0]) == 12
    for i, expected in [(1, -240), (2, 0)]:
        assert sum(u[i] ** 2 - v[i] ** 2 for u, v in zip(inputs, outputs)) == expected


def run(a, b, blocks, show):
    pairs, g, m = construct(a, b, blocks)
    x, y = decode(pairs)
    factor = Q(4, g.denominator ** (2 * m))
    assert (x, y) == (factor * a, factor * b)
    print(f"Direction [{a}:{b}], {len(pairs[0][0])} copies, multiplier {g}, exponent {m}")
    print(f"Verified defect factor {Q(-5, 3) * factor} times ({a} + ({b}) z) t^2")
    if show:
        for site, (first, second) in enumerate(pairs):
            print(site, "pi", *first)
            print(site, "tau", *second)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--target", nargs=2, type=int, metavar=("A", "B"))
    parser.add_argument("--blocks", type=int, default=1)
    parser.add_argument("--show", action="store_true", help="print all fourteen permutations")
    args = parser.parse_args()
    if args.blocks <= 0 or args.target == [0, 0]:
        parser.error("use a positive block count and a nonzero target pair")
    verify_probe()
    for a, b in [(5, 4), (-5, 4), (4, 5), (-4, 5), (1, 3), (-1, 3)]:
        for n in range(max(abs(a), b) ** 3 + 1):
            digits(n, 3, a, b)

    if args.target:
        run(*args.target, args.blocks, args.show)
    else:
        run(6, 1, args.blocks, args.show)
        run(-84913, 0, 1, False)
        run(123456789012345, -9876543210, 2, False)
