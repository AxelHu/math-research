"""Finite regressions for A power saving for the entropy of delayed binary fibres.

Use Python 3.10 or later. Digit and observation calculations are exact.
Entropy inequalities are checked numerically on finite weighted laws.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import fsum, log2, prod
from random import Random


def tree_test(branches, height):
    radix = 4 * branches
    modulus = 4 * (height + 1) * radix ** (2 * height)
    symbols = range(1, branches + 1)

    def code(path):
        return sum(x * radix ** (height - k - 1) for k, x in enumerate(path))

    levels = [tuple(product(symbols, repeat=k)) for k in range(height)]
    codes = {v: code(v) for level in levels for v in level}

    def moments(vertices):
        values = [codes[v] for v in vertices]
        return sum(values) % modulus, sum(x * x for x in values) % modulus

    # Generate exactly the positive sets lying on a path. Given equal rank
    # and the level parity colors, each negative set has the same occupied levels.
    tested = first_only = 0
    for leaf in levels[-1]:
        for depth, level in enumerate(levels):
            nearest = min(level, key=lambda v: abs(codes[v] - codes[leaf]))
            assert nearest == leaf[:depth]
            assert all(
                abs(codes[v] - codes[leaf]) > abs(codes[nearest] - codes[leaf])
                for v in level if v != nearest
            )
        for size in range(1, height + 1):
            for positions in combinations(range(height), size):
                positive = tuple(leaf[:k] for k in positions)
                target = moments(positive)
                for negative in product(*(levels[k] for k in positions)):
                    tested += 1
                    trial = moments(negative)
                    if trial == target:
                        assert positive == negative
                    elif trial[0] == target[0]:
                        first_only += 1
    return tested, first_only


def digit_value(bits, base):
    return sum((Fraction(x, base ** (k + 1)) for k, x in enumerate(bits)), Fraction())


def block_test(base, delays, weights, old, rng):
    """Check the reduction when the mixed radix intervals leave gaps."""
    assert len(delays) == len(weights) + 1
    n, size = delays[old], delays[-1]
    axes = delays[old:-1]
    lengths = [delays[k + 1] // delays[k] for k in range(old, len(weights))]
    points = list(product(*(range(q) for q in lengths)))
    starts = {v: sum(x * s for x, s in zip(v, axes)) for v in points}
    ordered = sorted(starts.values())
    assert all(x + n <= y for x, y in zip(ordered, ordered[1:]))
    assert ordered[-1] + n <= size
    active = [v for v in points if all(0 < x < q - 1 for x, q in zip(v, lengths))]
    assert active

    def coefficient(k):
        return prod(
            1 + weights[u] / base ** delays[u] for u in range(k)
        )

    free = {s for v in active for s in range(starts[v], starts[v] + n)}
    raw = [[rng.randrange(2) for _ in range(size)] for _ in range(2)]
    fixed = [[0 if s in free else x for s, x in enumerate(row)] for row in raw]

    def scalar(pair):
        return digit_value(pair[0], base) + coefficient(len(weights)) * digit_value(pair[1], base)

    current = Counter()
    for v in active:
        left = starts[v]
        a, c = [digit_value(row[left:left + n], base) for row in raw]
        current[v] += a
        for e in product((0, 1), repeat=len(axes)):
            dest = tuple(x + y for x, y in zip(v, e))
            assert starts[dest] == left + sum(x * s for x, s in zip(e, axes))
            wt = prod(w for x, w in zip(e, weights[old:]) if x)
            current[dest] += coefficient(old) * c * wt
    assert sum(x / base ** starts[v] for v, x in current.items()) == scalar(raw) - scalar(fixed)
    denominator = prod(w.denominator for w in weights) * base ** (n + sum(delays[:old]))
    assert all((x * denominator).denominator == 1 for x in current.values())
    return any(abs(x) >= 1 for x in current.values())


def entropy(law):
    total = sum(law.values())
    return fsum(w / total * log2(total / w) for w in law.values() if w)


def distribution(rows, fn):
    values = Counter()
    for row, weight in rows.items():
        values[fn(*row)] += weight
    return values


def convolve(left, right, sign):
    answer = Counter()
    for x, a in left.items():
        for y, b in right.items():
            answer[x + sign * y] += a * b
    return answer


def anchor_test(rows, scale):
    # The anchored law conditions on D + scale*E. Keep raw integer weights.
    d = distribution(rows, lambda x, y, z: x + y)
    e = distribution(rows, lambda x, y, z: z)
    joint = distribution(rows, lambda x, y, z: (x + y, z))
    anchor = distribution(rows, lambda x, y, z: x + y + scale * z)
    loss = entropy(d) + entropy(e) - entropy(joint)
    budget = entropy(anchor) + 2 * loss
    groups = defaultdict(Counter)
    for (x, y, z), w in rows.items():
        groups[x + y + scale * z][z] += w
    cost = given = 0.0
    repeated = Counter()
    for key, fibre in groups.items():
        weight = anchor[key] / sum(anchor.values())
        given += weight * entropy(fibre)
        cost += weight * entropy(convolve(fibre, fibre, -1))
        variable = Counter({0: 1})
        for m in range(1, 7):
            variable = convolve(variable, fibre, 1)
            repeated[m] += weight * entropy(variable)
    assert cost <= budget + 1e-10
    for m, value in repeated.items():
        assert value <= given + m * (cost - given) + 1e-10
    if scale == 2:
        left = distribution(rows, lambda x, y, z: x + z)
        right = distribution(rows, lambda x, y, z: y + z)
        assert entropy(anchor) + entropy(rows) - entropy(joint) <= (
            entropy(left) + entropy(right) + 1e-10
        )
    return sum(len(x) for x in groups.values())


def noise_test(rows, theta):
    # Here the two noises r,s may be arbitrarily dependent on the other signals.
    def h(fn):
        return entropy(distribution(rows, fn))

    def values(t, u, c, r, s):
        v = u + theta * (t + c)
        return t, u, v, r, s

    transformed = distribution(rows, values)
    assert abs(entropy(rows) - entropy(transformed)) < 1e-10
    residual = entropy(transformed) - entropy(
        distribution(transformed, lambda t, u, v, r, s: (t, u, v))
    )
    noisy_first = h(lambda t, u, c, r, s: r + u + theta * (t + c))
    noisy_second = h(lambda t, u, c, r, s: (t, s + u))
    difference = h(lambda t, u, c, r, s: r - s)
    joint = h(lambda t, u, c, r, s: (t, c))
    assert joint <= noisy_first + noisy_second - residual + difference + 1e-10


def history_test(base, length, scalar, rounds):
    """Explore all reachable sets of last rows for several exact observations."""
    words = [sum(a * base ** i for i, a in enumerate(bits))
             for bits in product((0, 1), repeat=length)]
    raw = []
    for pair in product(((0, 0), (0, 1), (1, 0)), repeat=length):
        a, c = [sum(p[j] * base ** i for i, p in enumerate(pair)) for j in range(2)]
        raw.append((a, c))
    count = Counter(a + scalar * c for a, c in raw)
    g = max(count.values())
    transitions = {}
    for previous in words:
        transitions[previous] = [(a + scalar * (c + previous), c) for a, c in raw]
    states = {frozenset({0})}
    cases = 0
    for m in range(rounds):
        following = set()
        for current in states:
            next_rows = defaultdict(set)
            for old in current:
                for y, new in transitions[old]:
                    next_rows[y].add(new)
            assert len(next_rows) <= 3 ** length * g ** m
            for last in next_rows.values():
                assert len(last) <= g ** (m + 1)
                following.add(frozenset(last))
                cases += 1
        states = following
    return g, len(states), cases


def main():
    rng = Random(250)
    for q, height in [(2, 4), (3, 4), (4, 3)]:
        checked, first_only = tree_test(q, height)
        print(f"tree q={q} height={height} candidates={checked} "
              f"collisions_of_first_moment_only={first_only}")
    block_cases = overflow = 0
    for base in (5, 6, 11):
        for delays, old in [((2, 9, 41), 0), ((1, 4, 19, 83), 0), ((1, 3, 14, 61), 1)]:
            for _ in range(24):
                choices = [Fraction(1), Fraction(-9, 2), Fraction(7, 3), Fraction(-12)]
                weights = [rng.choice(choices) for _ in range(len(delays) - 1)]
                overflow += block_test(base, delays, weights, old, rng)
                block_cases += 1
    assert overflow > 0
    print(f"exact block decompositions={block_cases} with overflow={overflow}")
    for _ in range(64):
        law = {xyz: rng.randrange(1, 20) for xyz in product(range(-2, 3), repeat=3)
               if rng.random() < 0.42}
        noisy = {word: rng.randrange(1, 20) for word in product(range(3), repeat=5)
                 if rng.random() < 0.24}
        for scale in (1, 2, -2):
            anchor_test(law, scale)
            noise_test(noisy, scale)
    print("conditional resampling, repeated sums, noise recovery: 192 laws each")
    for coeff in (Fraction(1), Fraction(6, 5), Fraction(26, 25)):
        g, size, cases = history_test(5, 4, coeff, 4)
        print(f"history coefficient={coeff} G={g} "
              f"distinct_final_sets={size} transitions={cases}")
    print("PASS")


if __name__ == "__main__":
    main()
