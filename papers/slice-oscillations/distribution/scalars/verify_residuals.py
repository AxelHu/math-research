"""Independent exact checks on length-three Gaussian addresses.

Use integer scalar coordinates, multiplied by 15625**2 times the
length of the direction vector. The same scale is used at every
level to compare residual offsets. All counts have address multiplicity.
The last test is a finite subsolution, not a stationary probability.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


DIGITS = list(product(range(-6, 7), repeat=2))
Q = len(DIGITS)
DEPTH = 3
DIRECTIONS = [(1, 0), (3, 4), (-117, 44), (15581, -117)]


def coordinates(a, b):
    """Contributions to Re((a+ib) z) from successive digits."""
    parts = []
    for i in range(DEPTH):
        weight = 15625 ** (DEPTH - 1 - i)
        parts.append([(a * x - b * y) * weight for x, y in DIGITS])
        # Multiply by the conjugate of -117+44i.
        a, b = -117 * a + 44 * b, -44 * a - 117 * b
    return parts


def suffix_laws(parts):
    """Unnormalized laws for times 1, 2 and 3, indexed by integer offset."""
    tails = {DEPTH: Counter({0: 1})}
    for i in reversed(range(1, DEPTH)):
        tails[i] = Counter()
        for x in parts[i]:
            for y, count in tails[i + 1].items():
                tails[i][x + y] += count
        assert sum(tails[i].values()) == Q ** (DEPTH - i)
    return tails


def retained(parts):
    """Exact hits at zero, enumerated without grouping equal projections."""
    hits = [set() for _ in range(DEPTH + 1)]
    for i, x in enumerate(parts[0]):
        for j, y in enumerate(parts[1]):
            xy = x + y
            for k, z in enumerate(parts[2]):
                if xy + z == 0:
                    for level in range(DEPTH + 1):
                        hits[level].add((i, j, k)[:level])
    cloud = []
    for words in hits:
        cloud.append(Counter(
            -sum(parts[i][d] for i, d in enumerate(word))
            for word in words
        ))
    for n in range(DEPTH):
        extended = cloud[n]
        for m in range(n + 1, DEPTH + 1):
            candidates = Counter()
            for offset, count in extended.items():
                for z in parts[m - 1]:
                    if m < DEPTH or offset == z:
                        candidates[offset - z] += count
            if m < DEPTH:
                assert sum(candidates.values()) == len(hits[n]) * Q ** (m - n)
            else:
                assert candidates == cloud[m]
            assert cloud[m] <= candidates
            # Outside a prefix hitting zero, none of its descendants can hit.
            assert all(word[:n] in hits[n] for word in hits[m])
            extended = candidates
    return [(len(w), len(c)) for w, c in zip(hits, cloud)]


def exact_filter(parts, tails):
    """Average over prefixes, then discard prescribed nonnegative mass."""
    # The initial test is 1 on nonnegative offsets and 0 elsewhere.
    total = 16 * Q ** DEPTH
    initial = 16 * sum(mult for t, mult in tails[1].items()
                       for d in parts[0] if t + d >= 0)
    level = {1: {}, 2: {}, 3: {}}
    scores = [initial]
    losses = []
    for i in range(1, DEPTH + 1):
        lost = 0
        for t, mult in tails[i].items():
            if i == 1:
                before = 16 * sum(t + d >= 0 for d in parts[0])
            else:
                before = sum(level[i - 1][t + d] for d in parts[i - 1])
            # Units at level i are 1/(16*169**i).
            cut = (2 ** (DEPTH - i)) * Q ** i if t >= 0 else 0
            after = max(0, before - cut)
            assert 0 <= after <= before <= 16 * Q ** i
            level[i][t] = after
            lost += mult * (before - after)
        scores.append(sum(tails[i][t] * v for t, v in level[i].items()))
        losses.append(lost)
        assert scores[i - 1] - scores[i] == lost
    # Recompute every long transfer directly from its starting level.
    for i in range(DEPTH):
        for k in range(1, DEPTH + 1 - i):
            j = i + k
            if k < DEPTH:
                counts = Counter(map(sum, product(*parts[i:j])))
                assert sum(counts.values()) == Q ** k
            defect = 0
            for t, mult in tails[j].items():
                if k == DEPTH:
                    upper = 16 * sum(x + y + z >= 0 for x, y, z in product(*parts))
                elif i == 0:
                    upper = 16 * sum(n for z, n in counts.items() if t + z >= 0)
                else:
                    upper = sum(n * level[i][t + z] for z, n in counts.items())
                assert upper >= level[j][t]
                defect += (upper - level[j][t]) * mult
            assert defect == scores[i] - scores[j]
    assert scores[0] - scores[-1] == sum(losses)
    return [Fraction(s, total) for s in scores]


def main():
    assert Q == 169
    print("addresses per direction", prod([Q] * DEPTH))
    for direction in DIRECTIONS:
        parts = coordinates(*direction)
        hits = retained(parts)
        scores = exact_filter(parts, suffix_laws(parts))
        print("direction", direction)
        print("  (hits, distinct residuals)", hits)
        print("  clipped means", " ".join(map(str, scores)))
    print("PASS all six time pairs, four directions, exact integer arithmetic")


if __name__ == "__main__":
    main()
