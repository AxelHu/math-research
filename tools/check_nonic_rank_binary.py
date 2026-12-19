"""A standard-library check of preprint 182, Theorem 3 (Python 3.10+).

Integral row operations precede reduction modulo two.  Repeated variables
then vanish.  A bit of a monomial mask denotes one variable, and a bit of
a matrix row denotes one squarefree column in a character block.
"""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb


def label(b):
    x, y, z = b
    return (x + 9 * y) % 63


def relations(basis):
    """Clear y, expand the square, and reduce once by x^9 = -y^8 z - y z^8."""
    raw = defaultdict(list)
    for i, j in combinations_with_replacement(range(36), 2):
        x = basis[i][0] + basis[j][0]
        y = basis[i][1] + basis[j][1] + 2
        if x < 9:
            raw[x, y].append((i, j))
        else:
            raw[x - 9, y + 1].append((i, j))
            raw[x - 9, y + 8].append((i, j))
    assert len(raw) == 99

    # Each unsigned pair represents coefficient +/-1 on a square, +/-2
    # otherwise. Normalize each square coefficient to +1 before subtraction.
    # Off-diagonal signs disappear after division by two and reduction.
    pivots = {}
    extra = []
    for row in raw.values():
        diagonal = [i for i, j in row if i == j]
        assert len(diagonal) <= 1
        pairs = {(i, j) for i, j in row if i != j}
        assert len(pairs) + len(diagonal) == len(row)
        if not diagonal:
            extra.append(pairs)
        elif diagonal[0] in pivots:
            extra.append(pairs ^ pivots[diagonal[0]])
        else:
            pivots[diagonal[0]] = pairs
    assert len(pivots) == 36 and len(extra) == 63
    for pairs in extra:
        weights = {(label(basis[i]) + label(basis[j])) % 63 for i, j in pairs}
        assert len(weights) == 1
        yield weights.pop(), [(1 << i) | (1 << j) for i, j in pairs]


def catalogue(basis):
    weights = list(map(label, basis))
    scores = [11 * x * x + 10 * y * y + 10 * z * z for x, y, z in basis]
    swap = {i: basis.index((x, z, y)) for i, (x, y, z) in enumerate(basis)
            if 1 <= i <= 34}
    groups = {d: [[] for _ in range(63)] for d in (3, 4, 5)}
    for d, blocks in groups.items():
        indices = range(1, 35) if d == 4 else range(36)
        for m in combinations(indices, d):
            w = sum(weights[i] for i in m) % 63
            mask = sum(1 << i for i in m)
            if d == 3:
                blocks[w].append(mask)
            elif d == 4:
                reflected = sum(1 << swap[i] for i in m)
                blocks[w].append((mask | (1 << 35), reflected | (1 << 35)))
            else:
                blocks[w].append((-sum(scores[i] for i in m), mask))
    return groups


def insert(pivots, row):
    while row:
        column = row.bit_length() - 1
        pivot = pivots[column]
        if not pivot:
            pivots[column] = row
            return 1
        row ^= pivot
    return 0


def reduce_side(w, groups, quadrics):
    columns = {m: i for i, (_, m) in enumerate(sorted(groups[5][w]))}
    vectors = {m: 1 << i for m, i in columns.items()}
    rows = []
    for weight, pairs in quadrics:
        for t in groups[3][(w - weight) % 63]:
            row = 0
            for pair in pairs:
                if not (t & pair):
                    row ^= vectors[t | pair]
            if row:
                rows.append((row.bit_count(), row.bit_length(), row))
    rows.sort()
    pivots = [0] * len(columns)
    rank = sum(insert(pivots, row) for _, _, row in rows)
    return columns, pivots, rank


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    basis = [(x, y, 7 - x - y) for x in range(8) for y in range(8 - x) if y < 7]
    basis.append((8, -1, 0))
    assert len(basis) == 36 and basis[0] == (0, 0, 7)
    quadrics = list(relations(basis))
    groups = catalogue(basis)
    width = relations_rank = extra_rank = count = 0
    print("label partner copies columns relations paired_increment", flush=True)
    for w in range(63):
        v = (-8 * w) % 63
        if v < w:
            continue
        # Exchange y and z, then swap the two sides, to identify w and v.
        copies = 1 if v == w else 2
        left = reduce_side((w - 1) % 63, groups, quadrics)
        right = left if v == w else reduce_side((v - 1) % 63, groups, quadrics)
        a, pa, ra = left
        b, pb, rb = right
        offset = len(a)
        pivots = pa + [p << offset for p in pb]
        gain = 0
        for m, n in groups[4][w]:
            gain += insert(pivots, (1 << a[m]) | (1 << (offset + b[n])))
        print(w, v, copies, len(pivots), ra + rb, gain, flush=True)
        width += copies * len(pivots)
        relations_rank += copies * (ra + rb)
        extra_rank += copies * gain
        count += copies

    assert count == 63 and width == 2 * comb(36, 5)
    killed = 2 * (comb(40, 5) - comb(36, 5))
    augmented = killed + relations_rank + extra_rank
    baseline_char_zero = 2 * (comb(40, 5) - comb(28, 5))
    assert relations_rank == 557424 and extra_rank == 20474
    assert augmented == 1139930 and baseline_char_zero == 1119456
    assert comb(28, 4) - (augmented - baseline_char_zero) == 1
    print("Repeated columns removed:", killed)
    print("Binary squarefree rank:", relations_rank + extra_rank)
    print("Augmented rank lower bound:", augmented)
    print("Characteristic-zero relation dimension:", baseline_char_zero)
    print("Upper bound for H_24: 1")


if __name__ == "__main__":
    main()
