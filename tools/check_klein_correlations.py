#!/usr/bin/env python3
"""Check the Klein identities, the displayed examples and the nine-row search.

All arithmetic is exact. In the nine-row search rows 0..4 have positive weights
a,b,c,d,e, and rows 5..8 have negative weights -a,-b,-c,-(d+e).
"""

from itertools import combinations, product
from math import gcd

ROWS = range(9)
POS = range(5)
NEG = range(5, 9)
FIXED = (0, 1, 2, 3, 3, 0, 1, 2, 3)


def cancels(symbols):
    """Erase the leftmost adjacent equal pair until stuck."""
    word = list(symbols)
    while word:
        for index in range(len(word) - 1):
            if word[index] == word[index + 1]:
                del word[index : index + 2]
                break
        else:
            return False
    return True


def check_klein():
    """Klein rows are now in the order E0,...,E3,O0,...,O3,R."""
    group = range(4)
    points = [tuple(g for _ in group) for g in group]
    points.extend(tuple(g ^ a for a in group) for g in group)
    f, h = (0, 1, 0, -1), (0, 0, 1, -1)
    w = (0, 0, 0, 0, 1, -1, -1, 1)
    for x, y in product(range(8), repeat=2):
        dot = sum(f[r] * h[s] for r, s in zip(points[x], points[y]))
        assert (dot - w[x] * w[y]) % 4 == 0

    # A length-16 lift on K and a length-10 lift after adding R.
    double = (0, 4, 1, 6, 0, 7, 2, 5, 3, 7, 1, 6, 3, 4, 2, 5)
    single = (0, 6, 1, 7, 8, 4, 3, 5, 2, 8)
    for word, multiple in [(double, 2), (single, 1)]:
        counts = [word[::2].count(i) - word[1::2].count(i) for i in ROWS]
        assert counts == [multiple] * 4 + [-multiple] * 4 + [0]
    for a in group:
        assert cancels(points[i][a] for i in double)
    for s, t in product(range(5), repeat=2):
        table = points + [(0, 2, s, t)]
        for a in group:
            assert cancels(table[i][a] for i in single)

    # A symbol 4 at any site stands for a fresh question at that site.
    conflicts = 0
    for row in product(range(5), repeat=4):
        extends = any(all(x == 4 or x == y for x, y in zip(row, point)) for point in points)
        bad_pair = any(
            row[a] < 4 and row[b] < 4 and row[a] ^ row[b] not in (0, a ^ b)
            for a, b in combinations(group, 2)
        )
        assert extends != bad_pair
        conflicts += bad_pair
    assert conflicts == 520
    print("Klein identity, two words and all 625 partial rows checked")


def det4(rows):
    """Expansion by minors in the first two rows."""
    (a, b, c, d), (e, f, g, h), (i, j, k, l), (m, n, o, p) = rows
    return (
        (a * f - b * e) * (k * p - l * o)
        - (a * g - c * e) * (j * p - l * n)
        + (a * h - d * e) * (j * o - k * n)
        + (b * g - c * f) * (i * p - l * m)
        - (b * h - d * f) * (i * o - k * m)
        + (c * h - d * g) * (i * n - j * m)
    )


def weight_vectors():
    # The last two coefficients have the same weak sign, since they
    # both subtract the indicator of row 8.
    forms = [
        row
        for row in product((-1, 0, 1), repeat=5)
        if min(row) < 0 < max(row) and row[3] * row[4] >= 0 and row > tuple(-x for x in row)
    ]
    assert len(forms) == 63
    result = set()
    for rows in combinations(forms, 4):
        cofactors = [(-1) ** j * det4([row[:j] + row[j + 1 :] for row in rows]) for j in POS]
        if min(cofactors) * max(cofactors) > 0:
            divisor = gcd(*cofactors)
            w = [abs(x) // divisor for x in cofactors]
            result.add(tuple(sorted(w[:3]) + sorted(w[3:])))
    return sorted(result)


def refined_pages(counts):
    coeff = counts[:5] + tuple(-x for x in counts[5:])
    blocks = []
    for size in range(2, 10):
        for subset in combinations(ROWS, size):
            if sum(coeff[i] for i in subset) == 0:
                block = set(subset)
                if not any(b <= block for b in blocks):
                    blocks.append(block)

    def extend(left, chosen):
        if not left:
            yield tuple(next(j for j, b in enumerate(chosen) if i in b) for i in ROWS)
            return
        for block in blocks:
            if min(left) in block and block <= left:
                yield from extend(left - block, chosen + [block])

    return sorted(extend(set(ROWS), []))


def incidence_rank(table):
    pivots = []
    for page in table:
        for symbol in set(page):
            row = [int(letter == symbol) for letter in page]
            for j, base in pivots:
                if row[j]:
                    row = [base[j] * x - row[j] * y for x, y in zip(row, base)]
            if any(row):
                pivots.append((next(i for i, x in enumerate(row) if x), row))
    return len(pivots)


def check_examples():
    """Certify the ten-row failure and the two sharp circuit norms."""
    g = range(4)
    klein = [(x,) * 4 for x in g] + [tuple(x ^ a for a in g) for x in g]
    lifted = [(4, 0, 0, 0), (0, 4, 0, 0), (4, 4, 0, 0)] + klein[1:]
    rows = [tuple(0 if s == 4 else s for s in x) for x in lifted]
    assert rows == [klein[0]] * 3 + klein[1:]
    examples = [
        (tuple(zip(*lifted)), (1, 1, -1, 1, 1, 1, -1, -1, -1, -1), 10),
        (
            ("012330123", "001101100", "010122210", "011001001"),
            (2, 4, 5, 1, 6, -2, -4, -5, -7),
            36,
        ),
        (
            ("1230201123", "1101000111", "1202012012", "2011201012"),
            (-11, -10, -9, -3, 2, 3, 4, 7, 8, 9),
            66,
        ),
    ]
    for table, relation, length in examples:
        assert all(len(page) == len(relation) for page in table)
        assert len(set(zip(*table))) == len(relation)
        assert incidence_rank(table) == len(relation) - 1
        assert all(relation) and gcd(*relation) == 1
        assert sum(map(abs, relation)) == length
        for page in table:
            for symbol in set(page):
                assert sum(r for r, s in zip(relation, page) if s == symbol) == 0
    print("Five-question example and sharp circuit norms checked")


def witness(counts, table):
    """All accepted cases are verified by cancels(), independently of this DFS."""

    def push(stack, symbol):
        if stack and stack[-1] == symbol:
            return stack[:-1]
        return stack + (symbol,)

    def search(left, stacks):
        remaining = sum(left)
        if any(len(s) > remaining for s in stacks):
            return None
        if not remaining:
            return ()
        active = NEG if remaining % 2 else POS
        choices = []
        for row in active:
            if left[row]:
                new = tuple(push(stack, page[row]) for stack, page in zip(stacks, table))
                choices.append((sum(len(s) ** 2 for s in new), row, new))
        for _, row, new in sorted(choices):
            rest = list(left)
            rest[row] -= 1
            tail = search(rest, new)
            if tail is not None:
                return (row,) + tail
        return None

    return search(counts, ((),) * 4)


def check_circuits():
    weights = weight_vectors()
    assert len(weights) == 218
    total = tested = longest = 0
    for w in weights:
        counts = w + w[:3] + (w[3] + w[4],)
        pages = refined_pages(counts)
        pages.remove(FIXED)
        assert len(pages) >= 3
        for triple in combinations(pages, 3):
            total += 1
            table = (FIXED,) + triple
            if incidence_rank(table) < 8:
                continue
            tested += 1
            word = witness(counts, table)
            assert word is not None, (counts, table)
            assert tuple(word.count(i) for i in ROWS) == counts
            assert all((row < 5) == (j % 2 == 0) for j, row in enumerate(word))
            assert all(cancels(page[row] for row in word) for page in table)
            longest = max(longest, len(word))
    assert (total, tested, longest) == (65646, 41008, 36)
    print(f"{len(weights)} weight vectors, {total} triples, {tested} rank-eight lifts")
    print(f"Maximum verified word length {longest}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_klein()
    check_examples()
    check_circuits()
