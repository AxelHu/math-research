#!/usr/bin/env python3
"""Exact checks for the Klein strategy and the eight-clause classification.

Use only the standard library. All amplitudes have a common modulus, so
a phase is recorded by its exponent modulo eight. A page is an eight-tuple
of local questions in the order P0,...,P3,N0,...,N3.
"""

from itertools import combinations, product
from math import gcd

V = range(4)
ROWS = range(8)
KLEIN = tuple(tuple(V) + tuple(g ^ a for g in V) for a in V)
DIAGONAL = KLEIN[0]
F = (0, 1, 0, -1)
H = (0, 0, 1, -1)


def action(a, s, u):
    exponent = F[s] * H[s] - 2 * H[s] * u + 4 * (a == s == 3)
    return (F[s] - u) % 4, exponent % 8


def check_strategy():
    """Apply the four monomial matrices directly to every term of the state."""
    questions = list(zip(*KLEIN))
    support = {(0, 0, 0, 0)}
    for row in questions:
        support = {
            tuple((u + k * F[s]) % 4 for u, s in zip(point, row))
            for point in support
            for k in V
        }
    assert len(support) == 32
    state = {u: ((u[2] - u[3]) ** 2) % 8 for u in support}
    for a, s, u in product(V, repeat=3):
        v, phase = action(a, s, u)
        w, back = action(a, s, v)
        assert w == u and (phase + back) % 8 == 0
    for x, row in enumerate(questions):
        result = {}
        for point, phase in state.items():
            entries = [action(a, row[a], point[a]) for a in V]
            image, phases = zip(*entries)
            result[image] = (phase + sum(phases)) % 8
        assert result == {u: (t + 4 * (x == 4)) % 8 for u, t in state.items()}
    print("32 amplitudes, 16 involutions, 8 clause eigenvalues verified")


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def weights():
    """The one-dimensional positive nullspaces of three block equations."""
    forms = [
        v
        for v in product((-1, 0, 1), repeat=4)
        if min(v) < 0 < max(v) and v > tuple(-x for x in v)
    ]
    result = set()
    for rows in combinations(forms, 3):
        cofactors = [(-1) ** j * det3([v[:j] + v[j + 1 :] for v in rows]) for j in V]
        if min(cofactors) * max(cofactors) > 0:
            result.add(tuple(sorted(abs(x) // gcd(*cofactors) for x in cofactors)))
    return sorted(result)


def pages(w):
    """Partition the rows into inclusion-minimal nonempty balanced blocks."""
    coeff = w + tuple(-x for x in w)
    blocks = []
    for size in range(2, 9):
        for subset in combinations(ROWS, size):
            if sum(coeff[i] for i in subset) == 0 and not any(b <= set(subset) for b in blocks):
                blocks.append(set(subset))

    def extend(left, chosen):
        if not left:
            yield tuple(next(j for j, block in enumerate(chosen) if i in block) for i in ROWS)
            return
        for block in blocks:
            if min(left) in block and block <= left:
                yield from extend(left - block, chosen + [block])

    return sorted(extend(set(ROWS), []))


def push(stack, symbol):
    if stack and stack[-1] == symbol:
        return stack[:-1]
    return stack + (symbol,)


def check_isolation():
    """Test each single-site certificate at all four choices of site."""
    words = (
        "0410250637146146",
        "1061061460160141",
        "14216416426146",
        "1421423424124143",
    )

    def reduced(letters):
        stack = ()
        for symbol in letters:
            stack = push(stack, symbol)
        return stack

    core = (1, 0, 2) * 2
    for s, digits in enumerate(words):
        commutator = core + (s, 0) + core[::-1] + (0, s)
        expected = reduced(commutator) if s else core * 2
        for site in V:
            rows = [x if x < 4 else x ^ site for x in map(int, digits)]
            assert rows.count(4) % 2 == (s == 0)
            for a in V:
                output = reduced(KLEIN[a][x] for x in rows)
                assert output == (expected if a == site else ())
    print("Four isolation words verified at all four sites")


def check_labels():
    """Reconstruct the commuting label subgroup and compare conjugate sectors."""
    labels = [
        tuple(function[s] for function in (F, H) for s in row)
        for row in zip(*KLEIN)
    ]
    generators = [labels[i] for i in (1, 2, 4, 5, 6)]

    def combine(c):
        return tuple(sum(i * j for i, j in zip(c, column)) % 4 for column in zip(*generators))

    zero = (0,) * 8
    span = set()
    kernel = set()
    for c in product(V, repeat=5):
        value = combine(c)
        span.add(value)
        if value == zero:
            kernel.add(c)
    assert len(span) == 256
    assert kernel == {(0, 0, 0, 0, 0), (0, 2, 2, 0, 2), (2, 0, 2, 2, 0), (2, 2, 0, 2, 2)}
    for g in labels:
        assert tuple(x % 4 for x in g) in span
        for h in labels:
            assert sum(g[i + 4] * h[i] - g[i] * h[i + 4] for i in V) % 4 == 0

    matrices = ((1, 0, 0, -1), (1, 2, 0, -1), (-1, 0, 0, 1), (-1, 2, 0, 1))
    images = ((0, 0, 1, 1, 0), (0, 1, 0, 0, 2), (0, 0, 1, 0, 0),
              (1, 0, -1, 0, 0), (0, 0, 0, 0, -1))
    assert all(a * d - b * c == -1 for a, b, c, d in matrices)
    for g, c in zip(generators, images):
        image = tuple(
            (matrices[i][k] * g[i] + matrices[i][k + 1] * g[i + 4]) % 4
            for k in (0, 2) for i in V
        )
        assert image == combine(c)
    print("256 commuting labels and the four local changes for conjugation verified")


def witness(w, table):
    """Depth-first search, alternating P and N. Prefer to shorten long stacks."""

    def search(left, stacks):
        remaining = sum(left)
        if any(len(stack) > remaining for stack in stacks):
            return None
        if not remaining:
            return ()
        active = range(4, 8) if remaining % 2 else V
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

    return search(w + w, ((),) * 4)


def verify(word, w, table):
    """Check multiplicities and cancellations without using search stacks."""
    assert tuple(word.count(i) for i in ROWS) == w + w
    assert all((i < 4) == (j % 2 == 0) for j, i in enumerate(word))
    for page in table:
        letters = [page[i] for i in word]
        while letters:
            index = next(i for i in range(len(letters) - 1) if letters[i] == letters[i + 1])
            del letters[index : index + 2]


def check_classification():
    classes = weights()
    assert classes == [
        (1, 1, 1, 1),
        (1, 1, 1, 2),
        (1, 1, 1, 3),
        (1, 1, 2, 2),
        (1, 1, 2, 3),
        (1, 1, 2, 4),
        (1, 2, 2, 3),
        (1, 2, 3, 4),
    ]
    exceptions = []
    total = 0
    for w in classes:
        other = pages(w)
        other.remove(DIAGONAL)
        assert len(other) >= 3
        tested = 0
        for triple in combinations(other, 3):
            table = (DIAGONAL,) + triple
            word = witness(w, table)
            if word is None:
                exceptions.append((w, table))
            else:
                verify(word, w, table)
            tested += 1
        print(w, len(other) + 1, "pages,", tested, "triples")
        total += tested
    assert total == 2232
    assert exceptions == [((1, 1, 1, 1), KLEIN)]
    doubled = (0, 4, 1, 6, 0, 7, 2, 5, 3, 7, 1, 6, 3, 4, 2, 5)
    verify(doubled, (2,) * 4, KLEIN)
    print("2231 lifts checked, only the Klein table left, doubled lift checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_strategy()
    check_isolation()
    check_labels()
    check_classification()
