"""Exact integer checks for the two punctual examples in paper/jets.pdf.

Matrix entries are one-based pairs (row,column) here.  No external
packages or modular rank heuristics are used.  All listed entries are one.
"""

from collections import Counter

# Generators e1 and e6. Basis u, yu, zu, yzu, z^2u, v, yv, zv.
QUOT = (
    8, (1, 6),
    (
        [(4, 6), (5, 6)],
        [(2, 1), (4, 3), (5, 7), (7, 6)],
        [(3, 1), (4, 2), (4, 8), (5, 3), (5, 8), (8, 6)],
    ),
    (
        [(1, 6), (2, 8), (3, 8), (7, 8), (8, 7), (8, 8)],
        [(2, 5), (6, 8), (8, 5)],
        [(1, 8), (2, 4), (6, 7), (7, 5), (8, 4)],
    ),
)


def hilbert():
    basis = ["", "y", "z", "x", "yy", "yz", "zz", "xy", "xz", "yyz", "yzz", "zzz"]
    number = {b: i + 1 for i, b in enumerate(basis)}
    matrices = []
    for variable in "xyz":
        entries = []
        for b in basis:
            c = "".join(sorted(variable + b))
            if c == "yyy":
                c = "xz"
            if c in number:
                entries.append((number[c], number[b]))
        matrices.append(entries)
    changes = (
        {"yy": "x", "yz": "yy", "zz": "yz", "yyz": "xz", "yzz": "yyz", "zzz": "yzz"},
        {"yy": "y", "xy": "x", "xz": "yy"},
        {"xy": "yy", "xz": "yz"},
    )
    tangent = [[(number[c], number[b]) for b, c in change.items()] for change in changes]
    return len(basis), (1,), matrices, tangent


def add(a, b, factor=1):
    out = a.copy()
    for key, value in b.items():
        out[key] = out.get(key, 0) + factor * value
        if out[key] == 0:
            del out[key]
    return out


def multiply(a, b):
    out = {}
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            if j == k:
                out[i, l] = out.get((i, l), 0) + x * y
    return {key: value for key, value in out.items() if value}


def bracket(a, b):
    return add(multiply(a, b), multiply(b, a), -1)


def pair(a, b):
    return sum(x * b.get((j, i), 0) for (i, j), x in a.items())


def derivative(t, v):
    return tuple(add(bracket(t[i], v[j]), bracket(v[i], t[j]))
                 for i, j in [(1, 2), (2, 0), (0, 1)])


def smith(columns):
    # Pivot with the smallest nonzero absolute value.  For these examples
    # it always divides the full remaining matrix, so row and column
    # subtraction give the diagonal form without any scaling.
    result = Counter()
    active = [column for column in columns if column]
    while active:
        size, idx, row = min((abs(x), i, row)
                             for i, col in enumerate(active) for row, x in col.items())
        pivot = active.pop(idx)
        if size > 1:
            assert all(x % size == 0 for col in [pivot] + active for x in col.values())
        next_active = []
        for column in active:
            if row in column:
                column = add(column, pivot, -column[row] // pivot[row])
            assert row not in column
            if column:
                next_active.append(column)
        active = next_active
        result[size] += 1
    return result


def columns(n, t):
    for i in range(3):
        for row in range(1, n + 1):
            for col in range(1, n + 1):
                v = [{}, {}, {}]
                v[i] = {(row, col): 1}
                image = derivative(t, v)
                yield {(k, a, b): x for k, m in enumerate(image)
                       for (a, b), x in m.items()}


def unpack(n, triple):
    result = []
    for entries in triple:
        assert len(set(entries)) == len(entries)
        assert all(1 <= i <= n and 1 <= j <= n for i, j in entries)
        result.append(dict.fromkeys(entries, 1))
    return result


def verify(example):
    n, generators, base, direction = example
    t = unpack(n, base)
    v = unpack(n, direction)
    for i in range(3):
        assert not bracket(t[i], t[i - 1])
        w = t[i]
        for _ in range(n - 1):
            w = multiply(w, t[i])
        assert not w
    generated = set(generators)
    while True:
        old = generated.copy()
        for j in old:
            for a in t:
                image = [i for i, k in a if j == k]
                if len(image) == 1:
                    generated.update(image)
        if generated == old:
            break
    assert generated == set(range(1, n + 1))
    residual = derivative(t, v)
    assert all(x % 2 == 0 for a in residual for x in a.values())
    terms = [pair(t[i], bracket(v[i - 2], v[i - 1])) for i in range(3)]
    assert all(x % 2 for x in terms)
    assert sum(pair(a, b) for a, b in zip(residual, v)) == 2 * sum(terms)
    diagonal = smith(columns(n, t))
    print("length", n, "residual", residual, "traces", terms, "Smith", diagonal)
    constant = 2 * n**2 + n * len(generators)
    print("tangent dimensions", constant - diagonal[1], constant - sum(diagonal.values()))
    assert diagonal == Counter({1: {8: 106, 12: 254}[n], 2: 1})


if __name__ == "__main__":
    verify(hilbert())
    verify(QUOT)
