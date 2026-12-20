#!/usr/bin/env python3
"""An infinite rotation example with a nontrivial finite kernel.

The common contraction is 1/2. The rotations are diag(R, S C^j), with
R = [[3,-4],[4,3]]/5, S a reflection and C a quarter turn.
The root component has all planar rotations on coordinates 1,2 and
the identity on 3,4. In particular the third coordinate alone can be
removed on this component, even though some letters interchange 3,4.
"""

from itertools import product


B = ((0, 0, 1, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0))
ZERO = (0, 0, 0, 0)
BASIS = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def scale(n, x):
    return tuple(n * a for a in x)


def numerator(j, point):
    """Ten times the linear part of one letter."""
    x, y, z, w = point
    for _ in range(j):
        z, w = -w, z
    return 3 * x - 4 * y, 4 * x + 3 * y, 5 * z, -5 * w


def linear(word, point):
    for j in reversed(word):
        point = numerator(j, point)
    return point


def translation(word):
    """Return translation with the common denominator 10**len(word)."""
    result = ZERO
    denominator = 1
    for j in reversed(word):
        denominator *= 10
        result = add(scale(denominator, B[j]), numerator(j, result))
    return result


def root_loop(word):
    return all(linear(word, e) == scale(5 ** len(word), e) for e in BASIS[2:])


def project(point):
    x, y, _, w = point
    return x, y, w


def check_span(translations):
    """Exact rank by fraction-free elimination."""
    origin, *others = translations
    rows = [add(x, scale(-1, origin)) for x in others]
    for col in range(4):
        pivot = next(row for row in rows if row[col])
        rows = [add(scale(pivot[col], row), scale(-row[col], pivot)) for row in rows]


def check():
    # Noncommutation on the last two coordinates.
    assert linear((0, 1), BASIS[2]) != linear((1, 0), BASIS[2])
    # Masking the letter translations before the finite action loses information.
    assert B[0] == B[1] == BASIS[2]
    assert project(B[0]) == project(B[1]) == project(ZERO)
    assert project(translation((0, 0))) != project(translation((1, 1)))
    assert root_loop((0, 0)) and root_loop((1, 1))

    loops = [w for w in product(range(4), repeat=4) if root_loop(w)]
    assert len(loops) == 64
    check_span([translation(w) for w in loops])
    labels = {w: project(translation(w)) for w in loops}
    guard = (0, 0) * 2
    decoded = {}
    for left, right in product(loops, repeat=2):
        seen = project(translation(left + guard + right))
        pair = labels[left], labels[right]
        assert decoded.setdefault(seen, pair) == pair
    assert len(decoded) == len(set(labels.values())) ** 2
    print(f"loops={len(loops)}  projected_maps={len(set(labels.values()))}"
          f"  pairs={len(loops)**2}  decoded={len(decoded)}")
    print("Noncommutation, four-dimensional span, order of projection, and recovery verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable exact checks")
    check()
