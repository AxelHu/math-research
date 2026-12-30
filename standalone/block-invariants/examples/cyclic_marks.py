"""Independent finite computations for the 2-block example.

Run with Python 3.10+ and assertions enabled. The two counts are independent.
The first works at maximum vertex order, directly with Heisenberg products.
The second counts partial graphs in all ranks via invariant subspaces, using
exact Eisenstein integer arithmetic. No character table package is needed.
"""

from collections import defaultdict
from itertools import product
from math import prod

E = tuple(product(range(3), repeat=2))
H = tuple(product(range(3), repeat=3))
WEIGHTS = (1, 2, 3)


def lift(x):
    return x + (0,)


def multiply(x, y):
    a, b, z = x
    c, d, t = y
    return (a + c) % 3, (b + d) % 3, (z + t + a * d) % 3


def commutator(x, y):
    a, b = multiply(lift(x), lift(y)), multiply(lift(y), lift(x))
    assert a[:2] == b[:2]
    return (a[2] - b[2]) % 3


def characters(v):
    return v[0], v[1], (v[0] + v[1]) % 3


def fixed(x):
    return sum(m for m, c in zip(WEIGHTS, characters(x)) if c == 0)


def neg(x):
    return tuple((-t) % 3 for t in x)


def add(x, y):
    return tuple((s + t) % 3 for s, t in zip(x, y))


def linear(s, t, x):
    return tuple((a * x[0] + b * x[1]) % 3 for a, b in zip(s, t))


def gl(d, q):
    return prod(q**d - q**i for i in range(d))


def subspaces(n, d, q):
    a = prod(q**n - q**i for i in range(d))
    b = gl(d, q)
    assert a % b == 0
    return a // b


def regular_count(U, action, left, right):
    # A basis element is central exactly when it commutes with each generator.
    def phase(x, y):
        a = multiply(lift(action[x]), lift(action[y]))[2]
        b = multiply(lift(x), lift(y))[2]
        return (left * a - right * b) % 3

    return sum(all(phase(x, y) == phase(y, x) for y in U) for x in U)


def largest():
    assert all(
        multiply(x, multiply(y, z)) == multiply(multiply(x, y), z)
        for x, y, z in product(H, repeat=3)
    )
    assert all((fixed(x) == fixed(y)) == (x in (y, neg(y))) for x, y in product(E, repeat=2))
    lines = {frozenset(((0, 0), x, neg(x))) for x in E[1:]}
    assert len(lines) == 4
    proper = matches = units = 0
    for s, t in product(E, repeat=2):
        A = {x: linear(s, t, x) for x in E}
        if len(set(A.values())) != 9:
            continue
        units += 1
        for U in lines:
            if all(fixed(A[x]) == fixed(x) for x in U):
                assert regular_count(U, A, 1, 1) == regular_count(U, A, 1, 2) == 3
                proper += 1
        if all(fixed(A[x]) == fixed(x) for x in E):
            matches += 1
            assert regular_count(E, A, 1, 1) == 9
            assert regular_count(E, A, 1, 2) == 1
    assert (units, matches) == (48, 2)
    centralizer = prod(gl(d, 4) for d in WEIGHTS)
    gap = matches * centralizer * 8 // len(E)
    assert gap == 174_182_400
    print("largest vertices")
    print("group order", 4 ** sum(WEIGHTS) * len(H))
    print("linear automorphisms / admissible", units, matches)
    print("checked line restrictions (with repetitions)", proper)
    print("centralizer / normalizer", centralizer, centralizer * matches)
    print("rank gap", gap)
    return gap


# For each ordered acting pair (s,t) in E, restrict V to the abstract
# parameter group C3 x C3. Types are the trivial module and four orbits of
# pairs of inverse characters. All entries refer to irreducible multiplicities.
TYPES = sorted({min(x, neg(x)) for x in E})
FIELDS = (2, 4, 4, 4, 4)


def module_type(s, t):
    result = [0] * len(TYPES)
    for i, j, m in zip(characters(s), characters(t), WEIGHTS):
        a = (i, j)
        index = TYPES.index(min(a, neg(a)))
        result[index] += (2 if index == 0 else 1) * m
    return result


def graphs(gap):
    counts = defaultdict(lambda: [0, 0, 0])
    for s, t in product(E, repeat=2):
        m = module_type(s, t)
        assert m[0] + 2 * sum(m[1:]) == 12
        e = commutator(s, t)
        for d in product(*(range(i + 1) for i in m)):
            counts[d][e] += prod(subspaces(n, j, q) for n, j, q in zip(m, d, FIELDS))
    dims = [[0, 0, 0] for _ in range(13)]
    for d, values in counts.items():
        r = d[0] + 2 * sum(d[1:])
        a, b = values[0] - values[2], values[1] - values[2]
        # The weighted count is a + b*w, w^2 + w + 1 = 0.
        if r < 12:
            assert b == 0
        aut = prod(gl(i, q) for i, q in zip(d, FIELDS))
        dims[r][0] += aut * (a * a - a * b + b * b)  # norm
        dims[r][1] += aut * (a * a - b * b)  # square, rational coordinate
        dims[r][2] += aut * (2 * a * b - b * b)  # square, w coordinate
    total_self = total_cross = 0
    print("partial graphs: vertex rank, self, conjugate, difference")
    for r, (x, y, z) in enumerate(dims):
        assert z == 0 and x % 81 == y % 81 == 0
        x //= 81
        y //= 81
        assert x - y == (gap if r == 12 else 0)
        print(r, x, y, x - y)
        total_self += x
        total_cross += y
    assert total_self - total_cross == gap
    print("total", total_self, total_cross, gap)


if __name__ == "__main__":
    graphs(largest())
