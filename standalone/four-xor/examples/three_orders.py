"""Exact small checks for the three-order supplement to Math Research 399.

Use n=2 and U=E_12. Matrices are integral lifts in coordinates
(1, omega) on each copy of the unramified quadratic ring.
All output rows are reduced according to their own cyclic orders.
"""
from itertools import product
from random import Random


orders = [4] * 4 + [16] * 4 + [64] * 4
dim = len(orders)
indices = range(dim)


def matrix(entry):
    return [[entry(i, j) for j in indices] for i in indices]


def reduce_rows(a):
    return matrix(lambda i, j: a[i][j] % orders[i])


def transpose(a):
    return [list(row) for row in zip(*a)]


def scale(k, a):
    return [[k * x for x in row] for row in a]


def add(*terms):
    return matrix(lambda i, j: sum(a[i][j] for a in terms))


def multiply(a, b):
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def commutator(a, b):
    return add(multiply(a, b), scale(-1, multiply(b, a)))


def block_diagonal(block):
    size = len(block)
    return matrix(lambda i, j: block[i % size][j % size] if i // size == j // size else 0)


def verify_hom(a):
    for i, j in product(indices, repeat=2):
        assert a[i][j] * orders[j] % orders[i] == 0


def image_length(a):
    """Eliminate over Z/64 after embedding the output in (Z/64)^12."""
    verify_hom(a)
    b = [[(64 // order * x) % 64 for x in row] for order, row in zip(orders, a)]
    length = 0
    while b:
        nonzero = [(x & -x, i, j) for i, row in enumerate(b) for j, x in enumerate(row) if x]
        if not nonzero:
            break
        pivot, i, j = min(nonzero)
        first = b.pop(i)
        unit = pow(first[j] // pivot, -1, 64)
        first = [(unit * x) % 64 for x in first]
        assert first[j] == pivot
        length += (64 // pivot).bit_length() - 1
        for row in b:
            factor = row[j] // pivot
            row[:] = [(x - factor * y) % 64 for x, y in zip(row, first)]
            assert row[j] == 0
        # The pivot also divides all other entries in its own row.
        # Column clearing thus leaves exactly the remaining rows and columns.
        for row in b:
            row.pop(j)
    return length


identity = matrix(lambda i, j: int(i == j))
lam = block_diagonal([[0, -1], [1, -1]])
square = multiply(lam, lam)
trace = [[2, -1], [-1, -1]]
trace_inverse = [[-1, 1], [1, 2]]


def skew(t):
    return [[0, 0] + row for row in t] + [[-x for x in row] + [0, 0] for row in t]


gram = block_diagonal(skew(trace))
gram_inverse = scale(-pow(-3, -1, 64), block_diagonal(skew(trace_inverse)))
pairing = matrix(lambda i, j: gram[i][j] * (64 // orders[i]))


def adjoint(a):
    verify_hom(a)
    scaled = matrix(lambda i, j: (a[j][i] * orders[i]) // orders[j])
    return reduce_rows(multiply(gram_inverse, multiply(scaled, gram)))


def project(a):
    mean = add(a, multiply(square, multiply(a, lam)), multiply(lam, multiply(a, square)))
    result = reduce_rows(scale(pow(3, -1, 64), mean))
    alt = add(multiply(a, lam), scale(-1, multiply(square, a)))
    assert reduce_rows(multiply(add(lam, scale(-1, square)), result)) == reduce_rows(alt)
    assert image_length(result) <= 2 * image_length(a)
    return result


def check_alternating(a):
    paired = multiply(pairing, a)
    for i, j in product(indices, repeat=2):
        assert (paired[i][j] + paired[j][i]) % 64 == 0
    assert all(paired[i][i] % 64 == 0 for i in indices)


def example():
    upper = scale(0, identity)
    for i in range(4):
        upper[i][4+i] = 2
        upper[i][8+i] = 1
    for i in range(2):
        upper[4+i][10+i] = 2
    m = reduce_rows(add(lam, upper, adjoint(upper)))
    assert adjoint(m) == m
    for a in [identity, m, add(m, identity)]:
        check_alternating(a)
        assert image_length(a) == 48
    return m


def test(m, a):
    # Start with the first coordinate in each symplectic pair and vary
    # by an arbitrary integral skew-adjoint endomorphism.
    first = matrix(lambda i, j: int(i == j and i % 4 < 2))
    t = reduce_rows(add(first, a, scale(-1, adjoint(a))))
    assert reduce_rows(add(t, adjoint(t))) == identity
    f = project(t)
    assert reduce_rows(add(f, adjoint(f))) == identity
    assert reduce_rows(commutator(f, lam)) == scale(0, identity)
    z = commutator(t, m)
    zf = commutator(f, m)
    assert reduce_rows(zf) == project(z)
    for i, j, e in [(0, 1, 1), (0, 2, 0), (1, 2, 1)]:
        for r in range(4*i, 4*i+4):
            for c in range(4*j, 4*j+4):
                left = sum(f[r][k] * m[k][c] for k in range(4*i, 4*i+4))
                right = sum(m[r][k] * f[k][c] for k in range(4*j, 4*j+4))
                assert (zf[r][c] - left + right) % (2 << e) == 0
    assert image_length(z) > 0


if __name__ == "__main__":
    assert reduce_rows(multiply(gram, gram_inverse)) == identity
    assert add(square, lam, identity) == scale(0, identity)
    m = example()
    rng = Random(399)
    for _ in range(100):
        a = matrix(lambda i, j: rng.randrange(min(orders[i], orders[j])) *
                   max(1, orders[i] // orders[j]))
        test(m, a)
    print("n=2, U=E_12. Orders 4, 16, 64. Lengths of I, M, I+M: 48, 48, 48.")
    print("100 exact checks of the projection, commutator and leading congruences.")
