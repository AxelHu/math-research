"""First-jet computations in sizes 12 and 8 for the local-ring tests.

Only arithmetic over F_2 and one exact division of an even matrix
are used. A matrix is a dictionary from one-based positions to integers.
A tuple over the dual numbers is its constant triple followed by its
epsilon triple. Bit positions in elimination start at zero.
"""

from itertools import combinations, product

from jets import QUOT, add, bracket, derivative, hilbert, multiply, pair, unpack


ZERO = ({}, {}, {})


class Span:
    """Column reduction with a record of the input combination."""

    def __init__(self):
        self.columns = {}

    def insert(self, column, tag=0):
        while column:
            pivot = column.bit_length() - 1
            if pivot not in self.columns:
                self.columns[pivot] = (column, tag)
                return None
            value, source = self.columns[pivot]
            column ^= value
            tag ^= source
        return tag

    def __len__(self):
        return len(self.columns)


def pack(n, matrices):
    column = 0
    for i, matrix in enumerate(matrices):
        for (a, b), value in matrix.items():
            if value % 2:
                column |= 1 << ((i*n + a-1)*n + b-1)
    return column


def basis_unit(n, pos, width):
    slot, entry = divmod(pos, n*n)
    row, col = divmod(entry, n)
    basis = [{} for _ in range(width)]
    basis[slot][row+1, col+1] = 1
    return tuple(basis)


def vector(n, column, width):
    matrices = [{} for _ in range(width)]
    while column:
        pos = column.bit_length() - 1
        slot, entry = divmod(pos, n*n)
        row, col = divmod(entry, n)
        matrices[slot][row+1, col+1] = 1
        column ^= 1 << pos
    return tuple(matrices)


def combine(first, second):
    return tuple(add(x, y) for x, y in zip(first, second))


def scale(mat, triple):
    return tuple(multiply(mat, x) for x in triple)


def adjoint(mat, triple):
    return tuple(bracket(mat, x) for x in triple)


def tangent_map(base, u):
    t, v = base
    constant = derivative(t, u[:3])
    if len(u) == 3:
        return constant
    return constant + combine(derivative(t, u[3:]), derivative(v, u[:3]))


def tangent_basis(n, base, dual):
    """Compute the tangent space modulo all infinitesimal conjugations."""
    t, v = base
    width = 6 if dual else 3
    orbit = Span()
    for i in range(n*n):
        h, = basis_unit(n, i, 1)
        u = adjoint(h, t)
        coords = u + adjoint(h, v) if dual else u
        assert not pack(n, tangent_map(base, coords))
        orbit.insert(pack(n, coords))
        if dual:
            orbit.insert(pack(n, ZERO + u))

    orbit_dim = len(orbit)
    images = Span()
    basis = []
    for i in range(width*n*n):
        u = basis_unit(n, i, width)
        rel = images.insert(pack(n, tangent_map(base, u)), 1 << i)
        if rel is not None and orbit.insert(rel) is None:
            vec = vector(n, rel, width)
            assert not pack(n, tangent_map(base, vec))
            basis.append(vec)
    assert len(images) + len(basis) + orbit_dim == width*n*n
    return basis, images


def square(u):
    first = tuple(bracket(u[i], u[j]) for i, j in [(1, 2), (2, 0), (0, 1)])
    return first + derivative(u[:3], u[3:])


def coefficient(a, b):
    """Coefficient of epsilon in the trace pairing."""
    return sum(pair(x, y) for x, y in zip(a, b[3:] + b[:3])) % 2


def functional(entry, basis):
    return sum(coefficient(entry, u) << i for i, u in enumerate(basis))


def weighted(base, powers, g):
    """Left multiply by a monomial evaluated on T + epsilon V."""
    t, v = base
    a, b = g[:3], g[3:]
    for i, power in enumerate(powers):
        for _ in range(power):
            a, b = scale(t[i], a), combine(scale(v[i], a), scale(t[i], b))
    return a + b

def coordinate_dimension(n, base, ordinary):
    t, v = base
    axes = (("", "y", "z", "x", "yy", "yz", "zz"), ("",), ("", "y"))
    span = Span()
    for i in range(n*n):
        h, = basis_unit(n, i, 1)
        span.insert(pack(n, adjoint(h, t)))
    orbit = len(span)
    eye = {(i, i): 1 for i in range(1, n+1)}
    for j, words in enumerate(axes):
        for word in words:
            op = eye
            for symbol in word:
                op = multiply(t["xyz".index(symbol)], op)
            u = list(ZERO)
            u[j] = op
            assert not pack(n, derivative(t, u))
            assert span.insert(pack(n, u)) is None
    assert len(span) - orbit == 10
    assert span.insert(pack(n, v)) is None
    assert orbit + len(ordinary) == 3*n*n - 254


def check(data):
    n, _, top, lower = data
    t = tuple(unpack(n, top))
    v = tuple(unpack(n, lower))
    base = t, v
    ordinary, boundaries = tangent_basis(n, base, False)
    tangent, jet_boundaries = tangent_basis(n, base, True)
    h, j = len(ordinary), len(tangent)
    polar_rank = len(jet_boundaries) - 2*len(boundaries)
    assert (h, j, polar_rank) == {12: (46, 58, 34), 8: (35, 44, 20)}[n]
    assert not pack(n, tangent_map(base, v + ZERO))

    # The class of the arithmetic error, and the two possible
    # coefficients of the primary obstruction on the radical.
    even = derivative(t, v)
    assert not pack(n, even)
    error = ZERO + tuple({p: c//2 for p, c in a.items()} for a in even)
    rho = functional(error, tangent)
    assert coefficient(error, v + ZERO) == 1
    principal = square(v + ZERO)
    assert rho and functional(principal, tangent)

    # Check the polar coefficients individually, also over extensions.
    for i, j0 in combinations(range(j), 2):
        g = tangent_map((tangent[i][:3], tangent[i][3:]), tangent[j0])
        assert jet_boundaries.insert(pack(n, g)) is not None

    extra = Span()
    other = None
    for u in tangent:
        g = square(u)
        if coefficient(error, u):
            g = combine(g, principal)
        if extra.insert(functional(g, tangent)) is None:
            other = g
    assert len(extra) == (1 if n == 12 else 0)
    independent = [principal]
    if other is not None:
        independent.append(other)
        coordinate_dimension(n, base, ordinary)
    for g in independent:
        assert boundaries.insert(pack(n, g[:3])) is None

    # All nonzero weighted primary obstructions are independent.
    weights = Span()
    for powers in product(range(2), repeat=3):
        for index, g in enumerate(independent):
            result = functional(weighted(base, powers, g), tangent)
            if index == 1 and sum(powers) >= 2:
                assert result == 0
            else:
                assert weights.insert(result) is None
            if n == 12 and index == 0 and powers == (1, 1, 1):
                assert result == rho
    assert len(weights) == n
    extra_error = weights.insert(rho) is None
    assert extra_error == (n == 8)
    print(f"n={n} Ext1={h} jet={j} radical={h-polar_rank} polar=0 "
          f"squares={len(independent)} weighted={n} extra_error={extra_error}")


if __name__ == "__main__":
    check(hilbert())
    check(QUOT)
