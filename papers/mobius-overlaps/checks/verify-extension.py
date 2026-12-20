"""Exact checks for the two small-rank arguments in the intrinsic extension."""
from itertools import combinations, permutations, product
from math import log2

from sympy import Matrix, eye, Rational


def exterior_square(matrix):
    pairs = list(combinations(range(matrix.rows), 2))
    return Matrix([
        [
            matrix[i, a] * matrix[j, b] - matrix[i, b] * matrix[j, a]
            for a, b in pairs
        ]
        for i, j in pairs
    ])


def signed_permutations(dimension):
    for assignment in permutations(range(dimension)):
        for signs in product((-1, 1), repeat=dimension):
            matrix = Matrix.zeros(dimension)
            for source, target in enumerate(assignment):
                matrix[target, source] = signs[source]
            if matrix.det() == 1:
                yield matrix


def check_adjoint():
    for dimension, expected in [(3, 9), (4, 18)]:
        rows = []
        for matrix in signed_permutations(dimension):
            square = exterior_square(matrix)
            rows.append(list(square))
        rank = Matrix(rows).rank()
        assert rank == expected
        print("SO", dimension, "signed permutations", len(rows), "exterior span rank", rank)

    boost = eye(4)
    boost[0, 0] = boost[3, 3] = Rational(5, 3)
    boost[0, 3] = boost[3, 0] = Rational(4, 3)
    transverse = eye(4)
    transverse[1, 1] = transverse[2, 2] = Rational(3, 5)
    transverse[1, 2] = -Rational(4, 5)
    transverse[2, 1] = Rational(4, 5)
    form = eye(4)
    form[3, 3] = -1
    for matrix in [boost, boost * transverse]:
        assert matrix.T * form * matrix == form
        assert matrix.det() == 1
        adjoint = exterior_square(matrix)
        ranks = [(adjoint**n - eye(6)).rank() for n in range(1, 17)]
        assert set(ranks) == {4}
        print("adjoint powers minus identity", ranks)


def multiply(left, right):
    columns = tuple(zip(*right))
    return tuple(
        tuple(sum(x * y for x, y in zip(row, column)) for column in columns)
        for row in left
    )


def check_normal_example():
    u = Matrix([[5, 0, 0], [0, 3, -4], [0, 4, 3]])
    v = Matrix([[3, 0, 4], [0, 5, 0], [-4, 0, 3]])
    for matrix in (u, v):
        assert matrix.det() == 125
        assert matrix.T * matrix == 25 * eye(3)
    columns = Matrix([[0, 3], [3, 0], [4, 1]])
    rows = Matrix([[0, 1, 2], [1, 0, 3]])
    for i, matrix in enumerate((u, v)):
        assert (matrix - columns[:, i] * rows[i, :]) % 5 == Matrix.zeros(3)
    pairings = (rows * columns) % 5
    assert all(value != 0 for value in pairings)
    assert columns[:2, :].det() % 5 != 0
    print("pairings mod 5", pairings)
    generators = [tuple(tuple(map(int, row)) for row in m.tolist()) for m in (u, v)]
    spellings = {((1, 0, 0), (0, 1, 0), (0, 0, 1))}
    for n in range(1, 15):
        spellings = {multiply(a, w) for a in generators for w in spellings}
        assert len(spellings) == 2**n
    print("all normal counts through", n, "ending with", len(spellings))
    assert 25 < 9**2
    print("restricted upper", 1 / log2(9), "full lower", 2 / log2(25))


if __name__ == "__main__":
    check_adjoint()
    check_normal_example()
