#!/usr/bin/env python3
"""Finite checks for Exterior lifting and the last transverse degree.

Run with Python 3.10+ and no dependencies. The proofs use no finite check.
The finite-field example checks evaluations only, not the Jacobian lift.
"""

from itertools import combinations
from math import comb, gcd


def exterior_product(left, right):
    """Bit masks represent increasing exterior basis monomials."""
    if left & right:
        return 0, 0
    product = left | right
    inversions = 0
    while right:
        first = right & -right
        right ^= first
        inversions += (left // first).bit_count()
    return product, (-1) ** inversions


def basis(dimension, degree):
    for positions in combinations(range(dimension), degree):
        yield sum(1 << bit for bit in positions)


def sparse_rank(columns):
    """Exact elimination for the singleton and two-entry columns below."""
    pivots = {}
    for source in columns:
        column = source.copy()
        while column:
            pivot = min(column)
            value = column[pivot]
            if pivot not in pivots:
                assert abs(value) == 1
                pivots[pivot] = {row: value * c for row, c in column.items()}
                break
            for row, c in pivots[pivot].items():
                change = column.get(row, 0) - value * c
                if change:
                    column[row] = change
                else:
                    column.pop(row, None)
    return len(pivots)


def check_variation(dimension, degree):
    """Check the two arrows of the variation sequence with F=e0, G=e1."""
    first, second = 1, 2
    derivative = {}
    for monomial in basis(dimension, degree - 1):
        derivative[0, monomial] = exterior_product(monomial, second)
        derivative[1, monomial] = exterior_product(first, monomial)
    image = {result for result, sign in derivative.values() if sign}
    annihilator = {u for u in basis(dimension, degree) if u & (first | second)}
    assert image == annihilator

    trace_free = []
    for coefficient in basis(dimension, degree - 2):
        # Images of the two off-diagonal matrices and diag(1,-1).
        for entries in ([(0, second, 1)], [(1, first, 1)],
                        [(0, first, 1), (1, second, -1)]):
            column = {}
            composite = {}
            for row, variable, multiplier in entries:
                product, sign = exterior_product(coefficient, variable)
                if not sign:
                    continue
                column[row, product] = sign * multiplier
                result, factor = derivative[row, product]
                composite[result] = composite.get(result, 0) + sign * multiplier * factor
            assert not any(composite.values())
            trace_free.append(column)
    assert sparse_rank(trace_free) + len(image) == len(derivative)
    assert len(image) == comb(dimension, degree) - comb(dimension - 2, degree)


def add_row(echelon, row, prime):
    """Append a row to a normalized echelon basis over the prime field."""
    for index in range(len(row)):
        value = row[index]
        if not value:
            continue
        if index not in echelon:
            inverse = pow(value, -1, prime)
            echelon[index] = [(entry * inverse) % prime for entry in row]
            return
        earlier = echelon[index]
        row = [(a - value * b) % prime for a, b in zip(row, earlier)]


def evaluation_rows(x, y, prime):
    """Evaluate Omega^1(8) at (x:y:1) in its first two coordinates.

    Use (-z,0,x), (0,-z,y) times degree six forms and (-y,x,0)
    times binary degree six forms. The unique Koszul syzygy removes
    precisely the multiples of z from the third coefficient.
    """
    forms = [pow(x, i, prime) * pow(y, j, prime) % prime
             for i in range(7) for j in range(7 - i)]
    binary = [pow(x, i, prime) * pow(y, 6 - i, prime) % prime
              for i in range(7)]
    zeros = [0] * len(forms)
    negative = [-value % prime for value in forms]
    return (negative + zeros + [-y * value % prime for value in binary],
            zeros + negative + [x * value % prime for value in binary])


def one_dimensional_kernel(echelon, prime):
    """A nonzero right kernel vector of a full-rank 62 by 63 matrix."""
    assert len(echelon) == 62
    vector = [0] * 63
    for index in reversed(range(63)):
        if index not in echelon:
            vector[index] = 1
            continue
        row = echelon[index]
        vector[index] = -sum(a * b for a, b in zip(row, vector)) % prime
    return vector


def check_degree_eleven():
    """Exhibit 63 independent kernel lines of 31-point evaluations."""
    prime = 131
    assert gcd(11, prime - 1) == 1
    inverse = pow(11, -1, prime - 1)
    points = []
    for x in range(prime):
        y = pow(1 - pow(x, 11, prime), inverse, prime)
        assert (x**11 + y**11 - 1) % prime == 0
        points.append(evaluation_rows(x, y, prime))

    kernels = {}
    full_rank = 0
    for start in range(prime):
        indices = [(start + j) % prime for j in range(31)]
        rows = [row for i in indices for row in points[i]]
        echelon = {}
        for row in rows:
            add_row(echelon, row, prime)
        if len(echelon) < 62:
            continue
        full_rank += 1
        vector = one_dimensional_kernel(echelon, prime)
        assert all(sum(a * b for a, b in zip(row, vector)) % prime == 0
                   for row in rows)
        add_row(kernels, vector, prime)
        if len(kernels) == 63:
            break
    assert len(kernels) == 63
    print(f"F_{prime}, x^11+y^11=z^11, Omega^1(8), q=31")
    print(f"{start + 1} tuples, {full_rank} full ranks, kernel span {len(kernels)}")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active.")
    checks = 0
    for dimension in range(2, 13):
        for degree in range(2, dimension + 1, 2):
            check_variation(dimension, degree)
            checks += 1
    print(f"Exterior variation sequence: {checks} exact checks")
    check_degree_eleven()


if __name__ == "__main__":
    main()
