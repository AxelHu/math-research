#!/usr/bin/env python3
"""Exact finite tests for the Clifford identity, including two singular pairs."""

from fractions import Fraction
from itertools import product

ONE = Fraction(1)
TIME = 1 << 7
VOLUME = (1 << 8) - 1


def basis(index):
    return {1 << index: ONE}


def combine(terms):
    result = {}
    for key, val in terms:
        result[key] = result.get(key, 0) + val
    return {key: val for key, val in result.items() if val}


def multiply(left, right):
    terms = []
    for a, x in left.items():
        for b, y in right.items():
            swaps = int(bool(a & b & TIME))
            for i in range(8):
                if a & (1 << i):
                    swaps += (b & ((1 << i) - 1)).bit_count()
            terms.append((a ^ b, (-1) ** swaps * x * y))
    return combine(terms)


def times(*factors):
    result = {0: ONE}
    for item in factors:
        result = multiply(result, item)
    return result


def subtract(left, right):
    return combine([*left.items(), *((i, -x) for i, x in right.items())])


def spin_lift(planes):
    lift = inverse = {0: ONE}
    for i, j in planes:
        assert 0 <= i < j < 8
        mask = (1 << i) | (1 << j)
        if j == 7:
            scalar, bivector = Fraction(5, 4), Fraction(3, 4)
        else:
            scalar, bivector = Fraction(3, 5), Fraction(4, 5)
        lift = times(lift, {0: scalar, mask: bivector})
        inverse = times({0: scalar, mask: -bivector}, inverse)
    assert multiply(lift, inverse) == {0: ONE}
    return lift, inverse


def action(lift, inverse):
    columns = [times(lift, basis(i), inverse) for i in range(8)]
    for col in columns:
        assert all(mask.bit_count() == 1 for mask in col)
    for i, j in product(range(8), repeat=2):
        value = sum(
            (-1 if k == 7 else 1) * columns[i].get(1 << k, 0) * columns[j].get(1 << k, 0)
            for k in range(8)
        )
        assert value == (1 if i == j < 7 else -1 if i == j == 7 else 0)
    return columns


def determinant(columns):
    # Transposing has no effect on the determinant.
    matrix = [[col.get(1 << i, Fraction(0)) for i in range(8)] for col in columns]
    answer = ONE
    for i in range(8):
        pivot = next((j for j in range(i, 8) if matrix[j][i]), None)
        if pivot is None:
            return Fraction(0)
        if i != pivot:
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            answer *= -1
        answer *= matrix[i][i]
        for j in range(i + 1, 8):
            ratio = matrix[j][i] / matrix[i][i]
            for k in range(i, 8):
                matrix[j][k] -= ratio * matrix[i][k]
    return answer


def check_pair(left, right):
    a, a_inv = spin_lift(left)
    b, b_inv = spin_lift(right)
    A = action(a, a_inv)
    B = action(b, b_inv)
    assert determinant(A) == determinant(B) == 1
    relative = action(times(a, b_inv), times(b, a_inv))
    # A power trace of modulus above the dimension forces spectral radius above one.
    second_trace = sum(
        relative[i].get(1 << j, 0) * relative[j].get(1 << i, 0)
        for i, j in product(range(8), repeat=2)
    )
    assert abs(second_trace) > 8
    difference = [subtract(x, y) for x, y in zip(A, B)]
    # Complex supertrace is the top coefficient times a fixed choice of ±16i.
    omega = times(a, b_inv).get(VOLUME, 0)
    for i, j in product(range(8), repeat=2):
        lhs = times(a, basis(j), b_inv, difference[i]).get(VOLUME, 0)
        metric = 1 if i == j < 7 else -1 if i == j == 7 else 0
        assert lhs == -2 * metric * omega
    assert determinant(difference) == -256 * omega**2
    return omega


def check_exponents():
    D = Fraction(23, 4)
    p = Fraction(31, 10)
    tau = Fraction(1, 100)
    alpha = Fraction(1, 12)
    m = 200
    b = (D - 1) / p
    exponent = (1 - b + (1 + tau) * (6 - D)) / 2
    assert p > 3 and 1 < b < 2
    assert max(exponent, 1 - m * tau) < -alpha * (1 + 1 / p)
    assert alpha < (2 * D - 11) / 4
    print("frequency exponents", D, p, tau, m, exponent, "PASS")


def main():
    if not __debug__:
        raise RuntimeError("The checks require normal Python assertion handling")
    rotations = [(0, 1), (2, 3), (4, 5), (6, 7)]
    mixed = [(2, 7), (1, 3), (4, 6), (0, 5)]
    cases = [
        (rotations, []),
        (rotations, mixed),
        (rotations + [(0, 7)], mixed + [(2, 3), (5, 7)]),
        ([(0, 1), (2, 7)], [(1, 3)]),
    ]
    expected = [Fraction(48, 125), 0, Fraction(-1593, 5000), 0]
    for index, case in enumerate(cases):
        top = check_pair(*case)
        assert top == expected[index]
        print("pair", index, "top coefficient", top, "64 entries, hyperbolicity and determinant PASS")
    check_exponents()


if __name__ == "__main__":
    main()
