"""Verify the finite projective groups in the exceptional signature proof.

All computations are in prime fields by reduction of integral matrices.
Standard Python 3.8+ suffices. No finite-field or group package is needed.
"""

from collections import Counter
from math import gcd


IDENTITY = (1, 0, 0, 1)
INVERSION = (0, 1, -1, 0)
CERTIFICATES = [
    (11, 5, 6, (3, 8, 0, 0), (2, 3, 3)),
    (23, 6, 11, (9, 8, 6, 0), (2, 3, 4)),
    (59, 2, 28, (15, 20, 0, 24), (2, 3, 5)),
]


def normalize(entries, prime):
    leading = next(value for value in entries if value % prime)
    inverse = pow(leading, -1, prime)
    return tuple(value * inverse % prime for value in entries)


def multiply(left, right, prime):
    a, b, c, d = left
    e, f, g, h = right
    return normalize(
        (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h),
        prime,
    )


def closure(prime, generators):
    matrices = [IDENTITY]
    for matrix in matrices:
        for generator in generators:
            product = multiply(generator, matrix, prime)
            if product not in matrices:
                matrices.append(product)
        if len(matrices) > prime + 1:
            raise ValueError("generated more than p+1 elements")
    return matrices


def element_order(matrix, prime):
    power = IDENTITY
    for exponent in range(1, prime + 2):
        power = multiply(power, matrix, prime)
        if power == IDENTITY:
            return exponent
    raise ValueError("order exceeds the expected group size")


def branch_signature(group_size, counts):
    # Every nonidentity element fixes two points. A point with cyclic
    # stabilizer of order j accounts for phi(i) such incidences for i | j.
    exact = {}
    signature = []
    for order in sorted(counts, reverse=True):
        if order == 1:
            continue
        phi = sum(gcd(j, order) == 1 for j in range(1, order + 1))
        points, remainder = divmod(2 * counts[order], phi)
        if remainder:
            raise ValueError("nonintegral number of points")
        points -= sum(count for j, count in exact.items() if j % order == 0)
        exact[order] = points
        orbits, remainder = divmod(points * order, group_size)
        if points < 0 or remainder:
            raise ValueError("inconsistent stabilizer data")
        signature.extend([order] * orbits)
    return tuple(sorted(signature))


def verify(prime, b, c, expected_counts, expected_signature):
    second = (2, b, c, -1)
    if (-2 - b * c) % prime != 1:
        raise ValueError("second generator is not unimodular")
    group = closure(prime, [INVERSION, second])
    orbit = {normalize((a, c), prime) for a, _, c, _ in group}
    if len(group) != prime + 1 or len(orbit) != len(group):
        raise ValueError("action is not regular")
    counts = Counter(element_order(matrix, prime) for matrix in group)
    signature = branch_signature(len(group), counts)
    actual_counts = tuple(counts[j] for j in range(2, 6))
    if actual_counts != expected_counts or signature != expected_signature:
        raise ValueError("incorrect group certificate")
    print(
        f"p={prime} order={len(group)} orbit={len(orbit)} "
        f"counts={actual_counts} signature={signature}"
    )


if __name__ == "__main__":
    for certificate in CERTIFICATES:
        verify(*certificate)
