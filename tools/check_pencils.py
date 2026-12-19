"""Finite checks for Pencils and nonreduced components of the rank-two Jacobian scheme.

Run with Python 3.9 or later and the standard library:
    python3 tools/check_pencils.py

All arithmetic is exact. Starting from the 3-by-3 Jacobian minors, the code
computes the linearized equations, their full kernel and their quadratic terms
modulo the linearized image. The sample calculations do not prove genericity.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


if not __debug__:
    raise SystemExit("Please run without -O so all mathematical checks are enabled.")


def add_scaled(target, source, scalar=1):
    """In-place addition in a sparse vector or polynomial."""
    for key, value in source.items():
        result = target.get(key, 0) + scalar * value
        if result:
            target[key] = result
        else:
            target.pop(key, None)


def normalize(vector, pivot):
    return {key: Fraction(value, pivot) for key, value in vector.items()}


class Span:
    """Sparse column elimination over Q, optionally tracking preimages."""

    def __init__(self):
        self.basis = {}

    def reduce(self, vector, preimage=None):
        remainder = dict(vector)
        for key in sorted(self.basis):
            if key not in remainder:
                continue
            column, lift = self.basis[key]
            scalar = remainder[key]
            add_scaled(remainder, column, -scalar)
            if preimage is not None:
                add_scaled(preimage, lift, -scalar)
        return remainder

    def extend(self, vector, preimage=None):
        remainder = self.reduce(vector, preimage)
        if not remainder:
            return False
        key = min(remainder)
        pivot = remainder[key]
        lift = normalize(preimage, pivot) if preimage is not None else {}
        self.basis[key] = normalize(remainder, pivot), lift
        return True

    def __len__(self):
        return len(self.basis)


def monomial(*indices):
    return {tuple(sorted(indices)): 1}


def multiply(*factors):
    """A monomial is a sorted tuple of variable indices, with repetitions."""
    result = {(): 1}
    for factor in factors:
        next_result = defaultdict(int)
        for left, a in result.items():
            for right, b in factor.items():
                next_result[tuple(sorted(left + right))] += a * b
        result = {key: value for key, value in next_result.items() if value}
    return result


def power(poly, n):
    return multiply(*([poly] * n))


def derivative(poly, variable):
    result = {}
    for indices, value in poly.items():
        exponent = indices.count(variable)
        if exponent:
            pos = indices.index(variable)
            result[indices[:pos] + indices[pos + 1:]] = exponent * value
    return result


def jacobian(forms, v):
    return [[derivative(form, j) for j in range(v)] for form in forms]


SIGNS = []
for perm in permutations(range(3)):
    inversions = sum(i > j for i, j in combinations(perm, 2))
    SIGNS.append((perm, (-1) ** inversions))


def minor_coefficients(base, replacements):
    """All coefficients of minors with specified rows replaced.

    Minors missing a replaced row contribute zero to that variation.
    """
    result = {}
    for rows in combinations(range(len(base)), 3):
        if not all(i in rows for i in replacements):
            continue
        matrix = [replacements.get(i, base[i]) for i in rows]
        for columns in combinations(range(len(base[0])), 3):
            determinant = {}
            for perm, sign in SIGNS:
                term = multiply(*(matrix[i][columns[perm[i]]] for i in range(3)))
                add_scaled(determinant, term, sign)
            for key, value in determinant.items():
                result[rows, columns, key] = value
    return result


def tangent_kernel(forms, v, degree):
    """Calculate the kernel and image of the derivative of the coefficient equations."""
    base = jacobian(forms, v)
    assert not minor_coefficients(base, {}), "input is outside the rank-two locus"
    image = Span()
    kernel = []
    for row in range(len(forms)):
        for term in combinations_with_replacement(range(v), degree):
            variation = [derivative({term: 1}, j) for j in range(v)]
            column = minor_coefficients(base, {row: variation})
            lift = {(row, term): 1}
            if not image.extend(column, lift):
                vector = [{} for _ in forms]
                for (output, indices), coefficient in lift.items():
                    vector[output][indices] = coefficient
                kernel.append(jacobian(vector, v))
    assert len(kernel) + len(image) == len(forms) * comb(v + degree - 1, degree)
    return base, image, kernel


def quadratic_system(base, image, kernel):
    """Coefficient equations through order two after elimination of the linear terms."""
    relations = defaultdict(dict)
    support = [[i for i, row in enumerate(g) if any(row)] for g in kernel]
    for a, b in combinations_with_replacement(range(len(kernel)), 2):
        column = {}
        for i in support[a]:
            for j in support[b]:
                if i == j or (a == b and i > j):
                    continue
                replacement = {i: kernel[a][i], j: kernel[b][j]}
                add_scaled(column, minor_coefficients(base, replacement))
        for equation, scalar in image.reduce(column).items():
            relations[equation][a, b] = scalar
    return relations


def transverse_quadrics(relations, tangent_dimension):
    """Find a complement to the common radical of all quadratic forms."""
    polar_columns = [{} for _ in range(tangent_dimension)]
    for key, form in relations.items():
        for (i, j), value in form.items():
            polar_columns[i][key, j] = value * (2 if i == j else 1)
            if i != j:
                polar_columns[j][key, i] = value
    polar_image = Span()
    active = [i for i, column in enumerate(polar_columns) if polar_image.extend(column)]
    active_set = set(active)
    quadrics = Span()
    cubics = Span()
    for form in relations.values():
        normal = {pair: value for pair, value in form.items()
                  if pair[0] in active_set and pair[1] in active_set}
        if quadrics.extend(normal):
            for i in active:
                cubics.extend(multiply(normal, monomial(i)))
    return len(active), len(quadrics), len(cubics)


def binary_map(h0, h1, s, k):
    """Base-point-free examples, with a generically one-to-one parametrization."""
    if s == 1:
        forms = [h0, h1]
    elif s == 2:
        forms = [power(h0, 2), multiply(h0, h1), power(h1, 2)]
    else:
        middle = multiply(power(h0, s - 1), h1)
        add_scaled(middle, multiply(h0, power(h1, s - 1)))
        forms = [power(h0, s), middle, power(h1, s)]
    return forms + [{} for _ in range(k - len(forms))]


def example(v, k, d, s, e):
    x, y, z = (monomial(i) for i in range(3))
    h0, h1 = power(x, d), power(y, d)
    if d > 1:
        add_scaled(h0, multiply(z, power(y, d - 1)))
        add_scaled(h1, multiply(z, power(x, d - 1)))
    g = power(z, e)
    if e > 1:
        add_scaled(g, multiply(y, power(x, e - 1)), 2)
    return [multiply(g, row) for row in binary_map(h0, h1, s, k)]


def check_sample(v, k, d, s, e):
    def m(j):
        return comb(v + j - 1, j) if j >= 0 else 0

    def mbar(j):
        return m(j) - m(j - e)

    degree = d * s + e
    component = 2 * m(d) + m(e) - 5 + k * (s + 1)
    predicted_tangent = 2 * m(d + e) + k * (s + 1) - 4
    forms = example(v, k, d, s, e)
    base, image, kernel = tangent_kernel(forms, v, degree)
    assert len(kernel) == predicted_tangent, (v, k, d, s, e, len(kernel), predicted_tangent)
    relations = quadratic_system(base, image, kernel)
    normal, quad_rank, cubic_rank = transverse_quadrics(relations, len(kernel))
    assert normal == predicted_tangent - component
    assert quad_rank == 3 * mbar(2 * e + 2 * d) - 2 * mbar(2 * e + d)
    hilbert2 = comb(normal + 1, 2) - quad_rank
    cubic_bound = comb(normal + 2, 3) - cubic_rank
    if (v, d, e) == (3, 1, 1):
        assert (normal, hilbert2, cubic_bound) == (4, 3, 0)
    print(f"  v={v}, k={k}, D={degree}, (d,s,e)={(d,s,e)}   "
          f"component={component}, tangent={len(kernel)}, "
          f"H[0:3]={(1,normal,hilbert2)}, H[3] <= {cubic_bound}")


def check_endpoints():
    tested = 0
    for v, degree, k in product(range(3, 12), range(2, 25), range(3, 17)):
        def m(j):
            return comb(v + j - 1, j)

        a = 2 * m(degree) + 2 * k - 4
        b = 2 * v + k * (degree + 1) - 4
        for s in range(2, degree):
            for d in range(1, degree // s + 1):
                e = degree - d * s
                dimension = 2 * m(d) + m(e) - 5 + k * (s + 1)
                assert (degree - 1) * dimension < (degree - s) * a + (s - 1) * b
                delta = 2 * (m(d + e) - m(d)) - m(e) + 1
                assert (delta > 0) == (e > 0)
                tested += 1
    print("Intermediate component comparisons", tested)


if __name__ == "__main__":
    check_endpoints()
    print("Exact row elimination on the Jacobian minor coefficient equations over Q")
    for data in [
        (3, 4, 3, 1, 0),
        (3, 4, 1, 3, 0),
        (3, 4, 1, 2, 1),
        (3, 3, 1, 2, 1),
        (3, 3, 1, 3, 1),
        (3, 3, 1, 2, 2),
        (3, 3, 2, 2, 1),
        (4, 3, 1, 2, 1),
    ]:
        check_sample(*data)
    print("All checks passed.")
