"""Exact higher-order test for Section 5 of Pencils and nonreduced components.

Keep this file next to check_pencils.py. Run python3 tools/check_lifts.py with
Python 3.9 or later and the standard library. The calculation constructs
actual polynomial tuples over the proposed transverse Artin algebra,
then substitutes them into the original Jacobian determinant.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb

from check_pencils import SIGNS, Span, add_scaled, derivative, monomial, multiply, power


def independent_indices(length, degree):
    """Square-free nonadjacent monomials a_i1 ... a_iq with indices in [0,L]."""
    for term in combinations(range(length + 1), degree):
        if all(b - a > 1 for a, b in zip(term, term[1:])):
            yield term


@lru_cache(maxsize=None)
def normal_form(length, term):
    """Use the coefficient relations of U(t)^2 to spread the first adjacent pair."""
    if 2 * len(term) > length + 2:
        return {}
    for pos, (a, b) in enumerate(zip(term, term[1:])):
        if b - a > 1:
            continue
        rest = term[:pos] + term[pos + 2:]
        result = {}
        for i in range(max(0, a + b - length), a):
            pair = (i, a + b - i)
            spread = tuple(sorted(rest + pair))
            add_scaled(result, normal_form(length, spread), -2 if a == b else -1)
        return result
    return {term: 1}


def verify_quotient(length):
    """Check the rewriting against all prolongations of the quadrics by elimination."""
    quadrics = []
    for n in range(2 * length + 1):
        relation = defaultdict(int)
        for i in range(max(0, n - length), min(length, n) + 1):
            relation[tuple(sorted((i, n - i)))] += 1
        quadrics.append(relation)
    hilbert = [1, length + 1]
    top = (length + 2) // 2
    for q in range(2, top + 2):
        relations = Span()
        for rest in combinations_with_replacement(range(length + 1), q - 2):
            for quad in quadrics:
                poly = multiply(quad, monomial(*rest))
                reduced = {}
                for term, scalar in poly.items():
                    add_scaled(reduced, normal_form(length, term), scalar)
                assert not reduced
                relations.extend(poly)
        predicted = comb(length + 2 - q, q)
        assert comb(length + q, q) - len(relations) == predicted
        if predicted:
            hilbert.append(predicted)
    return hilbert


def scale(poly, value):
    return {key: value * entry for key, entry in poly.items() if value * entry}


def pencil(d, e):
    x, y, z = [monomial(i) for i in range(3)]
    h0, h1 = power(x, d), power(y, d)
    if d > 1:
        add_scaled(h0, multiply(z, power(y, d - 1)))
        add_scaled(h1, multiply(z, power(x, d - 1)))
    g = z
    if e == 2:
        assert d == 1
        g = multiply(x, y)
        add_scaled(g, power(z, 2), -1)
    forms = (multiply(g, h0, h0), multiply(g, h0, h1), multiply(g, h1, h1))
    return forms, h0, h1


def monomial_lift(d, e, i):
    """Lift t^i to det(h,eta) on z=0 or on the parametrized conic xy=z^2."""
    degree = d + e
    if i <= e * degree:
        entry = 1
    else:
        i -= e * d
        entry = 0
    if e == 1:
        term = (0,) * (degree - i) + (1,) * i
    else:
        term = (0,) * ((2 * degree - i) // 2) + (1,) * (i // 2) + (2,) * (i % 2)
    assert len(term) == degree
    if entry == 1:
        return {}, {term: 1}
    return {term: -1}, {}


def tangent(h0, h1, pair):
    """Derivative of (h0^2,h0*h1,h1^2) along a pair of forms."""
    u, v = pair
    middle = multiply(h0, v)
    add_scaled(middle, multiply(h1, u))
    return scale(multiply(h0, u), 2), middle, scale(multiply(h1, v), 2)


def add_tuple(target, term, triple, scalar=1):
    if term not in target:
        target[term] = ({}, {}, {})
    for row, poly in zip(target[term], triple):
        add_scaled(row, poly, scalar)


def add_product(target, left, right, length, sign=1, degree=None):
    """Multiply two polynomials with coefficients in the finite graded algebra."""
    for i, first in left.items():
        for j, second in right.items():
            if degree is not None and len(i) + len(j) != degree:
                continue
            weights = normal_form(length, tuple(sorted(i + j)))
            if not weights:
                continue
            term = multiply(first, second)
            for key, value in weights.items():
                if key not in target:
                    target[key] = {}
                add_scaled(target[key], term, sign * value)
                if not target[key]:
                    target.pop(key)


def column(tuple_map, j):
    return {term: triple[j] for term, triple in tuple_map.items() if triple[j]}


def cone_equation(tuple_map, length, degree=None):
    result = {}
    add_product(result, column(tuple_map, 0), column(tuple_map, 2), length, degree=degree)
    add_product(result, column(tuple_map, 1), column(tuple_map, 1), length, -1, degree)
    return result


def mixed_equation(first, correction, length):
    result = {}
    add_product(result, column(first, 0), column(correction, 2), length)
    add_product(result, column(first, 2), column(correction, 0), length)
    add_product(result, column(first, 1), column(correction, 1), length, -2)
    return result


def determinant(tuple_map, length):
    jac = [[{key: derivative(p, variable) for key, p in column(tuple_map, i).items()}
            for variable in range(3)] for i in range(3)]
    result = {}
    for perm, sign in SIGNS:
        product = {(): {(): 1}}
        for i, col in enumerate(perm):
            next_product = {}
            add_product(next_product, product, jac[i][col], length)
            product = next_product
        for term, row in product.items():
            if term not in result:
                result[term] = {}
            add_scaled(result[term], row, sign)
            if not result[term]:
                result.pop(term)
    return result


def linear_span(forms, degree):
    """Derivative of Y0*Y2-Y1^2 at the reduced tuple, with lifts."""
    linear = Span()
    for row, cofactor in enumerate([forms[2], scale(forms[1], -2), forms[0]]):
        for term in combinations_with_replacement(range(3), degree):
            linear.extend(multiply(cofactor, monomial(*term)), {(row, term): 1})
    return linear


def obstruction(residual, linear):
    result = {}
    for key, poly in residual.items():
        for term, value in linear.reduce(poly).items():
            result[key, term] = value
    return result


def construct(d, e):
    """Build the lift degree by degree by row elimination over Q."""
    length = e * (2 * d + e)
    hilbert = verify_quotient(length)
    forms, h0, h1 = pencil(d, e)
    tangents = [tangent(h0, h1, monomial_lift(d, e, i)) for i in range(length + 1)]
    first = {(i,): vector for i, vector in enumerate(tangents)}
    solution = {(): forms, **{key: tuple(dict(p) for p in row) for key, row in first.items()}}
    linear = linear_span(forms, 2 * d + e)
    assert not cone_equation(solution, length, 1)
    adjustments = []
    for q in range(2, len(hilbert)):
        residual = cone_equation(solution, length, q)
        obstruction_vector = obstruction(residual, linear)
        adjustments.append(len(obstruction_vector))
        if obstruction_vector:
            assert q > 2
            polar = Span()
            for key in independent_indices(length, q - 1):
                for j, vector in enumerate(tangents):
                    mixed = mixed_equation(first, {key: vector}, length)
                    polar.extend(obstruction(mixed, linear), {(key, j): 1})
            lifts = {}
            remaining = polar.reduce(obstruction_vector, lifts)
            assert not remaining, (d, e, q, "no correction found", len(remaining))
            for (key, j), value in lifts.items():
                add_tuple(solution, key, tangents[j], value)
            residual = cone_equation(solution, length, q)
        for key, poly in residual.items():
            lifts = {}
            remaining = linear.reduce(poly, lifts)
            assert not remaining, (d, e, q, "linear obstruction", remaining)
            triple = ({}, {}, {})
            for (row, term), value in lifts.items():
                triple[row][term] = value
            add_tuple(solution, key, triple)
        assert not cone_equation(solution, length, q)
    assert not cone_equation(solution, length)
    assert not determinant(solution, length)
    print(f"d={d}, s=2, e={e}, D={2*d+e}, H={hilbert}, length={sum(hilbert)}, "
          f"nonzero entries before changes of coordinates={adjustments}")


if __name__ == "__main__":
    for case in [(1, 1), (2, 1), (3, 1), (1, 2)]:
        construct(*case)
    print("All lifted cone equations and Jacobian determinants vanish.")
