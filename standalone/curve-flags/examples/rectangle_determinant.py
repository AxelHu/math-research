#!/usr/bin/env python3
"""Independent check of row determinants by finite Cauchy--Binet.

For low ranks this evaluates symmetric functions on a few alphabets.
Powers of q are kept through the stated bound, including extra zeroes.
"""
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, prod

from cyclic_checks import PRIMES
from hall_action import partitions
from rectangle_checks import invariants, predict_at, sign


def states(a, bound, least=0):
    """Index sets of size a with sum at most binomial(a,2)+bound."""
    if a == 0:
        yield ()
        return
    for jump in range(bound//a+1):
        for tail in states(a-1, bound-jump*a, least+jump+1):
            yield (least+jump,)+tail


def determinant(e, d, rank, alphabet, p, limit):
    # Apply omega, so each minor now uses complete functions.
    h = [1]+[0]*(e+rank+limit)
    for x in alphabet:
        for i in range(1, len(h)):
            h[i] = (h[i]+x*h[i-1]) % p
    indices = list(states(rank, limit))
    excess = {i: sum(i)-comb(rank, 2) for i in indices}

    @cache
    def minor(width, rows, cols):
        if any(width+i < j for i, j in zip(rows, cols)):
            return 0
        out = 0
        for perm in permutations(range(rank)):
            diff = [width+rows[i]-cols[u] for i, u in enumerate(perm)]
            if min(diff) >= 0:
                out += sign(perm)*prod(h[i] for i in diff)
        return out % p

    @cache
    def targets(width, rows, remaining):
        return [(cols, value) for cols in indices if excess[cols] <= remaining
                and (value := minor(width, rows, cols))]

    answer = [0]*(limit+1)
    widths = [j*e//d-(j-1)*e//d for j in range(1, d+1)]
    for first in indices:
        layer = {(first, excess[first]): 1}
        for width in widths[:-1]:
            following = Counter()
            for (rows, degree), ways in layer.items():
                for cols, value in targets(width, rows, limit-degree):
                    following[cols, degree+excess[cols]] += ways*value
            layer = following
        for (last, degree), ways in layer.items():
            answer[degree] += ways*minor(widths[-1], last, first)
    for width in range(1, rank+1):
        for i in reversed(range(width, limit+1)):
            answer[i] -= answer[i-width]
    return [x % p for x in answer]


def monomial(shape, alphabet):
    if len(shape) > len(alphabet):
        return 0
    exps = shape+(0,)*(len(alphabet)-len(shape))
    return sum(prod(x**i for x, i in zip(alphabet, perm)) for perm in set(permutations(exps)))


def compare(e, d, a, p):
    tree = [(e, d, [a])]
    data = invariants(tree)
    alphabets = [(2, 3, 5), (1, 1, 1, 1), (1, 2, 1, 3, 2, 1)]
    points = list(range(3, data.height+6))
    models = [predict_at(tree, data, y, p) for y in points]
    for alphabet in alphabets:
        values = {nu: monomial(nu, alphabet) for nu in partitions(data.rank)}
        coeffs = determinant(e, d, a, alphabet, p, data.height+2)
        assert coeffs[-2:] == [0, 0]
        for y, model in zip(points, models):
            expected = sum(sum(model[nu])*z for nu, z in values.items()) % p
            result = sum(c*pow(y, data.height-i, p) for i, c in enumerate(coeffs)) % p
            assert result == expected, (e, d, a, y, alphabet, result, expected)
    return len(alphabets)*len(points)


def main():
    for p in PRIMES:
        total = 0
        for case in [(1, 1, 3), (1, 3, 2), (2, 1, 3), (2, 3, 2),
                     (2, 5, 2), (3, 2, 2), (3, 4, 1), (5, 3, 1), (4, 5, 1)]:
            total += compare(*case, p)
        print('Row determinant, alphabet and point checks', p, total, flush=True)


if __name__ == '__main__':
    main()
