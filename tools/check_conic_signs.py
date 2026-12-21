"""Check the two signs for every one-change wiring on fixed five-site sets.

Run python3 -B tools/check_conic_signs.py. Only the Python standard library is needed.
Permutations send inputs to outputs, as in the paper.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt, prod


I = range(3)
J = range(5)
LABEL = [tuple((i-h) % 3 for i in I) for h in I]
LABEL += [tuple((h-i) % 3 for i in I) for h in I]


def graphs():
    for common in J:
        others = [i for i in J if i != common]
        for second in others[1:]:
            a, b = others[0], second
            c, d = [i for i in others if i not in (a, b)]
            yield [(common, i) for i in others] + [(a, b), (c, d)]


def positive_count(sign):
    return sum(prod(sign[min(i, j), max(i, j)] for i, j in edges) == 1
               for edges in graphs())


def formal_signs():
    counts = Counter()
    for bits in product((1, -1), repeat=5):
        sign = dict.fromkeys(combinations(J, 2), 1)
        sign.update(zip(((1, 3), (1, 4), (2, 3), (2, 4), (3, 4)), bits))
        k = positive_count(sign)
        assert (k == 15) == all(bit == 1 for bit in bits)
        counts[k] += 1
    assert counts == {6: 10, 7: 15, 10: 6, 15: 1}
    print("Formal patterns", sorted(counts.items()))


def quadratic_character(a, p):
    t = pow(a, (p-1)//2, p)
    assert t in (1, p-1)
    return 1 if t == 1 else -1


def bracket(x, y):
    s, t = x
    u, v = y
    return s*v - t*u


def cyclic(points):
    x, y, z = points
    return bracket(x, y)*bracket(y, z)*bracket(z, x)


def kernel_generator(equations, p):
    """Compute a basis of the quotient by setting the last output row to zero."""
    matrix = [list(row) for row in equations]
    pivots = []
    for j in range(15):
        r = len(pivots)
        for k in range(r, len(matrix)):
            if matrix[k][j] % p:
                matrix[r], matrix[k] = matrix[k], matrix[r]
                break
        else:
            continue
        d = pow(matrix[r][j], -1, p)
        pivot = matrix[r] = [x*d % p for x in matrix[r]]
        for k, row in enumerate(matrix):
            if k != r and row[j] % p:
                matrix[k] = [(x - row[j]*y) % p for x, y in zip(row, pivot)]
        pivots.append(j)
    assert len(pivots) == 14
    j, = set(range(15)) - set(pivots)
    solution = [0]*18
    solution[j] = 1
    for row, i in zip(matrix, pivots):
        solution[i] = -row[j] % p
    assert all(sum(a*b for a, b in zip(row, solution)) % p == 0 for row in equations)
    return solution


def constraints(point, permutation):
    """All three equations for a matching, retaining every coefficient of X."""
    a, b = point
    form = [a*a, a*b, b*b]
    rows = []
    for i, j in enumerate(permutation):
        row = [0]*18
        row[3*i:3*i+3] = form
        row[9+3*j:12+3*j] = [-t for t in form]
        rows.append(row[:15])
    return rows


def verify(p, sites, expected=None):
    points = [(0, 1) if t is None else (1, t) for t in sites]
    assert len(set(points)) == len(points) == 5
    blocks = [[constraints(x, h) for h in LABEL] for x in points]
    counts = Counter()
    for assignment in permutations(range(6)):
        first = assignment[:5]
        missing = assignment[5]
        base = [r for i, label in enumerate(first) for r in blocks[i][label]]
        for shared, label in enumerate(first):
            if label//3 == missing//3:
                continue
            # At unchanged sites the second party repeats the same three equations.
            v = kernel_generator(base + blocks[shared][missing], p)
            delta = sum(c*c for c in v[1:9:3]) - sum(c*c for c in v[10::3])
            sign = quadratic_character(delta*pow(2, -1, p), p)
            counts[sign] += 1
            ordered = [points[assignment.index(i)] if i != missing else points[shared]
                       for i in range(6)]
            prediction = cyclic(ordered[:3]) * cyclic(ordered[3:])
            assert sign == quadratic_character(prediction, p)
    assert sum(counts.values()) == 2160
    if p % 4 == 3:
        assert counts == {1: 1080, -1: 1080}
    else:
        signs = {(i, j): quadratic_character(bracket(points[i], points[j]), p)
                 for i, j in combinations(J, 2)}
        k = positive_count(signs)
        assert counts[1] == 144*k
        assert k == expected
    print(p, sites, counts[1], counts[-1])


def population(p):
    """Compare the exact counts with an enumeration of all normalized orders."""
    squares = {i*i % p for i in range(1, p)}
    assert p % 4 == 1 and len(squares) == (p-1)//2
    signs = {t: 1 if t in squares else -1 for t in range(1, p)}
    pattern = dict.fromkeys(combinations(J, 2), 1)
    variable = ((1, 3), (1, 4), (2, 3), (2, 4), (3, 4))
    by_sign = {}
    for bits in product((1, -1), repeat=5):
        pattern.update(zip(variable, bits))
        by_sign[bits] = positive_count(pattern)
    tally = Counter()
    for a, b in permutations(range(2, p), 2):
        bits = (signs[a], signs[b], signs[(1-a) % p], signs[(1-b) % p], signs[(a-b) % p])
        tally[by_sign[bits]] += 1
    x, = [x for x in range(1, isqrt(p)+1, 2) if isqrt(p-x*x)**2 == p-x*x]
    t = 4*x*x - 2*p
    assert 32*tally[6] == 10*(p*p - 8*p + 9 - t)
    assert 32*tally[7] == 15*(p*p - 4*p + 1 + t)
    assert 32*tally[10] == 6*(p*p + 1 - t)
    assert 32*tally[15] == p*p - 20*p + 81 + t
    return sum(tally.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    formal_signs()
    primes = [p for p in range(5, 502, 4) if all(p % d for d in range(2, isqrt(p)+1))]
    orders = sum(population(p) for p in primes)
    print("Population formulas", len(primes), "primes,", orders, "normalized orders")
    verify(5, list(range(5)), 10)
    verify(7, [None, 0, 1, 4, 5])
    verify(11, [None, 0, 1, 2, 5])
    for p, a, b, k in [(13, 3, 4, 6), (13, 2, 3, 7), (13, 2, 6, 10),
                       (29, 2, 6, 6), (29, 2, 5, 7), (29, 2, 3, 10), (29, 5, 6, 15)]:
        verify(p, [None, 0, 1, a, b], k)
    print("All five-site signs checked.")
