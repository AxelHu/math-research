"""Recompute examples and finite checks for The largest components of the
Jacobian rank locus for quadratic maps (preprint #172).

Run with Python 3.9 or later, using only the standard library.

    python3 check_quadratic_rank.py

The checks use exact rational arithmetic, integer elimination and small odd
prime fields. They sample finite ranges of the statements proved in the paper.
No experiment here establishes a dimension bound for arbitrary parameters.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd, prod


if not __debug__:
    raise SystemExit("Please run without -O so all mathematical checks are enabled.")

ODD_PRIMES = (3, 5, 7)


def partitions(n, limit=None):
    if n == 0:
        yield ()
        return
    for part in range(min(n, limit or n), 0, -1):
        for rest in partitions(n - part, part):
            yield (part,) + rest


def jordan_patterns(size):
    """All Jordan block sizes over the distinct eigenvalues 0, 1, -1, 2, -2."""
    values = (0, 1, -1, 2, -2)

    def visit(remaining, index):
        if index == len(values):
            if remaining == 0:
                yield {}
            return
        for number in range(remaining + 1):
            for sizes in partitions(number):
                for rest in visit(remaining - number, index + 1):
                    yield {values[index]: sizes, **rest}

    return visit(size, 0)


def integer_rank(rows):
    """Exact elimination over Q, with primitive integer rows."""
    pivots = {}
    for row in rows:
        row = list(row)
        while True:
            col = next((i for i, x in enumerate(row) if x), -1)
            if col < 0:
                break
            if col not in pivots:
                pivots[col] = row
                break
            other = pivots[col]
            row = [x * other[col] - y * row[col] for x, y in zip(row, other)]
            divisor = gcd(*row)
            if divisor > 1:
                row = [x // divisor for x in row]
    return len(pivots)


def modular_rank(rows, prime):
    """Rank over the indicated prime field by exact row operations."""
    pivots = {}
    for original in rows:
        row = [value % prime for value in original]
        while True:
            col = next((i for i, value in enumerate(row) if value), -1)
            if col < 0:
                break
            if col not in pivots:
                pivots[col] = row
                break
            other = pivots[col]
            row = [(x * other[col] - y * row[col]) % prime for x, y in zip(row, other)]
    return len(pivots)


def skew_equations(pattern):
    """Matrix of D -> D P + transpose(P) D on the skew coordinates, Section 2."""
    diagonal = []
    previous = []
    for eigenvalue, blocks in pattern.items():
        for length in blocks:
            for j in range(length):
                previous.append(len(diagonal) - 1 if j else None)
                diagonal.append(eigenvalue)
    coords = {ij: index for index, ij in enumerate(combinations(range(len(diagonal)), 2))}
    equations = []
    for i, j in coords:
        row = [0] * len(coords)
        row[coords[i, j]] = diagonal[i] + diagonal[j]
        if previous[i] is not None:
            row[coords[previous[i], j]] += 1
        if previous[j] is not None and previous[j] != i:
            row[coords[i, previous[j]]] += 1
        equations.append(row)
    return equations


def test_jordan():
    tested = 0
    modular_checks = 0
    for m in range(1, 9):
        for blocks in jordan_patterns(m):
            pairs = sum(bool(blocks[j] and blocks[-j]) for j in (1, 2))
            eigenvalue_parameters = sum(bool(blocks[j]) for j in blocks if j) - pairs
            z = sum(min(e, f) for sizes in blocks.values() for e in sizes for f in sizes)
            equations = skew_equations(blocks)
            h = comb(m, 2) - integer_rank(equations)
            expected = sum(e // 2 for e in blocks[0])
            expected += sum(min(e, f) for e, f in combinations(blocks[0], 2))
            expected += sum(min(e, f) for v in (1, 2) for e in blocks[v] for f in blocks[-v])
            assert h == expected, (blocks, h, expected)
            assert z - eigenvalue_parameters >= 2 * h - pairs
            # The least number of extra columns making X_0 full row rank is
            # the number of zero Jordan blocks of P.
            assert 4 * h <= max(2 * m * len(blocks[0]), m * m)
            if m <= 6:
                for prime in ODD_PRIMES:
                    # In characteristic 3 we use only 0 and +/-1, so that
                    # distinct eigenvalues and opposite pairs remain distinct.
                    if prime == 3 and (blocks[2] or blocks[-2]):
                        continue
                    assert comb(m, 2) - modular_rank(equations, prime) == expected
                    modular_checks += 1
            tested += 1
    print("Jordan types, direct integer kernel checks", tested)
    print("Jordan types, odd-characteristic checks", modular_checks)


def test_incidence():
    tested = 0
    for n in range(1, 25):
        for ell in range(1, n + 1):
            beta = n - ell + 1
            for m in range(1, ell + 1):
                for p in range(m // 2 + 1):
                    # Use the upper bounds for h_0 and s from Lemma 3.
                    h = min(comb(m, 2), max(2 * m * (n - m), m * m) // 4)
                    rho = m * n - comb(m, 2) - h
                    delta = m * (n + ell - m) - 2 * h + p
                    s = m * (ell - m) + comb(m, 2)
                    assert 2 * rho - delta >= m * beta - p > 0
                    for c in range(3, 11):
                        assert 2 * n * (c * rho - delta + s) > c * (n + beta) * s
                        tested += 1
    print("Incidence inequality checks", tested)


def test_prices():
    """Check the interpolation in Section 4, using only the proven lower bounds."""
    tested = 0
    for b, u, c, w in product(range(8), range(1, 9), range(1, 9), range(1, 9)):
        v = u + w
        k = u + c
        a = comb(b + v + 1, 2) - comb(b + 1, 2)
        h = comb(b + v + 1, 2) - comb(b + u + 1, 2)
        output_cost = c * (a - u)
        input_cost = k * h - u * w
        extra = int(b == 0)
        for ell in range(1, u - extra + 1):
            n = ell + b - 1 + extra
            d = ell * n - comb(ell, 2)
            for s in range(comb(ell, 2) + 1):
                loss = Fraction(0)
                if c == 2 and s > 0:
                    loss = Fraction(s + 1)
                if c >= 3:
                    loss = Fraction(c * d * s, ell * n)
                charged = (output_cost + (ell + extra) * (h - w)
                           - c * d - ell * (u - extra - ell) + loss - w * s)
                base = Fraction((u - ell - extra) * output_cost
                                + (ell + extra) * input_cost, u)
                surplus = Fraction((u - extra - ell) * (c * (ell + extra) - 2 * ell), 2)
                assert charged == base + surplus + loss - w * s
                assert charged >= min(output_cost, input_cost)
                if s or (extra and ell < u - 1):
                    assert charged > min(output_cost, input_cost)
                tested += 1
    print("Schur interpolation checks, including b=0", tested)


def fixed_prices(dimensions, k, ordinary):
    """Return (j_c, A_c, B_c) for c from 1 through k, as in Section 6."""
    dims = sorted(dimensions)
    r = len(dims)
    partial = [sum(dims[:i]) for i in range(r + 1)]

    def h(d):
        return comb(d + 1 + int(ordinary), 2)

    result = []
    for c in range(1, k + 1):
        j = max(i for i, value in enumerate(partial) if value <= c)
        u = k - c
        result.append((j, c * (h(r) - h(j) - u),
                       k * (h(r) - h(j + u)) - u * (r - j - u)))
    return result


def test_examples():
    x = [Fraction(6, 25)] * 8 + [Fraction(4, 5)] * 2
    y = [Fraction(19, 100)] * 10 + [Fraction(4, 5)] * 3
    z = [Fraction(1, 5)] * 10 + [Fraction(4, 5)] * 3
    for ordinary, old, new in [
        (True, [49, 40, 33, 32], [(5, 81, 225), (10, 74, 54), (11, 78, 55), (12, 56, 56)]),
        (False, [43, 36, 30, 29], [(5, 73, 205), (10, 68, 50), (11, 72, 51), (12, 52, 52)]),
    ]:
        triple = fixed_prices(x, 3, ordinary)
        assert [row[1] for row in triple] + [triple[1][2]] == old
        assert fixed_prices(y, 4, ordinary) == new
        assert fixed_prices(z, 4, ordinary) == new
        label = "ordinary" if ordinary else "homogeneous"
        print(f"Three outputs, {label}, four costs from #170", old)
        print(f"Four outputs, {label}, (j_c, A_c, B_c)", new)
    print("Fixed products, original and new examples, including the equality case, passed")


def test_short_bound():
    """Check rho - theta*s > m/2, with the common denominators cleared."""
    tested = 0
    for n in range(1, 65):
        for ell in range(1, n + 1):
            beta = n - ell + 1
            for m in range(1, ell + 1):
                h4 = max(2 * m * (n - m), m * m)
                rho4 = 4 * (m * n - comb(m, 2)) - h4
                s = m * (ell - m) + comb(m, 2)
                assert n * (rho4 - 2 * m) > 2 * (n + beta) * s
                tested += 1
    print("Strict full-row-rank estimates", tested)


def test_reduction():
    """Include all increasing integer lists, even those not realizable by products."""
    cases = strict = 0
    for r in range(2, 15):
        for k in range(1, r):
            for indices in combinations(range(1, r), k):
                for ordinary in (0, 1):
                    def count(j):
                        return comb(j + 1 + ordinary, 2)

                    output = []
                    projection = []
                    for c, j in enumerate(indices, 1):
                        u, v, b = k - c, r - j, j + ordinary
                        a = c * (count(r) - count(j) - u)
                        p = k * (count(r) - count(j + u)) - u * (v - u)
                        assert 2 * (p - a) == u * (v * (v - u) + (v - k) * (2 * b + u - 1))
                        output.append(a)
                        projection.append(p)
                    c0 = next(c for c, j in enumerate(indices, 1) if j + k - c == indices[-1])
                    w0 = r - indices[-1]
                    keep = [output[0]]
                    for i in range(1, k - 1):
                        if indices[i] > indices[i - 1] + 1:
                            keep.append(output[i])
                        else:
                            assert output[i - 1] + output[i + 1] < 2 * output[i]
                    if c0 == k or w0 < c0:
                        keep.append(projection[c0 - 1])
                    assert min(keep) == min(output + projection)
                    if min(projection) < min(output):
                        assert 1 <= w0 < c0 < k
                        assert projection.count(min(projection)) == 1
                        assert projection[c0 - 1] == min(projection)
                        strict += 1
                    cases += 1
    print("Reduced minima for increasing index lists", cases, "strict projection winners", strict)


def tangent_rank(k, v, b, u, quadrics):
    """Differentiate every (u+1)-minor coefficient, as in Section 5.

    Variables are z[0:v] followed by y[0:b]. A term (r,i,j,s) means s*x_i*x_j
    in output r, or s*x_i^2/2 when i=j. Pure y terms are always omitted.
    """
    entries = [[[] for _ in range(v)] for _ in range(k)]
    for row, i, j, value in quadrics:
        if i < v:
            entries[row][i].append((j, value))
        if i != j and j < v:
            entries[row][j].append((i, value))
    variables = [(row, i, j) for row in range(k) for i in range(v) for j in range(i, v + b)]
    where = {x: pos for pos, x in enumerate(variables)}
    equations = []
    for rows in combinations(range(k), u + 1):
        for columns in combinations(range(v), u + 1):
            coefficients = {}
            base = {}
            for perm in permutations(columns):
                inversions = sum(i > j for i, j in combinations(perm, 2))
                sign = (-1) ** inversions
                factors = [entries[row][col] for row, col in zip(rows, perm)]
                for terms in product(*factors):
                    key = tuple(sorted(var for var, _ in terms))
                    base[key] = base.get(key, 0) + sign * prod(x for _, x in terms)
                for pos, (row, col) in enumerate(zip(rows, perm)):
                    for terms in product(*(factors[:pos] + factors[pos + 1:])):
                        value = sign * prod(x for _, x in terms)
                        for t in range(v + b):
                            index = where[row, min(t, col), max(t, col)]
                            key = tuple(sorted([t] + [var for var, _ in terms]))
                            if key not in coefficients:
                                coefficients[key] = [0] * len(variables)
                            coefficients[key][index] += value
            assert not any(base.values()), "the point does not satisfy the minors"
            equations.extend(coefficients.values())
    dimension = integer_rank(equations)
    for prime in ODD_PRIMES:
        assert modular_rank(equations, prime) == dimension, (k, v, b, u, prime)
    return dimension


def test_tangents():
    results = dict(A=0, B=0, C=0, D=0)
    for u in range(1, 4):
        for k, v, b in product(range(u + 1, 5), range(u + 1, 5), range(4)):
            a = comb(b + v + 1, 2) - comb(b + 1, 2)
            h = comb(b + v + 1, 2) - comb(b + u + 1, 2)
            first = [(i, i, i, 1) for i in range(u)]
            first += [(i, u, u, 1) for i in range(u)]
            assert tangent_rank(k, v, b, u, first) == (k - u) * (a - u)
            results['A'] += 1
            if b or u > 1:
                second = [(i, i, i, 1) for i in range(u)]
                if u == 1:
                    second.append((1, 0, v, 1))
                else:
                    second += [(u, i, j, 1) for i, j in combinations(range(u), 2)]
                assert tangent_rank(k, v, b, u, second) == k * h - u * (v - u)
                results['B'] += 1
            if u == 2 and b >= 1:
                third = [(0, i, i, 1) for i in range(1, v)]
                third += [(1, 0, 0, 1), (2, 0, v, 1)]
                expected = a + (k - 1) * (b + 2) + v - 1
                assert tangent_rank(k, v, b, 2, third) == k * a - expected
                results['C'] += 1
            if u == 2 and b >= 3:
                fourth = []
                for i in range(3):
                    j, h_idx = (i + 1) % 3, (i + 2) % 3
                    fourth.extend([(i, h_idx, v + j, 1), (i, j, v + h_idx, -1)])
                expected = 3 * (k + b + v) - 10
                assert tangent_rank(k, v, b, 2, fourth) == k * a - expected
                results['D'] += 1
    print("Tangent ranks checked over Q and each of F_3, F_5, F_7 by family", results)


if __name__ == "__main__":
    test_jordan()
    test_incidence()
    test_prices()
    test_examples()
    test_short_bound()
    test_reduction()
    test_tangents()
    print("All exact-arithmetic checks passed.")
