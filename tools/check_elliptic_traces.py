"""Exact-arithmetic checks for 'Elliptic traces and Lucas multiplicities'.

Run with Python 3.10 or newer. No third-party packages are required.
All matrix ranks use integer row operations preserving rank over Q.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, gcd


def hilbert(m: int, q: int) -> int:
    if q == 0:
        return 1
    if 2 * q > m:
        return 0
    numerator = m * comb(m - q - 1, q - 1)
    assert numerator % q == 0
    return numerator // q


def check_counts() -> None:
    """Compare the closed formula, a path recurrence and Lucas numbers."""
    previous_path = [1]
    path = [1, 1]
    paths = [previous_path, path]
    lucas = [2, 1]
    for size in range(2, 121):
        current = path + [0]
        for q, value in enumerate(previous_path):
            current[q + 1] += value
        paths.append(current)
        previous_path, path = path, current
        lucas.append(lucas[-2] + lucas[-1])
        if size == 2:
            assert hilbert(2, 1) == 2
            continue
        cycle = paths[size - 1].copy()
        for q, value in enumerate(paths[size - 3]):
            cycle[q + 1] += value
        values = [hilbert(size, q) for q in range(size)]
        assert cycle == values
        assert sum(cycle) == lucas[size]
        if size % 2 == 0:
            assert values[size // 2] == 2
        if size in (15, 21, 27):
            print(f"m={size}, length={sum(cycle)}, H={values[:size // 2 + 1]}")


# A plane monomial is stored by its x,y,z exponents. In the coefficient
# variables w_0,...,w_(m-1) a monomial is a sorted tuple of indices.
Plane = tuple[int, int, int]
Monomial = tuple[int, ...]
Polynomial = dict[Monomial, int]


def basis(a: int) -> list[Plane]:
    """Monic division by a plane cubic eliminates z^3."""
    return [(x, a - x - z, z)
            for z in range(min(2, a) + 1)
            for x in range(a - z + 1)]


def add_term(poly: Polynomial, term: Monomial, coefficient: int) -> None:
    value = poly.get(term, 0) + coefficient
    if value:
        poly[term] = value
    else:
        poly.pop(term, None)


def square_equations(a: int, parameter: Polynomial) -> list[Polynomial]:
    """Use G = z^3 + x^3 + y^3 + parameter(w) xyz."""
    assert parameter.get((), 0) ** 3 != -27  # smooth special fiber
    source = basis(a)
    assert len(source) == 3 * a
    result: dict[Plane, Polynomial] = {key: {} for key in basis(2 * a)}
    for i, j in combinations_with_replacement(range(len(source)), 2):
        x, y, z = (u + v for u, v in zip(source[i], source[j]))
        value = 1 if i == j else 2
        if z < 3:
            add_term(result[x, y, z], (i, j), value)
            continue
        # Each source monomial has z exponent at most two.
        # One reduction of the product is therefore sufficient.
        add_term(result[x + 3, y, z - 3], (i, j), -value)
        add_term(result[x, y + 3, z - 3], (i, j), -value)
        for extra, coefficient in parameter.items():
            term = tuple(sorted((i, j) + extra))
            add_term(result[x + 1, y + 1, z - 2], term, -value * coefficient)
    return sorted(result.values(), key=len)


def primitive(row: Polynomial) -> Polynomial:
    divisor = gcd(*row.values())
    if divisor > 1:
        return {term: value // divisor for term, value in row.items()}
    return row


def insert(row: Polynomial, pivots: dict[Monomial, Polynomial]) -> None:
    """Fraction-free rational elimination, prioritizing low degree."""
    while row:
        key = min(row, key=lambda term: (len(term), term))
        pivot = pivots.get(key)
        if pivot is None:
            pivots[key] = primitive(row)
            return
        x, y = row[key], pivot[key]
        divisor = gcd(x, y)
        scale, subtract = y // divisor, x // divisor
        if scale != 1:
            row = {term: value * scale for term, value in row.items()}
        for term, value in pivot.items():
            add_term(row, term, -subtract * value)
        row = primitive(row)


def truncated_dimension(m: int, equations: list[Polynomial], bound: int) -> int:
    """Compute dim Q[w]/(equations, (w)^(bound+1)) by an explicit matrix."""
    pivots: dict[Monomial, Polynomial] = {}
    for degree in reversed(range(bound - 1)):
        for factor in combinations_with_replacement(range(m), degree):
            for equation in equations:
                row = {tuple(sorted(factor + term)): value
                       for term, value in equation.items()
                       if degree + len(term) <= bound}
                insert(row, pivots)
    return comb(m + bound, bound) - len(pivots)


def check_matrices(a: int, parameter: Polynomial, bound: int) -> None:
    equations = square_equations(a, parameter)
    m = 3 * a
    if any(parameter):
        assert any(len(term) > 2 for equation in equations for term in equation)
    values = []
    previous = 0
    for q in range(bound + 1):
        dimension = truncated_dimension(m, equations, q)
        values.append(dimension - previous)
        assert values[-1] == hilbert(m, q), (a, parameter, values)
        previous = dimension
    print(f"matrix m={m}, parameter={parameter}, degrees 0..{bound}: {values}")


# In a second coordinate system, check the proposed initial ideal directly.
# The S-polynomial reductions use exact rational coefficients.
RationalRow = dict[Monomial, Fraction]


def pole_order(term: Monomial) -> tuple[int, int]:
    # These weights determine the unique leading pair of each quadric.
    return sum(term), sum(i * i for i in term)


def weierstrass_basis(m: int, a: int, b: int) -> dict[Monomial, RationalRow]:
    indices = [0, *range(2, m + 1)]
    equations: dict[int, Polynomial] = {n: {} for n in (0, *range(2, 2 * m + 1))}
    for i, j in combinations_with_replacement(indices, 2):
        factor = 1 if i == j else 2
        add_term(equations[i + j], (i, j), factor)
        if i % 2 == 1 and j % 2 == 1:
            add_term(equations[i + j - 4], (i, j), a * factor)
            add_term(equations[i + j - 6], (i, j), b * factor)
    result = {}
    for equation in equations.values():
        leading = min(equation, key=pole_order)
        assert sum(pole_order(p) == pole_order(leading) for p in equation) == 1
        result[leading] = {p: Fraction(c, equation[leading]) for p, c in equation.items()}
    expected = {(i, i) for i in indices}
    expected.update({(0, 2), (0, 3)})
    expected.update((i, i + 1) for i in range(2, m))
    assert set(result) == expected
    return result


def add_multiple(row: RationalRow, quadric: RationalRow, variable: int,
                 coefficient: Fraction) -> None:
    for term, value in quadric.items():
        product = tuple(sorted(term + (variable,)))
        new = row.get(product, Fraction(0)) + value * coefficient
        if new:
            row[product] = new
        else:
            row.pop(product, None)


def reduce_overlap(row: RationalRow, basis_rows: dict[Monomial, RationalRow]) -> None:
    while row:
        # All cubic terms have the same degree. For the final tie break
        # the smaller sorted tuple has the larger exponent vector.
        lead = min(row, key=lambda p: (pole_order(p), p))
        for offset in range(3):
            pair = lead[:offset] + lead[offset + 1:]
            if pair in basis_rows:
                add_multiple(row, basis_rows[pair], lead[offset], -row[lead])
                break
        else:
            raise AssertionError(f"nonzero leading remainder at {lead}")


def check_groebner(m: int, a: int, b: int) -> int:
    rows = weierstrass_basis(m, a, b)
    count = 0
    for p, q in combinations(rows, 2):
        common = set(p).intersection(q)
        if not common:
            continue
        variable = next(iter(common))
        p_extra = sum(p) - variable
        q_extra = sum(q) - variable
        overlap: RationalRow = {}
        add_multiple(overlap, rows[p], q_extra, Fraction(1))
        add_multiple(overlap, rows[q], p_extra, Fraction(-1))
        reduce_overlap(overlap, rows)
        count += 1
    return count


def check_standard_monomials() -> None:
    m = 15
    rows = weierstrass_basis(m, 2, 3)
    edges = [(i, j) for i, j in rows if i != j]
    vertices = [0, *range(2, m + 1)]
    values = [0] * (m + 1)
    for mask in range(1 << m):
        subset = {v for j, v in enumerate(vertices) if mask & (1 << j)}
        if all(i not in subset or j not in subset for i, j in edges):
            values[len(subset)] += 1
    assert values == [hilbert(m, q) for q in range(m + 1)]
    print(f"all standard monomials, m=15, length={sum(values)}, H={values[:8]}")


def check_overlaps() -> None:
    total = 0
    # The final two pairs are singular plane cubics. They test only the
    # specialization of the explicit equations, independent of the lifts.
    for a, b in ((1, 0), (0, 1), (2, 3), (-3, 2), (0, 0)):
        for m in (3, 4, 5, 6, 7, 9, 12, 15, 21, 27):
            total += check_groebner(m, a, b)
    print(f"{total} non-coprime S-polynomial pairs reduced to zero over Q")
    check_standard_monomials()


def main() -> None:
    if not __debug__:
        raise SystemExit("Please run without -O so that the checks are enabled.")
    check_counts()
    check_overlaps()
    moving = {(0,): 1, (1, 1): 2}
    # Both parity cases, including m=6, q=3, and the first Jacobian example.
    for a, bound in ((2, 4), (3, 5), (5, 4)):
        check_matrices(a, {}, bound)
        check_matrices(a, {(): 1}, 3 if a == 5 else bound)
        check_matrices(a, moving, bound)
    print("All checks passed.")


if __name__ == "__main__":
    main()
