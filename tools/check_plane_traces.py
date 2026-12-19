"""Exact checks for 'Moving curves and the generic multiplicity of ternary
Jacobian components'. Python 3.10+, standard library only.
"""

from itertools import combinations_with_replacement
from math import comb, gcd


def binomial(top: int, bottom: int) -> int:
    """Series coefficient of (1+z)^top, also for a negative top."""
    if bottom < 0:
        return 0
    if top >= 0:
        return comb(top, bottom)
    return (-1) ** bottom * comb(bottom - top - 1, bottom)


def euler(genus: int, q: int, p: int) -> int:
    return sum(comb(genus, i) * (2 ** i) * binomial(p + q - genus, q - i)
               for i in range(min(genus, q) + 1))


def check_restriction() -> None:
    """Start in the projective-bundle range and descend by point restriction."""
    for genus in range(13):
        high = max(1, 2 * genus)
        # The high-degree formula is polynomial in p. Evaluate its binomial
        # polynomials also at negative p to run the finite differences.
        values = {
            p: sum(comb(genus, i) * binomial(high + p - i, high - i)
                   for i in range(genus + 1))
            for p in range(-high - 4, 31)
        }
        for q in range(high, -1, -1):
            for p in range(-4, 31):
                assert values[p] == euler(genus, q, p)
            values = {p: value - values[p - 1]
                      for p, value in values.items() if p - 1 in values}
    print("Euler characteristic by point restriction: genera 0..12 passed")


def recurrence(index: int, lucas: bool) -> int:
    previous, current = (2, 1) if lucas else (0, 1)
    for _ in range(index):
        previous, current = current, previous + current
    return previous


def layers(d: int, e: int) -> list[int]:
    assert 1 <= e <= 2 * d + 6
    genus = (e - 1) * (e - 2) // 2
    b = e * (2 * d + 3)
    values = [euler(genus, q, b - 2 * q) for q in range(b // 2 + 1)]
    if e == 2 * d + 6:
        assert b == 2 * genus - 2
        assert values[-1] == 2 ** genus - 1
        values.append(1)
    assert all(value > 0 for value in values)
    assert values[0] == 1
    assert values[1] == e * (2 * d + e) - genus + 1
    length = 5 ** (genus // 2) * recurrence(b - genus + 1, genus % 2 == 1)
    assert sum(values) == length
    return values


def check_lengths() -> None:
    known = [8, 89, 1364, 28890, 845625, 34206250, 1912187500, 147724609375]
    count = 0
    for d in range(1, 9):
        for e in range(1, 2 * d + 7):
            values = layers(d, e)
            count += 1
            if d == 1:
                assert sum(values) == known[e - 1]
                print(f"d=1 e={e}: length={sum(values)}, "
                      f"last degree={len(values)-1}, top={values[-1]}")
    print(f"Closed length against layer sums: {count} components passed")


# Sparse integer elimination preserves rank over the rationals. A coefficient
# monomial is stored as a sorted tuple of indices of the variables.
Term = tuple[int, ...]
Row = dict[Term, int]


def add(row: Row, term: Term, coefficient: int) -> None:
    value = row.get(term, 0) + coefficient
    if value:
        row[term] = value
    else:
        row.pop(term, None)


def insert(row: Row, pivots: dict[Term, Row]) -> None:
    while row:
        key = min(row)
        other = pivots.get(key)
        if other is None:
            pivots[key] = row
            return
        # Exchange rows when this reduces the number of terms used as pivot.
        if len(row) < len(other):
            pivots[key], row = row, other
            other = pivots[key]
        u, v = row[key], other[key]
        common = gcd(u, v)
        scale, factor = v // common, u // common
        if scale != 1:
            row = {term: value * scale for term, value in row.items()}
        for term, value in other.items():
            add(row, term, -factor * value)
        divisor = gcd(*row.values())
        if divisor > 1:
            row = {term: value // divisor for term, value in row.items()}


def dimension(n: int, equations: list[Row], degree: int, truncated: bool) -> int:
    """Return a homogeneous dimension or the cumulative dimension through degree."""
    pivots: dict[Term, Row] = {}
    degrees = reversed(range(degree - 1)) if truncated else [degree - 2]
    for j in degrees:
        for multiplier in combinations_with_replacement(range(n), j):
            for equation in equations:
                row = {tuple(sorted(multiplier + term)): value
                       for term, value in equation.items() if j + len(term) <= degree}
                insert(row, pivots)
    total = comb(n + degree, degree) if truncated else comb(n + degree - 1, degree)
    return total - len(pivots)


def check_jump() -> None:
    # x,y,z,w,u have indices 0..4. Besides all five squares impose
    # xy + tzw. Compare t=0, t=1 and the graph substitution t=u.
    square_rows = [{(i, i): 1} for i in range(5)]
    cases = [
        ("special", {(0, 1): 1}, [1, 5, 9, 7, 2]),
        ("other", {(0, 1): 1, (2, 3): 1}, [1, 5, 9, 5, 0]),
        ("graph", {(0, 1): 1, (2, 3, 4): 1}, [1, 5, 9, 7, 0]),
    ]
    for name, relation, expected in cases:
        equations = square_rows + [relation]
        totals = [0, 1, 6]
        for q in range(2, 5):
            totals.append(dimension(5, equations, q, True))
        values = [y - x for x, y in zip(totals, totals[1:])]
        assert values == expected, (name, values)
        print(f"jump example, {name}: {values}")


def plane_basis(degree: int, e: int) -> list[Term]:
    """Use monomials in three plane variables with last exponent less than e."""
    return [(x, degree - z - x, z)
            for z in range(e)
            for x in range(degree - z + 1)]


def plane_equations(d: int, e: int) -> tuple[int, list[Row]]:
    """Square the tautological section modulo the smooth Fermat plane curve."""
    degree = 2 * d + e
    basis = plane_basis(degree, e)
    rows: dict[Term, Row] = {term: {} for term in plane_basis(2 * degree, e)}
    for i, j in combinations_with_replacement(range(len(basis)), 2):
        x, y, z = (u + v for u, v in zip(basis[i], basis[j]))
        c = 1 if i == j else 2
        if z < e:
            add(rows[x, y, z], (i, j), c)
        else:
            add(rows[x + e, y, z - e], (i, j), -c)
            add(rows[x, y + e, z - e], (i, j), -c)
    return len(basis), sorted(rows.values(), key=len)


def check_fermat(e: int, degree: int = 3) -> None:
    d = 1
    genus = (e - 1) * (e - 2) // 2
    b = e * (2 * d + 3)
    assert degree <= b - genus + 1
    n, equations = plane_equations(d, e)
    assert n == e * (2 * d + e) - genus + 1
    values = [1, n]
    for q in range(2, degree + 1):
        value = dimension(n, equations, q, False)
        assert value == euler(genus, q, b - 2 * q), (e, q, value)
        values.append(value)
    print(f"Fermat e={e}, direct rational matrix calculation: {values}")


def main() -> None:
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled.")
    check_restriction()
    check_lengths()
    check_jump()
    for e in range(4, 10):
        check_fermat(e, 4 if e == 4 else 3)
    print("All checks passed.")


if __name__ == "__main__":
    main()
