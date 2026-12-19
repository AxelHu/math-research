"""Exact checks for the last transverse degree of a plane nonic.

Use Python 3.10+ without -O. Everything uses the standard library. The
interpolation and exterior-algebra calculations are separate examples.
"""

from fractions import Fraction
from itertools import combinations
from math import comb, gcd, prod


def check_bounds() -> None:
    count = 0
    for d in range(1, 101):
        for e in range(2 * d + 7, 2 * d + 107):
            a = 2 * d + e
            b = e * (2 * d + 3)
            c = e - 2 * d - 6
            q = (a + 2) * (a + 4) // 8
            assert (a + 2) * (a + 4) == 4 * b + (c + 2) * (c + 4)
            assert q >= b // 2 + 2
            if a % 2 == 0:
                assert q == comb(a // 2 + 2, 2)
            else:
                twist = (a + 3) // 2
                remaining = twist
                points = 0
                while remaining > 2:
                    assert 2 * remaining - 2 <= 2 * e
                    points += 2 * remaining - 2
                    remaining -= 2
                points += int(remaining == 2)
                assert points == q
            if c == 1:
                genus = (e - 1) * (e - 2) // 2
                n = genus - 1
                cutoff = genus - (e + 3) // 4
                assert q < cutoff <= genus - 3
                assert e * a * cutoff < 4 * n * (2 * cutoff - n)
                if e == 9:
                    assert q == 24 and cutoff == 25
                    assert e * a * cutoff - 4 * n * (2 * cutoff - n) == -9
            count += 1
    print(f"Lower bounds in {count} cases, collision bounds in 100 cases: passed")


def plane_monomials(degree: int, *, reduce_z: bool = False):
    for z in range(degree + 1):
        if reduce_z and z >= 9:
            break
        for x in range(degree - z + 1):
            yield x, degree - x - z, z


def primitive(row: list[int]) -> list[int]:
    divisor = gcd(*row)
    return [x // divisor for x in row] if divisor > 1 else row


def add_row(pivots: dict[int, list[int]], row: list[int]) -> bool:
    """Rank over Q by exact integer operations."""
    for i in range(len(row)):
        if not row[i]:
            continue
        if i not in pivots:
            pivots[i] = primitive(row)
            return True
        other = pivots[i]
        row = primitive([other[i] * x - row[i] * y for x, y in zip(row, other)])
    return False


def check_interpolation() -> None:
    # A smooth nonic P(x,z) + 2^40 P(y,z), P(t,z)=prod_{i=1}^9(t-i z).
    # Its 81 affine grid points are rational. The roots of P'(t,1)
    # interlace 1,...,9, so 2^-9 <= |P| <= 8^9 at any critical point:
    # use the midpoint of each interval for the lower bound. This rules
    # out a singular point in z=1. The leading binary nonic is separable.
    assert 2 ** 40 > 2 ** 9 * 8 ** 9

    def polynomial(x: int) -> int:
        return prod(x - i for i in range(1, 10))

    def values(d: int, x: int, y: int) -> list[int]:
        return [x ** i * y ** j for i, j, _ in plane_monomials(d)]

    # Z=yW+lambda z^5, with independent U,V of degree five.
    # Modulo the radial vector (x,y,1), use rows Z-xV and U-yV.
    pivots: dict[int, list[int]] = {}
    chosen = []
    for x in range(1, 10):
        for y in range(1, 10):
            assert polynomial(x) + 2 ** 40 * polynomial(y) == 0
            w = [y * value for value in values(4, x, y)]
            fifth = values(5, x, y)
            row_one = w + [1] + [0] * 21 + [-x * value for value in fifth]
            row_two = [0] * 16 + fifth + [-y * value for value in fifth]
            trial = pivots.copy()
            if add_row(trial, row_one) and add_row(trial, row_two):
                chosen.append((x, y))
                pivots = trial
    assert len(chosen) == 24 and len(pivots) == 48
    assert len(pivots[0]) == 58
    # If the additional lambda is omitted, the same evaluation has rank 47.
    deficient: dict[int, list[int]] = {}
    for row in pivots.values():
        add_row(deficient, row[:15] + row[16:])
    assert len(deficient) == 47
    print("Nonic evaluation on 24 rational points: rank 48, rank 47 without lambda")
    print(f"Selected points: {chosen}")


# A monomial x^i y^j z^k times an exterior word is stored as
# (i,j,k,mask). A bit of the mask records one of six initial odd
# generators. The seventh bit is the additional generator lambda.
Key = tuple[int, int, int, int]
Polynomial = dict[Key, Fraction]


def monomial(x: int = 0, y: int = 0, z: int = 0, mask: int = 0) -> Polynomial:
    return {(x, y, z, mask): Fraction(1)}


def accumulate(row: Polynomial, term: Key, value: Fraction) -> None:
    new = row.get(term, 0) + value
    if new:
        row[term] = new
    else:
        row.pop(term, None)


def plus(*terms: Polynomial) -> Polynomial:
    result: Polynomial = {}
    for term in terms:
        for key, value in term.items():
            accumulate(result, key, value)
    return result


def scale(poly: Polynomial, factor: int | Fraction) -> Polynomial:
    if factor == 0:
        return {}
    return {key: value * factor for key, value in poly.items()}


def exterior_sign(first: int, second: int) -> int:
    if first & second:
        return 0
    inversions = 0
    while first:
        low = first & -first
        inversions += (second & (low - 1)).bit_count()
        first -= low
    return (-1) ** inversions


def times(*items: Polynomial) -> Polynomial:
    result = monomial()
    for item in items:
        new: Polynomial = {}
        for (x, y, z, mask), left in result.items():
            for (i, j, k, other), right in item.items():
                sign = exterior_sign(mask, other)
                if sign:
                    accumulate(new, (x + i, y + j, z + k, mask | other), sign * left * right)
        result = new
    return result


def divide_by_fermat(poly: Polynomial) -> tuple[Polynomial, Polynomial]:
    """Return quotient and remainder on division by z^9+x^9+y^9."""
    queue = poly.copy()
    quotient: Polynomial = {}
    remainder: Polynomial = {}
    while queue:
        (x, y, z, mask), value = queue.popitem()
        if z < 9:
            accumulate(remainder, (x, y, z, mask), value)
        else:
            accumulate(quotient, (x, y, z - 9, mask), value)
            accumulate(queue, (x + 9, y, z - 9, mask), -value)
            accumulate(queue, (x, y + 9, z - 9, mask), -value)
    return quotient, remainder


def reduced(poly: Polynomial) -> Polynomial:
    return divide_by_fermat(poly)[1]


def divide_axis(poly: Polynomial, axis: int) -> Polynomial:
    result: Polynomial = {}
    for key, coeff in poly.items():
        exponents = list(key)
        assert exponents[axis] > 0
        exponents[axis] -= 1
        result[tuple(exponents)] = coeff
    return result


def lift_basis(n: Polynomial) -> dict[Key, tuple[Polynomial, Polynomial]]:
    """Matrix for n wedge (.) from second to third exterior degree modulo g."""
    pivots: dict[Key, tuple[Polynomial, Polynomial]] = {}
    for i, j in combinations(range(6), 2):
        for x, y, z in plane_monomials(13, reduce_z=True):
            source = monomial(x, y, z, (1 << i) | (1 << j))
            row = reduced(times(n, source))
            while row:
                lead = min(row)
                coefficient = row[lead]
                if lead not in pivots:
                    pivots[lead] = scale(row, 1 / coefficient), scale(source, 1 / coefficient)
                    break
                other, other_source = pivots[lead]
                row = plus(row, scale(other, -coefficient))
                source = plus(source, scale(other_source, -coefficient))
    return pivots


def koszul_lift(target: Polynomial, pivots, n: Polynomial) -> Polynomial:
    row = target.copy()
    source: Polynomial = {}
    while row:
        lead = min(row)
        other, other_source = pivots[lead]
        coefficient = row[lead]
        row = plus(row, scale(other, -coefficient))
        source = plus(source, scale(other_source, coefficient))
    result = times(n, source)
    assert reduced(result) == target and not times(n, result)
    return result


def check_lift() -> None:
    x = monomial(x=1)
    y = monomial(y=1)
    g = plus(monomial(x=9), monomial(y=9), monomial(z=9))
    lam = monomial(mask=64)
    u = plus(monomial(z=5, mask=1), monomial(x=5, mask=2), monomial(y=5, mask=4))
    v = plus(monomial(x=5, mask=8), monomial(z=5, mask=16))
    w = monomial(y=4, mask=32)
    n = plus(times(y, v), scale(times(monomial(z=1), u), -1))
    eta = (times(w, n), times(u, v))
    assert all(not times(a, b) for a in eta for b in eta)
    assert all(not times(n, a) for a in eta)
    # Solve x B1 - y B0 = -z^5 n modulo the nonic.
    b0 = plus(scale(monomial(y=4, z=6, mask=4), -1), times(monomial(z=5), v),
              monomial(y=8, z=2, mask=1))
    b1 = plus(monomial(x=4, z=6, mask=2), scale(monomial(x=8, z=2, mask=1), -1))
    correction = (b0, b1)
    trace = plus(times(x, b1), scale(times(y, b0), -1))
    assert reduced(plus(trace, times(monomial(z=5), n))) == {}

    # First and last Veronese coordinates determine xi/(s-1) on C.
    initial = [divide_axis(reduced(scale(times(eta[i], correction[i]), -1)), i)
               for i in range(2)]
    assert all(not reduced(times(n, value)) for value in initial)
    pivots = lift_basis(n)
    lift = [koszul_lift(value, pivots, n) for value in initial]
    assert all(not times(a, b) for a in eta for b in lift)
    print(f"Fermat nonic: Koszul matrix rank {len(pivots)}, "
          f"lift sizes {[len(v) for v in lift]}")

    for s in (2, 3, 4, 6):
        xi = [scale(value, s - 1) for value in lift]
        first = [plus(eta[i], times(lam, correction[i])) for i in range(2)]
        result = []
        nonzero_quotients = 0
        for j in range(s + 1):
            i = s - j

            def partial(dx: int, dy: int) -> Polynomial:
                if dx > i or dy > j:
                    return {}
                weight = prod(range(i - dx + 1, i + 1)) * prod(range(j - dy + 1, j + 1))
                return scale(monomial(x=i - dx, y=j - dy), weight)

            def jacobian(pair: list[Polynomial]) -> Polynomial:
                return plus(times(partial(1, 0), pair[0]), times(partial(0, 1), pair[1]))

            hessian = plus(times(partial(2, 0), eta[0], b0),
                           times(partial(1, 1), eta[0], b1),
                           times(partial(1, 1), eta[1], b0),
                           times(partial(0, 2), eta[1], b1))
            quotient, remainder = divide_by_fermat(plus(jacobian(xi), hessian))
            assert not remainder
            if quotient:
                nonzero_quotients += 1
            coordinate = plus(times(g, partial(0, 0)), jacobian(first), times(lam, quotient))
            assert all(x + y + z == 9 + s for x, y, z, _ in coordinate)
            result.append(coordinate)
        assert nonzero_quotients > 0
        for i, j in combinations(range(s), 2):
            assert times(result[i], result[j + 1]) == times(result[i + 1], result[j])
        print(f"s={s}: all Taylor poles cancelled, {nonzero_quotients} nonzero "
              f"corrections, {comb(s, 2)} cone equations passed")


def main() -> None:
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are enabled.")
    check_bounds()
    check_interpolation()
    check_lift()
    print("All checks passed.")


if __name__ == "__main__":
    main()
