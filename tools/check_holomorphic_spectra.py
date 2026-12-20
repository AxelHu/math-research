"""Finite checks for Sections 8 and 9 of Preprint 260. Python standard library only."""

from fractions import Fraction
from itertools import product


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[0], x[1] - y[1]


def times(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def norm(x):
    return x[0] ** 2 + x[1] ** 2


def residue(x, modulus):
    u, v = times(x, (modulus[0], -modulus[1]))
    n = norm(modulus)
    return u % n, v % n


def exact_quotient(x, modulus):
    u, v = times(x, (modulus[0], -modulus[1]))
    n = norm(modulus)
    assert u % n == v % n == 0
    return u // n, v // n


def check_insertions():
    beta = (1, 1)
    powers = [(1, 0)]
    digits = [[(0, 0)]]
    for _ in range(13):
        powers.append(times(powers[-1], beta))
        digits.append([plus(times(z, beta), (i, 0)) for z in digits[-1] for i in (0, 1)])
    for k in (8, 16, 24):
        b = 2 ** (k // 2)
        a = (b - 1, 2)
        for kind, factor, den in [("H", a, (b, 0)), ("L", (1, 0), a)]:
            tested = coincidences = unequal = 0
            for m in range(1, 14):
                modulus = times(den, powers[m])
                previous = []
                for i in range(m + 1):
                    part = times(den, powers[m - i])
                    here = {}
                    for u, v in product(digits[i], digits[m - i]):
                        numerator = plus(times(part, u), times(factor, v))
                        key = residue(numerator, modulus)
                        assert key not in here
                        here[key] = u, v, numerator
                    tested += len(here)
                    assert len(here) == 2 ** m
                    for j, earlier in enumerate(previous):
                        for key in here.keys() & earlier.keys():
                            u, v, p = here[key]
                            x, y, q = earlier[key]
                            t = exact_quotient(minus(y, v), part)
                            assert norm(t) * norm(a) <= 36 * 2 ** (i - j)
                            predicted = plus(times(powers[i - j], x), times(factor, t))
                            assert residue(minus(u, predicted), powers[i]) == (0, 0)
                            if residue(u, beta) != (0, 0):
                                assert t != (0, 0)
                            coincidences += 1
                            unequal += p != q
                    previous.append(here)
                count = len(set().union(*(p.keys() for p in previous)))
                assert 4 * count >= m * 2 ** m
            if k == 8 and kind == "L":
                assert unequal > 0
            print(f"k={k} {kind}: {tested} labels, {coincidences} congruent pairs, "
                  f"{unequal} with distinct numerators")


def check_constants():
    # Sufficient conditions for q0 = 1/2 and c0 = 1.
    k, h = 160, 30
    m = 2 ** (3 * k // 4)
    total = 2 ** h + Fraction(1, 2 ** h)
    assert m >= 2 * total ** 2
    assert k * total * 4 <= m
    assert 2 ** (k // 4) >= 648 * 2 ** h
    assert Fraction(324 * 2, 2 ** (48 // 4)) < Fraction(1, 4)
    print("Dyadic parameters at k=160 and q0=1/2 verified")


def turn(v, axis, backwards=False):
    """Multiply a coordinate rotation or its inverse by 5."""
    x, y = v[axis:axis + 2]
    result = [5 * z for z in v]
    s = -4 if backwards else 4
    result[axis] = 3 * x - s * y
    result[axis + 1] = s * x + 3 * y
    return tuple(result)


def vector_sum(v, w):
    return tuple(x + y for x, y in zip(v, w))


def scale(c, v):
    return tuple(c * x for x in v)


def record_test(dimension):
    # Composite a and noncommuting adjacent rotations. All divisions are exact.
    b, a = 100, 99
    base = 5 * b
    pattern = "LHHLLLHLHLHHLLL"
    high = pattern.count("H")
    word, records, axes = [], [], []
    height = 0
    for position, letter in enumerate(pattern):
        digit = tuple((7 * position + j) % 90 for j in range(dimension))
        if letter == "H":
            axis = len(axes) % (dimension - 1)
            axes.append(axis)
            height += 1
            word.append((axis, digit, None))
        else:
            height -= 1
            index = None
            if height < -len(records):
                index = len(records)
                records.append(tuple(axes))
            word.append((None, digit, index))

    def evaluate(values):
        point = tuple(Fraction(i, 17) for i in range(dimension))
        for axis, digit, index in reversed(word):
            if axis is None:
                v = digit if index is None else values[index]
                point = scale(Fraction(1, a), vector_sum(point, v))
            else:
                point = vector_sum(scale(Fraction(a, base), turn(point, axis)),
                                   scale(Fraction(1, b), digit))
        return point

    depth = len(records)
    assert depth == 3 and depth + high <= len(word)
    denominator = a ** depth * base ** high
    origin = evaluate([(0,) * dimension] * depth)
    choices = [tuple((19 * i + 73 * j) % 90 for j in range(dimension)) for i in range(10)]
    seen = set()
    for digits in product(choices, repeat=depth):
        # Compute directly by composing the maps, then peel off the record lows.
        delta = vector_sum(evaluate(digits), scale(-1, origin))
        raw = scale(denominator, delta)
        assert all(x.denominator == 1 for x in raw)
        value = tuple(map(int, raw))
        assert value not in seen
        seen.add(value)
        for v, prefix in reversed(list(zip(digits, records))):
            coeff = base ** (high - len(prefix))
            decoded = value
            for axis in prefix:
                decoded = turn(decoded, axis, backwards=True)
            inverse = pow(coeff * 25 ** len(prefix), -1, a)
            assert tuple(inverse * x % a for x in decoded) == v
            contribution = v
            for axis in reversed(prefix):
                contribution = turn(contribution, axis)
            rest = vector_sum(value, scale(-coeff, contribution))
            assert all(x % a == 0 for x in rest)
            value = tuple(x // a for x in rest)
        assert not any(value)
    print(f"d={dimension}: {len(seen)} distinct and decoded translations")


def check_profiles():
    for d in range(1, 10):
        for j in range(1, 20):
            r = Fraction(j * d, 20)
            peak = r * (d-r) / d
            assert peak <= Fraction(d, 4)
            for z in [Fraction(i * d, 20) for i in range(26)]:
                actual = max(r, d-z)
                stationary = d - (d-r) * min(1, z/d)
                error = max(0, min(z*r/d, (d-z)*(d-r)/d))
                assert stationary - actual == error <= peak
                assert (error == peak) == (z == d-r)
    print("Limiting profiles verified at rational test points")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks execute")
    check_constants()
    check_insertions()
    for d in (3, 4, 6, 9):
        record_test(d)
    check_profiles()
