"""Exact finite Taylor checks for the stability sections of Preprint 215.

Only the standard library is needed. A series is truncated in total degree,
counting the mass, the two leading gaps, two independent tail atoms and
the diffuse remainder as variables of degree one.
"""
from fractions import Fraction as F
from math import factorial


ORDER = 6
N = 6
ZERO = (0,) * N


class Series:
    def __init__(self, terms):
        self.terms = {key: value for key, value in terms.items() if value}

    @staticmethod
    def coerce(value):
        if isinstance(value, Series):
            return value
        return Series({ZERO: F(value)})

    @staticmethod
    def variable(index):
        exponents = tuple(int(i == index) for i in range(N))
        return Series({exponents: F(1)})

    def through(self, degree):
        return {key: c for key, c in self.terms.items() if sum(key) <= degree}

    def __add__(self, other):
        values = self.terms.copy()
        for key, value in Series.coerce(other).terms.items():
            values[key] = values.get(key, 0) + value
        return Series(values)

    __radd__ = __add__

    def __neg__(self):
        return Series({key: -value for key, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = Series.coerce(other)
        values = {}
        for left, a in self.terms.items():
            room = ORDER - sum(left)
            for right, b in other.terms.items():
                if sum(right) <= room:
                    key = tuple(i + j for i, j in zip(left, right))
                    values[key] = values.get(key, 0) + a * b
        return Series(values)

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * F(1, n)

    def __pow__(self, n):
        assert n >= 0
        product = Series.coerce(1)
        for _ in range(n):
            product = product * self
        return product


def expand(x, coefficient):
    assert ZERO not in x.terms
    result = Series.coerce(0)
    for j in reversed(range(ORDER + 1)):
        result = result * x + coefficient(j)
    return result


def log1p(x):
    return expand(x, lambda j: F((-1) ** (j + 1), j) if j else 0)


def exp(x):
    return expand(x, lambda j: F(1, factorial(j)))


def state(a, u, v, z, w, d):
    atoms = [1 - u, 1 - v, z, w]
    s = d + sum(atoms)
    H = u * v * exp(-d) * (1 - z) * (1 - w)
    E = (s**2 - sum(t**2 for t in atoms)) / 2
    A = a * (s - 1 + H) / 2
    B = a**2 * E / 3 + A * (a * (s - 1) + 2 * A) / 6
    r = a * (1 + s)
    return A + B + 11 * r**2 * A / 54, r, A


def step(a, u, v, z, w, d):
    atoms = [1 - u, 1 - v, z, w]
    b = a * (d + sum(atoms))
    h = a * expand(b, lambda j: 1)
    L = log1p(-b) + d * h + sum(log1p(h * t) for t in atoms)
    updated = [t * (1 - h * (1 - t)) for t in atoms]
    return L, (a * (1 - b), 1 - updated[0], 1 - updated[1],
               updated[2], updated[3], d * (1 - h))


def potential(a, u, v, z, w, d):
    D, q = u + v, z + w + d
    P0 = 17 * a**4 / 8 + 27 * a**5 / 5
    PD = a**3 / 90 - 127 * a**4 / 30
    PQ = 11 * a**3 / 9 + 17 * a**4 / 2
    quadratic = (
        -7 * D**2 / 540 + 11 * u * v / 80 - 217 * D * q / 135
        + 1031 * q**2 / 864 - 27 * (z**2 + w**2) / 32
    )
    return P0 + PD * D + PQ * q + a**3 * quadratic


def verify_series():
    variables = tuple(Series.variable(i) for i in range(N))
    a, u, v, z, w, d = variables
    D, q, pi, W2 = u + v, z + w + d, u * v, z**2 + w**2
    L, next_variables = step(*variables)
    base, r, A = state(*variables)
    next_base, _, _ = state(*next_variables)
    actual = L - base + next_base
    expected = a**4 * (
        17 * a + D / 18 + 77 * q / 9
        + 3 * a**2 - 344 * a * D / 9 + 589 * a * q / 9
        - 2 * D**2 / 27 + 19 * pi / 36 - 239 * D * q / 18
        + 1427 * q**2 / 108 - 287 * W2 / 36
    )
    assert not (actual - expected).terms
    correction = potential(*variables)
    assert not (actual - correction + potential(*next_variables)).terms
    normalized = (
        17 * r / 108 + 2 * r**2 / 15 + D / 405 + 22 * q / 81
        + r * D / 810 + 17 * r * q / 54 + D**2 / 810
        + 11 * pi / 360 + 37 * D * q / 405 - 3 * (q**2 + W2) / 16
    )
    assert not (correction - r**2 * A * normalized).through(5)
    print("step residue and potential through degree 6, normalization through 5")
    print("independent variables", N, "nonzero step coefficients", len(actual.terms))


def verify_upper_identity():
    r = Series.variable(0)
    delta = 1 - r
    poly = (
        13 * delta**4 / 18
        + (13 * delta / 12 + 3 * r / 4) * r**2 * (2 - r)
        - delta / 3
    )
    square = (
        delta * (4 * r - 1)**2 * (9 * r + 8 * delta)
        + (3 * r - 1)**2 * (6 * r**2 + 3 * r * delta + 3 * delta**2)
    )
    assert not (36 * poly - 3 - square).terms
    print("upper-envelope sum of squares through degree 4")


if __name__ == "__main__":
    verify_series()
    verify_upper_identity()
    print("PASS")
