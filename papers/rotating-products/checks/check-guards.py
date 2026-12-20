#!/usr/bin/env python3
"""Exact stress tests for the matrix and translation arguments of #266.

No data, packages or numerical tolerances are required. See README.md for
the two families of similarities and the scope of the tests.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class GI:
    """Gaussian integer."""

    x: int
    y: int = 0

    def __add__(self, other):
        return GI(self.x + other.x, self.y + other.y)

    def __sub__(self, other):
        return GI(self.x - other.x, self.y - other.y)

    def __mul__(self, other):
        x, y = self.x, self.y
        u, v = other.x, other.y
        return GI(x * u - y * v, x * v + y * u)

    def __pow__(self, n):
        assert n >= 0
        result = GI(1)
        factor = self
        while n:
            if n % 2:
                result = result * factor
            factor = factor * factor
            n //= 2
        return result

    def bar(self):
        return GI(self.x, -self.y)

    def norm2(self):
        return self.x * self.x + self.y * self.y

    def exact_div(self, other):
        v = self * other.bar()
        q = other.norm2()
        assert v.x % q == v.y % q == 0
        return GI(v.x // q, v.y // q)

    def nearest_div(self, other):
        v = self * other.bar()
        q = other.norm2()
        return GI((v.x + q // 2) // q, (v.y + q // 2) // q)

    def residue(self):
        """The residue i = -2 modulo the Gaussian prime 2+i."""
        return (self.x - 2 * self.y) % 5


A = GI(2, 1)
B = GI(2) * A.bar()
CORRECTIONS = (GI(0), GI(1), GI(0, -1), GI(0, 1), GI(-1))


def encode(numerator, length):
    """Write numerator / B^(length-1) with bounded base A/B digits."""
    denominator = B ** (length - 1)
    assert numerator.norm2() <= denominator.norm2()
    digits = []
    for _ in range(length - 1):
        near = numerator.nearest_div(denominator)
        rest = numerator - near * denominator
        extra = rest.residue() * pow(denominator.residue(), -1, 5) % 5
        digit = near + CORRECTIONS[extra]
        digits.append(digit)
        numerator = (numerator - digit * denominator).exact_div(A)
        denominator = denominator.exact_div(B)
    digits.append(numerator)
    assert all(abs(z.x) <= 5 and abs(z.y) <= 5 for z in digits)
    return digits


def decode(digits):
    """Horner evaluation, returning the numerator over B^(length-1)."""
    v = digits[-1]
    b = B
    for z in reversed(digits[:-1]):
        v = z * b + A * v
        b = b * B
    return v


def sparse_flip(n):
    """Two n-letter translations agree in total after one half-turn."""
    assert n % 20 == 0 and n >= 20
    ell = n // 10
    p = A ** 2 * (A.bar() ** (ell - 2))
    q = GI(-(2 ** (n + ell))) * (A.bar() ** ell)
    first = encode(p, n)
    second = encode(q, n)
    u, v = decode(first), decode(second)
    assert u == p and v == q and u != GI(0) and v != GI(0)

    # u/B^(n-1) + (A/B)^n conjugate((A/B)^(ell-1) v/B^(n-1))/2 = 0.
    term1 = GI(2) * u * (B ** n) * (B.bar() ** (n + ell - 2))
    term2 = (A ** n) * (A.bar() ** (ell - 1)) * v.bar() * (B ** (n - 1))
    assert term1 + term2 == GI(0)
    # Omitting the flip while preserving the length breaks the equality.
    assert u * (B ** (n + ell)) + v * (A ** (n + ell)) != GI(0)

    # The input state after the first block is u*B/A^n.
    z = u * B
    order = 0
    while z.residue() == 0:
        z = z.exact_div(A)
        order += 1
    assert order - n == 2 - n

    # The orthogonal action is monomial over Q_5 in the coordinates
    # x+iy, x-iy, z. Its exterior norms in degrees one and two are
    # 5^abs(k), with k the signed sum of the U letters.
    sequence = "U" * n + "V" + "U" * (ell - 1 + n)
    k, sign = 0, 1
    for letter in sequence:
        if letter == "U":
            k += sign
        else:
            sign = -sign
    assert abs(k) == ell - 1
    max_digit = max(max(abs(z.x), abs(z.y)) for z in first + second)
    print(f"sparse flip  n={n:4d}  guard pair={ell:3d}  ord_a(x)={2-n:5d}  "
          f"max digit coordinate={max_digit}  exact cancellation")


# Taylor series of rotations represented by integer matrix coefficients.
ZERO = (0,) * 9
ONE = (1, 0, 0, 0, 1, 0, 0, 0, 1)
GENERATORS = (
    (0, 0, 0, 0, 0, -1, 0, 1, 0),
    (0, 0, 1, 0, 0, 0, -1, 0, 0),
    (0, -1, 0, 1, 0, 0, 0, 0, 0),
)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def times(a, b):
    return tuple(
        sum(a[3 * i + w] * b[3 * w + j] for w in range(3))
        for i in range(3) for j in range(3)
    )


def transpose(series):
    return [tuple(c[3 * j + i] for i in range(3) for j in range(3)) for c in series]


def truncated_product(a, b):
    assert len(a) == len(b)
    out = [ZERO] * len(a)
    for i, x in enumerate(a):
        if x == ZERO:
            continue
        for j, y in enumerate(b[:len(a) - i]):
            if y != ZERO:
                out[i + j] = add(out[i + j], times(x, y))
    return out


def cayley(generator, last):
    # I + (2t J + 2t^2 J^2) / (1 + t^2).
    square = times(generator, generator)
    terms = [ONE]
    for k in range(1, last + 1):
        terms.append(scale(2 * (-1) ** ((k - 1) // 2),
                           generator if k % 2 else square))
    return terms


def commutator(a, b):
    ab = truncated_product(a, b)
    aba_inv = truncated_product(ab, transpose(a))
    return truncated_product(aba_inv, transpose(b))


def taylor_tower(level):
    last = 2 ** level + 2
    axes = [cayley(g, last) for g in GENERATORS]
    previous = None
    for k in range(level + 1):
        order = 2 ** k
        for i, matrix in enumerate(axes):
            assert truncated_product(matrix, transpose(matrix)) == [ONE] + [ZERO] * last
            assert matrix[:order] == [ONE] + [ZERO] * (order - 1)
            assert matrix[order] == scale(2 ** order, GENERATORS[i])
        # The terminal translation is e_y, so column 1 is the difference
        # from the idle word, up to the common scale 2^(-4^k).
        coeffs = [tuple(c[3 * i + 1] for i in range(3)) for c in axes[0]]
        first = next(j for j, row in enumerate(coeffs) if j and any(row))
        assert first == order
        if previous is not None:
            # Present the higher-order run first. The least Taylor order
            # is attained in the second run, away from the first difference.
            assert min((first, 1), (previous, 2)) == (2 ** (k - 1), 2)
        previous = first
        print(f"Taylor tower  length={2 * 4 ** k + 1:5d}  first nonzero order={first:3d}")
        if k < level:
            axes = [commutator(axes[(i + 1) % 3], axes[(i + 2) % 3])
                    for i in range(3)]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for length in (20, 40, 100, 200, 500, 1000):
        sparse_flip(length)
    taylor_tower(6)
    print("All exact checks passed.")
