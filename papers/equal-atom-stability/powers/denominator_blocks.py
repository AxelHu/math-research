"""Check the integrated recurrence against the inverse-variable calculation.

All arithmetic is over the rationals. The finite test is independent of
the Lean proof of nonvanishing at every index.
"""

from fractions import Fraction
from math import comb

from finite_tails import mass_coefficients


def integrated(bound):
    h = []
    for m in range(2, bound + 3):
        value = Fraction(2 * (-1) ** m, m)
        for j in range(2, m // 2 + 1):
            value -= Fraction(comb(m - 1 - j, j - 1), j) * h[m - 1 - j]
        h.append(value)
    return h


def odd_primes(limit):
    for p in range(3, limit + 1, 2):
        if all(p % d for d in range(3, p, 2) if d * d <= p):
            yield p


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to retain the checks.")
    h = integrated(519)
    inverse = mass_coefficients(120)
    assert h[:121] == [2**n * c for n, c in enumerate(inverse)]
    assert all(h)
    for p in odd_primes(521):
        for m, value in enumerate(h, 2):
            k, r = divmod(m, p)
            scaled = p**k * value
            assert scaled.denominator % p
            if k and r <= 1:
                assert scaled.numerator % p
    print("520 coefficients and every odd prime through 521 passed")


if __name__ == "__main__":
    main()
