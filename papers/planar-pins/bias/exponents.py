"""Rational checks for the variable trace order in bias.tex.
All upper bounds for losses use the largest permitted xi.
The uniform inequalities first give an algebraic certificate for every b.
The final loop is a cross-check at a selection of rational b values.
"""
from fractions import Fraction as F


def verify(condition):
    """Run the checks even under python -O. The traceback identifies the test."""
    if not condition:
        raise ArithmeticError("A required exponent inequality failed.")


def uniform_bounds():
    # Bound k by 100 log_2(8 b/m). Growth and decay each take
    # at most 46 log_2(8 b/m) + 1 steps, plus one for k.
    verify(F(65, 64) ** 46 > 2)
    verify(F(64, 63) ** 46 > 2)
    verify((100 - 2 * 46) * 3 > 3)
    # Express losses in units of d_j.  m/d_j <= 9.
    verify(F(63, 64) / 8 > F(1, 9))
    m = F(9)
    xi = m / 2_000
    eta = xi / 100
    verify(F(1, 16) - F(1, 64) - 2 * xi > F(1, 30))
    verify(F(1, 30) - F(2, 100) > F(1, 100))
    verify(F(1, 100) > F(3, 2) * xi)
    verify((1 - F(1, 32) - 4 * xi) / 2 > F(1, 100))
    verify(F(1, 16) - F(1, 64) - 2 * m / 800 > 0)
    verify(F(1, 6) - F(1, 24) - m / 1_000 - 8 * eta / 3 > F(1, 10))
    verify(F(7, 2) * (1 - F(1, 32)) > F(1, 10))
    verify(F(1, 64) + F(65, 64 * 200) < F(1, 32))
    verify(F(1, 64) + F(1, 64 * 200) < F(1, 60) < F(1, 50))
    # Final three exponents in units of m.
    verify(F(1, 4) + F(1, 1_600) + F(1, 2_000) < F(26, 100))
    verify(2 * 100 * F(3, 2_000) == F(3, 10))
    verify(F(26, 100) + F(3, 10) < F(6, 10))
    # Near part and shell summations, back in units of d_j.
    verify(4 * xi < 1)
    verify(F(1, 30) > 3 * F(1, 100))
    verify(F(63, 64) / 2 > F(1, 16))
    print("Uniform inequalities verified.")


def join():
    # Units of m. The ratio xi/m is maximized at ell_b = 1.
    xi = F(1, 2_000)
    eta = xi / 100
    verify(3 * xi < 1)
    verify(2 * xi + eta < 1)
    verify(F(9, 128) > xi)
    verify(eta <= F(1, 10_000))
    # The contact and envelope losses below are in units of eta.
    verify(9 * F(1, 20) + 3 * F(1, 10) == F(3, 4))
    verify(8 * F(1, 20) + 2 * F(1, 10) == F(3, 5))
    # Incidences and the two final squared norm powers.
    verify(12 * eta + xi == F("0.00056"))
    verify(F("0.3") - F(1, 2) + 12 * eta + xi < F("-0.19"))
    verify(-F(1, 2) + F(14, 100) < 0)  # Coefficient of xi.
    verify(-xi / 2 + 14 * eta < 0)
    verify(xi / 2 + 2 * eta - F("0.19") < 0)
    # rho/(wm/ell_b) and the old/new symmetric constants.
    verify(eta / 20 == F(1, 4_000_000) > F(1, 5_000_000))
    verify(F(1, 8) / 5_000_000 == F(1, 40_000_000))
    verify(F(1, 8) / 25_000_000 == F(1, 200_000_000))
    # w >= 10^-4 gives b/m <= 5000 and ell_b < 6.
    verify(F(1, 2) / F(1, 10_000) == 5_000 < 2 ** 13)
    verify(1 + F(13, 3) < 6)
    verify(F(1, 10_000) / (6 * 5_000_000) > F(1, 10 ** 12))
    verify(F(1, 250_000) > F(1, 10 ** 12))
    # w >= 1/40 gives b/m <= 20 and ell_b < 5/2.
    verify(F(1, 2) / F(1, 40) == 20)
    verify(20 ** 2 < 2 ** 9)
    verify(1 + F(9, 6) == F(5, 2))
    c = F(1, 500_000_000)
    verify(F(1, 40) / (F(5, 2) * 5_000_000) == c)
    # For w < 1/40 use Preprint 279 with the conservative bound m <= 1.
    verify(F(3, 2) - F(1, 80) - c > F(743, 500))
    verify(2 * c < 1)
    verify(F(3, 2) - F(7, 500) == F(743, 500))
    print("Angular, symmetric and endpoint constants verified.")


def scales(b):
    verify(0 < b < F(1, 2))
    m = min(b, 1 - 2 * b)
    s = 2 * b - m / 8
    verify(s / 2 - m / 128 == b - 9 * m / 128)
    k = 1
    while s > m / 8:
        d = min(s, 2 * b - s)
        sn = s - d / 64
        dn = min(sn, 2 * b - sn)
        verify(dn >= m / 9)
        verify(s / 2 - d / 16 > sn / 2 - dn / 16)
        verify(s - d / 32 < sn - dn / 200 < s - d / 200)
        verify(0 < s - d / 200 - (sn - dn / 200) < d / 60)
        s = sn
        k += 1
    verify(m / 9 <= s <= m / 8)
    verify(2 ** k <= (8 * b / m) ** 100)
    print(f"b={str(b):12} m={str(m):12} k={k}")


if __name__ == "__main__":
    uniform_bounds()
    join()
    sample = (
        F(1, 100), F(1, 4), F(1, 3), F(2, 5),
        F(39, 80), F(49, 100), F(4999, 10000), F(9999, 20000),
    )
    for value in sample:
        scales(value)
