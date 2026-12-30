"""Illustrations only. Solve the two Poisson equations in the rank manuscript.

Run with Python 3 and mpmath. Numbers are rounded, not interval certificates.
For each indicated r the two unknowns are the optimizing shift and total mass.
"""
from mpmath import mp

mp.dps = 50


def equations(shift, mass, r):
    def phi(x):
        if not r:
            return -mp.log(x)
        return mp.expm1(-r * mp.log(x)) / r

    difference = -phi(mass)
    derivative = mass ** (-1 - r)
    probability = mp.exp(-mass)
    current = phi(shift)
    for k in range(512):
        following = phi(shift + k + 1)
        difference += probability * current
        derivative += probability * (following - current)
        current = following
        probability *= mass / (k + 1)
        if k > mass and probability < mp.eps**2:
            return difference, derivative
    raise ArithmeticError("Increase the number of Poisson probabilities")


def peak(r, guess):
    ell = (1 + r) / 2
    c, mass = mp.findroot(lambda a, s: equations(a, s, r), (ell, guess))
    assert ell < c < 1 and mass > c
    assert max(abs(e) for e in equations(c, mass, r)) < mp.mpf("1e-40")
    print(*(mp.nstr(x, 17) for x in (r, mass, c, c - ell)))


if __name__ == "__main__":
    print("r S* C C-ell")
    for order, start in [("-0.9", 2), ("-0.5", 3), ("0", 5),
                         ("0.5", 8), ("0.99", 15), ("0.99999", 23)]:
        peak(mp.mpf(order), start)
