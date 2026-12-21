"""Exact arithmetic margins for the single-list argument in bias.tex.
These affine tests use w=0 only as a closure endpoint.
"""
from fractions import Fraction as F


def verify(condition):
    """Run the checks even under python -O. The traceback identifies the test."""
    if not condition:
        raise ArithmeticError("A required exponent inequality failed.")


def check(w):
    verify(0 <= w <= F("0.0001"))
    t0 = F(1, 2) + F(3, 2) * w
    s0 = F(3, 2) - w / 2
    eta = F("0.0001")
    rho = eta * w / 20
    s, t = s0 - rho, t0 - rho
    power = F("0.6") * w
    restart = eta / 10
    verify(9 * rho + 3 * restart < eta)
    verify(8 * rho + 2 * restart < eta)
    verify((1 - w) / 2 > F("0.49"))
    mask = F("0.001")
    sec = F("0.001")
    radius = F("0.001")
    verify(mask - 2 * eta > F("0.7") * w)
    verify(radius / 2 - eta > F("0.7") * w)
    verify((t - F(1, 2)) / 2 >= F("0.7") * w)
    verify(F("0.5") - F("0.446") - eta > F("0.7") * w)
    # Check slopes of expressions vanishing at zero.
    verify(F("0.75") - eta / 40 > F("0.7"))
    verify(F("0.1") - eta / 20 > 0)
    verify(1 - eta / 10 > 0)
    verify(F(1, 250_000) < eta / 20)
    if w > 0:
        verify(F(0) < w / 250_000 < rho)
        verify(s + t > 2)
        verify(power < F("0.7") * w)
        verify(s - F("1.5") + power > 0)
    verify(F(1, 3) * s + F(2, 3) * (F("0.49") - eta) - sec > F("0.82"))
    print(f"Verified profile and source margins at w={w}.")


def trace():
    moment = 700
    delta = F("0.0005")
    eta = F("0.0001")
    verify(F("0.0025") > 3 * F("0.00075"))
    verify(F("0.00075") > F("0.7") * F("0.0001"))
    # Fresnel scale q_0 = R^-0.48 and the cost on outer shells.
    verify(F("0.446") < F("0.48"))
    verify(1 - 2 * F("0.48") == F("0.04"))
    for j in range(861):
        s = F("0.90") - F("0.001") * j
        low = s - F("0.002")
        if j < 860:
            next_u = s - F("0.001") - F("0.0005")
            verify(low < next_u < s - F("0.0005"))
        der = s / 2 - F("0.004")
        verify(F(0) < der <= F("0.446"))
        verify(der < low * (F("0.5") - 2 * delta))
        verify(der - low / 2 + F("0.0005") == F("-0.0025"))
        verify(low / 2 - F("0.0005") > F("0.00075"))
        cost = eta + eta / 3 + F(2, 3) * F("0.005")
        verify(cost < F("0.0035"))
        verify(F("0.0035") - min(s, 1 - s) / 6 < F("-0.003"))
        verify(low * F("-3.5") < F("-0.003"))
        verify(s + eta - F("0.00075") * (2 * moment - 2) < 0)
    verify(s == F("0.04"))
    verify(1 - F("0.9") + s + eta == F("0.1401") < F("0.141"))
    verify(F("0.141") + F("1.2") * moment * F("0.0001") < F("0.23"))
    verify(F("0.5") + F("0.23") - F("0.82") == F("-0.09"))
    print("Verified 861 scales and both trace losses.")


if __name__ == "__main__":
    print("w=0 tests the arithmetic boundary only.")
    check(F("0.0"))
    check(F("0.0001"))
    trace()
