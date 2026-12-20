#!/usr/bin/env python3
"""Exact rational interval checks for the two-indicator formulas in #202."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ArithmeticError(message)


def floor_root(n: int, k: int) -> int:
    """Return floor(n**(1/k)) using integers alone."""
    if k == 1:
        return n
    if k == 2:
        return isqrt(n)
    lo, hi = 0, 1 << ((n.bit_length() + k - 1) // k)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return lo


def power_bracket(x: Q, exponent: Q) -> tuple[Q, Q]:
    """Outward rounding with endpoint verification by integer powers."""
    require(x >= 0 and exponent > 0, "invalid power")
    scale = 10**38
    a, b = exponent.numerator, exponent.denominator
    num = x.numerator**a * scale**b
    den = x.denominator**a
    n = floor_root(num // den, b)
    require(n**b * den <= num < (n + 1)**b * den, "root bracket")
    return Q(n, scale), Q(n + 1, scale)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self) -> None:
        require(self.lo <= self.hi, "empty interval")

    def __add__(self, other: Interval) -> Interval:
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: Interval) -> Interval:
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: Interval) -> Interval:
        require(min(self.lo, other.lo) >= 0, "product outside positive quadrant")
        return Interval(self.lo * other.lo, self.hi * other.hi)

    def __truediv__(self, other: Interval) -> Interval:
        require(self.lo >= 0 and other.lo > 0, "division outside positive quadrant")
        return Interval(self.lo / other.hi, self.hi / other.lo)

    def __pow__(self, exponent: Q) -> Interval:
        lo = power_bracket(self.lo, exponent)[0]
        hi = power_bracket(self.hi, exponent)[1]
        return Interval(lo, hi)

    def display(self, digits: int = 10) -> str:
        scale = 10**digits
        lo = self.lo * scale // 1
        hi = -((-self.hi * scale) // 1)
        return f"[{lo},{hi}]/{scale}"


def point(x: Q | int) -> Interval:
    return Interval(Q(x), Q(x))


ONE = point(1)


def evaluate(q: Q, weight: Q, t: Interval) -> tuple[Interval, Interval, Interval]:
    """Return a derivative sign test and the two candidate constants."""
    p = q / (q - 1)
    u = 1 / q
    beta = 1 / p
    c = point(weight)**beta
    d = point(1 - weight)**beta
    r = t**u
    s = (ONE - t)**u
    x1, x2 = c * r, d * (ONE - s)
    y1, y2 = c * (ONE - r), d * s
    nx = (x1**p + x2**p)**beta
    ny = (y1**p + y2**p)**beta
    u_gap = (x1 / nx)**(p - 1) - (y1 / ny)**(p - 1)
    v_gap = (y2 / ny)**(p - 1) - (x2 / nx)**(p - 1)
    sign = c * u_gap * s**(q - 1) - d * v_gap * r**(q - 1)
    return sign, (nx + ny)**p, ONE + (c + d - ONE)**p


def check_example() -> None:
    q = Q(2)
    left = 9 * 21**2 + 16 * 4**2
    right = 9 * 11**2 + 16 * 14**2
    require(left == right == 4225, "assignment costs")
    root = point(13)**Q(1, 2)
    ratio = (point(82) + point(20) * root)**q / point(5 * left)
    unit = ONE + (point(3) / point(5)**Q(1, 2) - ONE)**q
    require(ratio.lo > unit.hi, "rational witness has no strict gain")
    require(Q(36055, 10000)**2 < 13 and Q(22361, 10000)**2 > 5, "square bounds")
    lower = (82 + 20 * Q(36055, 10000))**2 / (5 * left)
    upper = Q(19, 5) - 6 / Q(22361, 10000)
    require(lower > upper, "short hand calculation")
    print("rational witness D", left, "ratio", ratio.display(), "unit", unit.display())

def check_order(q: Q) -> None:
    half = Q(1, 2)
    sign, at_center, unit_center = evaluate(q, half, point(half))
    require(sign.lo <= 0 <= sign.hi, "center derivative")
    require(at_center.lo <= unit_center.hi and at_center.hi >= unit_center.lo,
            "equal-weight values")
    previous = unit_center
    for weight in (Q(11, 20), Q(2, 3), Q(4, 5), Q(19, 20), Q(99, 100)):
        lo, hi = half, weight
        require(evaluate(q, weight, point(lo))[0].lo > 0, "left derivative")
        require(evaluate(q, weight, point(hi))[0].hi < 0, "right derivative")
        for _ in range(52):
            mid = (lo + hi) / 2
            sign = evaluate(q, weight, point(mid))[0]
            if sign.lo > 0:
                lo = mid
            elif sign.hi < 0:
                hi = mid
            else:
                raise ArithmeticError("increase interval precision")
        t = Interval(lo, hi)
        sign, unrestricted, unit = evaluate(q, weight, t)
        require(sign.lo <= 0 <= sign.hi, "derivative bracket")
        require(unrestricted.lo > unit.hi, "strict cost improvement")
        require(previous.lo > unrestricted.hi, "decrease away from equal weights")
        previous = unrestricted
        ratio = t / (ONE - t) * point((1 - weight) / weight)
        require((1 - weight) / weight < ratio.lo <= ratio.hi < 1, "height ratio")
        if weight == Q(4, 5):
            print(f"q={q} weight={weight} t*={t.display()}",
                  f"K_ind={unrestricted.display()} K_unit={unit.display()}",
                  f"h1/h2={ratio.display()}")
        if q == 2 and weight == Q(4, 5):
            require(Q('0.6930300') < lo < hi < Q('0.6930302'), "sample peak")
            require(Q('1.1244474') < unrestricted.lo < unrestricted.hi < Q('1.1244476'),
                    "sample optimum")


def main() -> None:
    check_example()
    orders = (Q(11, 10), Q(6, 5), Q(3, 2), Q(2), Q(3), Q(5), Q(10))
    for order in orders:
        check_order(order)
    print("verified", len(orders), "equal-weight centers and", 5 * len(orders),
          "strict peak brackets")
    print("TWO_INDICATORS_PASS")


if __name__ == "__main__":
    main()
