#!/usr/bin/env python3
"""Exact coefficient certificate for the three-indicator clock inequality.

Each positive expression has four integer coordinates in the basis
1, sqrt(2), sqrt(3), sqrt(6). We evaluate each coordinate at
u = 10^WIDTH, v = u^STRIDE. There is no carry between coefficients,
as checked independently by evaluating both sides at (1,1).
"""
from dataclasses import dataclass
from decimal import Decimal, Inexact, Rounded, localcontext
from math import isqrt

STRIDE = 154
WIDTH = 150
SCALE = 10**40


class Radical:
    """An element of the nonnegative integer span of the four basis vectors."""

    __slots__ = ("coeff",)

    def __init__(self, a, b=0, c=0, d=0):
        self.coeff = tuple(Decimal(t) for t in (a, b, c, d))

    def __add__(self, other):
        if isinstance(other, int):
            other = Radical(other)
        return Radical(*(a + b for a, b in zip(self.coeff, other.coeff)))

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            assert other >= 0
            return Radical(*(a * other for a in self.coeff))
        result = [Decimal(0)] * 4
        for i, a in enumerate(self.coeff):
            if a:
                for j, b in enumerate(other.coeff):
                    if b:
                        result[i ^ j] += a * b * (1, 2, 3, 6)[i & j]
        return Radical(*result)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n in (2, 3)
        return self * self if n == 2 else self * self * self


@dataclass(frozen=True)
class Ratio:
    num: Radical
    den: Radical

    def __add__(self, other):
        return Ratio(self.num * other.den + self.den * other.num, self.den * other.den)


ROOT2 = Radical(0, 1)
ROOT3 = Radical(0, 0, 1)


def root(n, s, h):
    """The lower rational approximation in the paper."""
    assert n in (2, 3)
    d = ROOT2 if n == 2 else ROOT3
    return Ratio(s * (3*n*h + s*s), d * (n*h + 3*s*s))


def certificate(u, v):
    x = (1+u+v, 1+v, Radical(1))
    s = sum(x)
    h = sum(t*t for t in x)
    r = root(3, s, h)
    m = [sum(x[j]**2 for j in range(3) if j != i) for i in range(3)]
    a = [root(2, sum(x[j] for j in range(3) if j != i), m[i]) for i in range(3)]
    early = Ratio(s*s, Radical(1))
    late = Ratio(Radical(0), Radical(1))
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        first = r.num * a[i].den + r.den * a[i].num
        early += Ratio(s * x[i]**3 * (x[j]+x[k])**2 * r.den**2 * a[i].den**2,
                       m[i] * first**2)

        ab = a[j].num * a[k].den + a[k].num * a[j].den
        bb = a[j].den * a[k].den
        aa = a[j].num * a[k].num
        t = (r.num + x[i] * r.den) * bb + r.den * ab
        w = r.den * aa + x[i] * r.num * bb
        f = ((r.num**2 + x[i]**2 * r.den**2) * bb
             + r.den * (r.num + x[i] * r.den) * ab)
        late += Ratio(s * (x[i]+x[j]) * (x[i]+x[k]) * (x[j]*x[k])**3
                      * f**2 * (r.den*bb)**2,
                      (s+x[i]) * m[j] * m[k] * (t*w)**2)
    bound = Ratio(early.num, h * early.den) + Ratio(late.num, r.num**2 * late.den)
    h0 = x[0]**2 * x[1]**2
    q0 = (u*x[1])**2 + u*v*x[0]*x[1] + (v*x[0])**2
    f = 12 * bound.den * h0
    g = bound.den * q0
    lhs = f * (63 + 6*ROOT3) + g * (270 + 37*ROOT3)
    rhs = (f * (18*ROOT2 + 18*ROOT2*ROOT3) + 12 * bound.num * h0
           + g * (102*ROOT2 + 78*ROOT2*ROOT3))
    return lhs, rhs


def digits(integer):
    text = format(integer, "f")
    assert text.isdecimal() and len(text) <= WIDTH * STRIDE**2
    text = text.zfill(WIDTH * STRIDE**2)
    return [int(text[i-WIDTH:i]) for i in range(len(text), 0, -WIDTH)]


def blocks():
    with localcontext() as ctx:
        ctx.prec = WIDTH * STRIDE**2
        ctx.Emax = ctx.prec + 10
        ctx.traps[Inexact] = True
        ctx.traps[Rounded] = True
        totals = certificate(Radical(1), Radical(1))
        for side in totals:
            assert sum(side.coeff) < Decimal(10)**WIDTH
        expressions = certificate(Radical(Decimal(f"1E{WIDTH}")),
                                  Radical(Decimal(f"1E{WIDTH * STRIDE}")))
        result = []
        for side, total in zip(expressions, totals):
            cols = [digits(t) for t in side.coeff]
            assert tuple(map(sum, cols)) == total.coeff
            result.append(cols)
        return result


def main():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    sqrt = [isqrt(k * SCALE**2) for k in (1, 2, 3, 6)]
    for z, k in zip(sqrt, (1, 2, 3, 6)):
        assert z*z <= k*SCALE**2 < (z+1)**2
    one, a, b, c = sqrt
    chi = -270*one + 102*a - 37*b + 78*c
    assert 1020086182 * 12 * SCALE < (chi-37) * 10**10
    assert (chi+180) * 10**10 < 1020086183 * 12 * SCALE
    gain = 63*one + 6*b - 18*a - 18*c
    assert 12818817842 * 3 * SCALE < (gain-36) * 10**10
    assert (gain+6) * 10**10 < 12818817843 * 3 * SCALE
    assert 3*one - 3*(a+1) + b > 0
    assert 6*a - 3*(b+1) - 3*one > 0
    assert 6*b - 9*(a+1) + 3*one > 0
    print("verified chi, sharp ratio and positive equality masses")
    lhs, rhs = blocks()
    positive = 0
    cubic = 0
    max_degree = 0
    for index in range(STRIDE**2):
        degree = index % STRIDE + index // STRIDE
        a = [l[index]-r[index] for l, r in zip(lhs, rhs)]
        if any(a):
            lo = sum(c*t + min(c, 0) for c, t in zip(a, sqrt))
            assert lo > 0 and 3 <= degree <= 153
            positive += 1
            cubic += int(degree == 3)
            max_degree = max(max_degree, degree)
            if degree == 3:
                print("cubic monomial", index % STRIDE, index // STRIDE, "positive")
    assert (positive, cubic, max_degree) == (11401, 4, 153)
    print("positive coefficients", positive)
    print("all other coefficients vanish")
    print("maximum degree", max_degree)
    print("PASS")


if __name__ == "__main__":
    main()
