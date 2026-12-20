#!/usr/bin/env python3
"""Proof by rational enclosures for the symmetric h-division family.

The code certifies global optima over all integer r >= k >= 1 and
all Haar mixtures with a symmetric law on the h-division points,
for the finite list of h in main(). See the accompanying paper.
All bounds use Python integers. Running with -O is supported.
"""
from functools import lru_cache
from math import comb


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


SCALE = 10**36


def ceildiv(x, y):
    return -((-x)//y)


class Box:
    """Closed rational interval [lo/SCALE, hi/SCALE]."""

    def __init__(self, lo, hi):
        check(type(lo) is int and type(hi) is int and lo <= hi, "invalid bounds")
        self.lo = lo
        self.hi = hi

    def __add__(self, other):
        x = box(other)
        return Box(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        x = box(other)
        products = (self.lo*x.lo, self.lo*x.hi, self.hi*x.lo, self.hi*x.hi)
        return Box(min(products)//SCALE, ceildiv(max(products), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        x = box(other)
        check(x.lo > 0, "nonpositive denominator")
        lo = self.lo * SCALE // (x.hi if self.lo >= 0 else x.lo)
        hi = ceildiv(self.hi * SCALE, x.lo if self.hi >= 0 else x.hi)
        return Box(lo, hi)

    def __rtruediv__(self, other):
        return box(other) / self

    def error(self, error):
        check(error.lo >= 0, "negative error bound")
        return Box(self.lo-error.hi, self.hi+error.hi)

    def positive_part(self):
        return Box(max(0, self.lo), max(0, self.hi))


def box(x):
    if type(x) is Box:
        return x
    check(type(x) is int, "integer required")
    return Box(x*SCALE, x*SCALE)


def atan_inverse(n):
    x = box(1)/n
    term, total = x, box(0)
    for j in range(36):
        total += (-1)**j * term / (2*j+1)
        term *= x*x
    return total.error(term/73)


PI = 16*atan_inverse(5) - 4*atan_inverse(239)


def log_unit(num, den):
    check(den <= num <= 2*den, "log argument out of range")
    x = box(num-den)/(num+den)
    term, total = x, box(0)
    for j in range(42):
        total += term/(2*j+1)
        term *= x*x
    # Twice the geometric bound on the remaining terms.
    return 2*total + Box(0, (3*term/85).hi)


LOG_TWO = log_unit(2, 1)


@lru_cache(None)
def log_integer(n):
    check(n >= 1, "log of zero")
    b = n.bit_length()-1
    return b*LOG_TWO + log_unit(n, 2**b)


def exp_pos(x):
    check(x.lo >= 0 and x.hi <= 24*SCALE, "exp argument out of range")
    term, total = box(1), box(1)
    for n in range(1, 161):
        term = term*x/n
        total += term
    return total + Box(0, (2*term*x/161).hi)


@lru_cache(None)
def cosine(j, h):
    """cos(2 pi j / h) with a Taylor remainder valid on [0,pi]."""
    check(0 <= j < h, "angle out of range")
    if j == 0:
        return box(1)
    if 2*j == h:
        return box(-1)
    x = PI*(2*min(j, h-j))/h
    term, total = box(1), box(1)
    for n in range(1, 31):
        term = term*x*x/(2*n*(2*n-1))
        total += (-1)**n * term
    result = total.error(term*x*x/(61*62))
    return Box(max(-SCALE, result.lo), min(SCALE, result.hi))


def moment(n):
    if n % 2:
        return box(0)
    return box(comb(n, n//2))/(2**n)


def quadrature(t):
    """Integrate exp(t cos) and cos exp(t cos), also valid on h > 73 nodes."""
    check(0 <= t.lo <= t.hi <= 11*SCALE, "quadrature argument out of range")
    term, value, slope = box(1), box(0), box(0)
    for n in range(73):
        value += term*moment(n)
        slope += term*moment(n+1)
        term = term*t/(n+1)
    tail = 2*term
    return value.error(tail), slope.error(tail)


def decimal_lower(x, places=14):
    check(x >= 0, "printing a negative margin")
    scale = 10**places
    a = x*scale//SCALE
    return f"{a//scale}.{a%scale:0{places}d}"


def prove(h, winner, minimum):
    check(h > 73 and h % 2 and h % 3, "unexpected h")
    u = log_integer(h)
    base, slope = quadrature(u)
    check((base-slope).lo > 2*SCALE, "high resolution test")
    small_mode = quadrature(u - LOG_TWO)[0] + 3
    check(small_mode.hi < base.lo, "k >= 2 not excluded")
    cut = 20
    check(2*cut < h, "two-point bins required")
    coarse = quadrature(log_integer(h-cut))[0]+2
    check(coarse.hi < base.lo, "coarse grids not excluded")
    beta = 8/base
    upper = {(0, 0): base, (cut, 0): coarse, (0, 1): small_mode}
    target = None
    for s in range(1, cut):
        r = h-s
        t = log_integer(r)
        z = h*quadrature(t)[0]/r
        pairs = [(j,j+1) for j in (h*l//s for l in range(s))]
        check(all(r*j//h == r*k//h for j,k in pairs), "duplicate cells")
        check(len({i for pair in pairs for i in pair}) == 2*s, "pair overlap")
        for sign in (-1,1):
            deleted = set()
            drop, removed = box(0), box(0)
            for j,k in pairs:
                # cos(2pi x) increases with distance from the antipode.
                i = min((j,k), key=lambda b: sign*abs(2*b-h))
                deleted.add(i)
                value = sign*cosine(i,h)
                drop += 1/exp_pos(t*(1-value))
                removed += value
            grid = z-drop
            correction = beta*t*removed.positive_part()/r
            upper[s,sign] = grid*exp_pos(correction)
            if s == winner and sign == -1:
                check(removed.hi < 0, "a positive Haar weight could improve the target")
                check(deleted == {(-j)%h for j in deleted}, "target not symmetric")
                check(all(abs(2*j-h) != abs(2*k-h) for j,k in pairs), "tie in target")
                target = grid
    check(target is not None, "missing target")
    del upper[winner,-1]
    second = max(upper, key=lambda pair:upper[pair].hi)
    margin = target.lo - upper[second].hi
    check(margin > 0, ("competing parameter", h, second))
    check(margin * 10**11 >= minimum * SCALE, ("table gap", h, second))
    print(f"h={h} k=1 r={h-winner} s={winner} sign=-1 "
          f"competing bound={second} exp-gap>={decimal_lower(margin)}")


def main():
    # The last column is 10**11 times the lower bound in Proposition 6.
    cases = (
        (101, 1, 2_234_675_000),
        (1009, 1, 1_167_207_000),
        (23573, 1, 98_099),
        (23579, 3, 16_153),
        (23581, 1, 953_350),
        (23585, 3, 130_359),
        (23629, 1, 38_262),
        (23635, 3, 75_913),
        (25001, 3, 25_844_280),
    )
    for h, s, minimum in cases:
        prove(h, s, minimum)
    print("Rational enclosure checks passed.")


if __name__ == "__main__":
    main()
