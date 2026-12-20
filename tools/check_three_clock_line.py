#!/usr/bin/env python3
"""Independent one-variable coefficient checks for the three-clock addendum.

Unpacked signed polynomials in the basis 1, sqrt(2), sqrt(3), sqrt(6).
Each rational operation keeps its own denominator. The two labels of
unit height are grouped before expansion.
"""
from dataclasses import dataclass
from math import isqrt

ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
SCALE = 10**50
ROOTS = [isqrt(d * SCALE**2) for d in (1, 2, 3, 6)]


def add(p, q):
    out = []
    for i in range(max(len(p), len(q))):
        a = p[i] if i < len(p) else ZERO
        b = q[i] if i < len(q) else ZERO
        out.append(tuple(x + y for x, y in zip(a, b)))
    return tuple(out)


def product(p, q):
    out = [[0]*4 for _ in range(len(p) + len(q) - 1)]
    for i, (a, b, c, d) in enumerate(p):
        for j, (e, f, g, h) in enumerate(q):
            t = out[i+j]
            t[0] += a*e + 2*b*f + 3*c*g + 6*d*h
            t[1] += a*f + b*e + 3*(c*h + d*g)
            t[2] += a*g + c*e + 2*(b*h + d*f)
            t[3] += a*h + d*e + b*g + c*f
    return tuple(map(tuple, out))


def rational(value):
    if isinstance(value, int):
        return Fraction(((value, 0, 0, 0),))
    return value


@dataclass(frozen=True)
class Fraction:
    num: tuple
    den: tuple = (ONE,)

    def __add__(self, other):
        other = rational(other)
        return Fraction(add(product(self.num, other.den), product(self.den, other.num)),
                        product(self.den, other.den))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return (-1)*self + other

    def __mul__(self, other):
        other = rational(other)
        return Fraction(product(self.num, other.num), product(self.den, other.den))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = rational(other)
        return Fraction(product(self.num, other.den), product(self.den, other.num))

    def __rtruediv__(self, other):
        return rational(other)/self

    def __pow__(self, n):
        out = rational(1)
        for _ in range(n):
            out = out*self
        return out


u = Fraction((ZERO, ONE))
a = Fraction(((0, 1, 0, 0),))
b = Fraction(((0, 0, 1, 0),))
gain = 63 + 6*b - 18*a - 18*a*b
chi = (102*a + 78*a*b - 270 - 37*b)/12
gamma = (1467*a + 1029*a*b - 3606 - 565*b)/144
delta = (1535 + 427*b - 819*a - 449*a*b)/576


def low(n, s, m):
    k = a if n == 2 else b
    return s*(3*n*m+s**2)/(k*(n*m+3*s**2))


def high(n, s, m):
    k = a if n == 2 else b
    return ((n*m)**2+6*n*m*s**2+s**4)/(4*k*s*(n*m+s**2))


def phi(x, A, B, L):
    return (1 + x/L - 2*x/(L+x+A+B))/(A*B+x*L)


def error(root):
    x = 1+u
    s = x+2
    h = x**2+2
    m = x**2+1
    L = root(3, s, h)
    B = root(2, x+1, m)
    first = s**2/h
    middle = (2*s*x**3/(L+a)**2 + 2*s*(x+1)**2/(m*(L+B)**2))/h
    final_high = s*(x+1)**2/((s+x)*m**2) * phi(x, B, B, L)**2
    final_unit = 2*s*(x+1)*x**3/((s+1)*m) * phi(1, a, B, L)**2
    bound = first + middle + final_high + final_unit
    return (gain-bound)*x**2 - chi*u**2


def positive(v):
    return sum(c*z + min(c, 0) for c, z in zip(v, ROOTS)) > 0


def check(label, value, first):
    for i, c in enumerate(value.den):
        assert c == ZERO or positive(c), (label, "denominator", i)
    assert positive(value.den[0])
    support = []
    for i, c in enumerate(value.num):
        if c != ZERO:
            assert positive(c), (label, "numerator", i, c)
            support.append(i)
    assert support[0] == first
    assert support == list(range(first, support[-1]+1))
    print(label, "positive degrees", first, "through", support[-1],
          "denominator degree", len(value.den)-1)


def main():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    for d, z in zip((1, 2, 3, 6), ROOTS):
        assert z*z <= d*SCALE**2 < (z+1)**2
    assert positive(gamma.num[0]) and positive(delta.num[0])
    lo = error(low)
    hi = error(high)
    check("cubic upper", gamma*u**3-hi, 4)
    check("quartic lower", lo-gamma*u**3+delta*u**4, 5)
    check("quintic upper", gamma*u**3-delta*u**4+10*u**5-hi, 5)
    print("PASS")


if __name__ == "__main__":
    main()
