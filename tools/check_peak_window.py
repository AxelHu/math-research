"""Rational enclosures for the exact two-cycle endpoints of paper 163.

All arithmetic rounds outwards to multiples of 10^-70.  The program
also tests actual finite periodic sums on each side of every endpoint.
It does not rely on libm, on floating point estimates or on the Lean code.
"""
from dataclasses import dataclass
from math import factorial

P = 70
Q = 10**P


def ceil_div(a, b):
    assert b > 0
    return -((-a) // b)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def __post_init__(self):
        assert self.lo <= self.hi

    @classmethod
    def lift(cls, n):
        if isinstance(n, cls):
            return n
        assert isinstance(n, int)
        return cls(n*Q, n*Q)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        x = self.lift(other)
        return Interval(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        x = self.lift(other)
        products = [i*j for i in (self.lo, self.hi) for j in (x.lo, x.hi)]
        return Interval(min(products)//Q, ceil_div(max(products), Q))

    __rmul__ = __mul__

    def __truediv__(self, other):
        x = self.lift(other)
        assert x.lo > 0
        low = min((i*Q)//j for i in (self.lo, self.hi) for j in (x.lo, x.hi))
        high = max(ceil_div(i*Q, j) for i in (self.lo, self.hi) for j in (x.lo, x.hi))
        return Interval(low, high)

    def __rtruediv__(self, other):
        return self.lift(other) / self

    def radius(self):
        return max(-self.lo, self.hi)

    def show(self, digits=20):
        def dec(n):
            a, b = divmod(abs(n), 10**digits)
            return ('-' if n < 0 else '') + f'{a}.{b:0{digits}d}'
        d = 10**(P-digits)
        return '[' + dec(self.lo//d) + ', ' + dec(ceil_div(self.hi, d)) + ']'


one = Interval.lift(1)
ulp = Interval(-1, 1)


def atan(x):
    # Alternating series through degree 239. Remainder <= 2^-241/241.
    assert 2*x.radius() <= Q and Q < (2**241)*241
    z = -x*x
    result = one/239
    for k in range(237, 0, -2):
        result = result*z + one/k
    return x*result + ulp


def trig(x, parity):
    # Through degree 100 or 101, followed by a Taylor remainder.
    assert x.radius() <= 2*Q
    degree = 100 + parity
    assert Q*2**(degree+1) < factorial(degree+1)
    z = -x*x
    total = one
    for k in range(degree, 1, -2):
        total = 1 + (total*z)/(k*(k-1))
    return (total*x if parity else total) + ulp


def cos(x):
    return trig(x, 0)


def sin(x):
    return trig(x, 1)


pi = 16*atan(one/5)-4*atan(one/239)


def threshold(s, terms):
    a = pi/(s+1)
    A = Interval.lift(0)
    B = sin(a)
    for n in range(1, terms+1):
        v = a/(s**n)
        y = v - (-1)**n*a
        A += 2*sin(v)*sin(y)
        B += 2*sin(v)*cos(y)
    # Each omitted sine or cosine difference has modulus <= 2a/s^n.
    tail = (2*a/((s-1)*s**terms)).hi
    A += Interval(-tail, tail)
    B += Interval(-tail, tail)
    assert 0 < A.lo <= A.hi < B.lo
    return atan(A/B)


def odd_deficit(s, delta, period):
    # Direct sum on the finite orbit. No use of the threshold series.
    assert period > 0 and period % 2 == 1
    a = pi/(s+1)
    total = period*cos(a)*cos(delta)
    points = [(-1)**n*a - 2*a*s**(period-n)/(s**period-1)
              for n in range(1, period+1)]
    for n, z in enumerate(points, 1):
        # Check the intended lift of the circle equation.
        jump = s*z - points[n-2] - (-1)**n*pi
        assert jump.lo <= 0 <= jump.hi and jump.radius() < 10**12
        total -= cos(z+delta)
    return total


if __name__ == '__main__':
    print('Phase half-width in radians and s^2 delta/(2 pi).')
    print('Last two intervals give the total deficit of a 51-cycle at delta +/- 10^-9.')
    for s in (3, 4, 5, 7, 10, 32, 128):
        d = threshold(s, 120)
        assert d.hi-d.lo < 10**19
        e = one/10**9
        inside = odd_deficit(s, d-e, 51)
        outside = odd_deficit(s, d+e, 51)
        assert inside.lo > 0 > outside.hi
        print(s, d.show(24), (s*s*d/(2*pi)).show(12), inside.show(17), outside.show(17))
    print('PASS')
