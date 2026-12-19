"""Outward intervals for the phase transition of the two-digit example.

Every function uses the integer intervals from check_peak_window.py.  A pair (u,v)
denotes an affine function u + t v.  A single changed return time is evaluated
using a convergent series.  The crossing and the mixed periodic competitor
are also evaluated directly on the circle, independently of that series.
"""
from dataclasses import dataclass
from check_peak_window import Interval, one, pi, cos, sin, threshold, Q


zero = Interval.lift(0)


@dataclass(frozen=True)
class Affine:
    u: Interval
    v: Interval

    def __add__(self, g):
        return Affine(self.u+g.u, self.v+g.v)

    def __sub__(self, g):
        return Affine(self.u-g.u, self.v-g.v)

    def __mul__(self, c):
        return Affine(self.u*c, self.v*c)

    def __truediv__(self, c):
        return Affine(self.u/c, self.v/c)

    def __call__(self, x):
        return self.u+x*self.v

    def root(self):
        if self.v.lo > 0:
            return -self.u/self.v
        return self.u/(-self.v)


def wave(x):
    return Affine(cos(x), -sin(x))


class Contact:
    def __init__(self, s, terms=134):
        self.s = s
        self.a = pi/(s+1)
        self.delta = threshold(s, terms)
        self.c = 2*self.a
        self.center = wave(self.delta)*cos(self.a)
        self.tail = (2*one/((s-1)*s**terms)).hi
        self.layers = []
        amplitude = sin(self.a)*cos(self.delta)
        slope = zero
        for n in range(1, terms+1):
            w = s**n
            v = self.a/w
            y = (-1)**n*self.a-v
            self.layers.append((w, 4*sin(y)))
            amplitude += 2*sin(v)*cos(y+self.delta)
            slope += 2*sin(y)*cos(self.delta-v)/w
        self.K = amplitude+Interval(-self.tail, self.tail)*self.a
        self.kappa = -self.c*(slope+Interval(-self.tail, self.tail))
        assert min(self.K.lo, self.kappa.lo) > 0

    def increment(self, d, d0):
        # R(d) - R(d0). Taylor estimates are unnecessary here.
        diff = (d-d0)/2
        mid = (d+d0)/2+self.a
        y = Affine(zero, zero)
        for w, coeff in self.layers:
            y += wave(self.delta-mid/w)*(coeff*sin(diff/w))
        tail = Interval(-self.tail, self.tail)*(d-d0)
        return y + Affine(tail, tail)

    def fixed(self, r):
        return self.c/(self.s**r-1)

    def reward(self, r):
        return Affine(zero, self.K) + self.increment(self.fixed(r), zero)

    def insert(self, r, n):
        y = self.fixed(r)
        d = (self.c+y)/self.s**n
        g = self.reward(r)*((r-n)*one/r)
        # Sum over h = 0,1,... . The coefficients are 2/(s-1)-Lipschitz.
        k = self.s**r
        while True:
            g += self.increment(d, y)
            radius = (2*(one/(self.s-1))/(k-1)*(d-y)).radius()
            if radius < 10**9:
                rem = Interval(-radius, radius)
                return g + Affine(rem, rem)
            d = y+(d-y)/k

    def direct(self, r, n):
        # Two alternating return times. When r=n this repeats the pure cycle.
        k, j = self.s**r, self.s**n
        d1 = self.c*(j+1)/(j*k-1)
        d2 = self.c*(k+1)/(j*k-1)
        total = Affine(zero, zero)
        for h, d, nxt in ((r, d1, d2), (n, d2, d1)):
            assert h > 1 and h % 2 == 1
            z = -self.a-d
            for i in range(h):
                assert (z.hi < 0 if i % 2 == 0 else z.lo > 0)
                total += wave(z+self.delta)-self.center
                z = self.s*z+(-1)**i*pi
            error = z+self.a+nxt
            assert error.lo <= 0 <= error.hi and error.radius() < 10**38
        return total/(r+n)


def overlaps(g, h):
    return (g-h).u.lo <= 0 <= (g-h).u.hi and (g-h).v.lo <= 0 <= (g-h).v.hi


if __name__ == '__main__':
    print('s, r, lower boundary of r, upper boundary of r+2,')
    print('gap divided by its asymptotic equivalent, mixed excess at pure crossing')
    for s, periods in [(3,(7,13,23,35)), (4,(7,13,21,29)), (7,(5,11,15,19)),
                       (10,(5,9,13,17)), (32,(5,7,9,11))]:
        model = Contact(s)
        print('base', s, 'K', model.K.show(), 'kappa', model.kappa.show())
        for r in periods:
            n = r+2
            upper = model.insert(n, r).root()
            lower = model.insert(r, n).root()
            direct_r = model.direct(r, r)
            direct_n = model.direct(n, n)
            assert overlaps(direct_r, model.reward(r)/r)
            assert overlaps(direct_n, model.reward(n)/n)
            point = (direct_r-direct_n).root()
            assert 0 < upper.lo <= upper.hi < point.lo <= point.hi < lower.lo
            excess = (model.direct(r, n)-direct_r)(point)
            assert excess.lo > 0
            predicted = model.kappa/model.K*(r+1)*(1-one/s**2)*(1-one/s**2)/s**(2*r)
            ratio = (lower-upper)/predicted
            assert ratio.hi-ratio.lo < 10**(70-9)
            digits = len(str(s**r))+6
            print(s,r,lower.show(digits),upper.show(digits),ratio.show(9),
                  excess.show(2*digits),flush=True)
    print('PASS')
