"""Rational enclosures for the one-column addendum to preprint 220.

The decimal proposals are guesses only. All accepted inequalities use
integer arithmetic, including the lower and upper tests for a fixed point.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache


SCALE = 10**32
PERTURBATION = Q(1, 10**8)

# Order q, weight epsilon of the second test, proposed tangency points.
# The number of positive breakpoints k is one less than the list length.
TRIALS = [
    ("3/2", "1/5", "0.435772460583 1.310034450728"),
    ("3/2", "1/5", "0.253831010722 0.515460396030 0.788877525019 1.206505740853 2.438956217461"),
    ("2", "1/2", "0.158384440325 0.509525449494 1 1.962610505505 6.313751514675"),
    ("2", "1/100", "0.044474742442 0.177713613250 0.507774841623 2.028983123175"),
    ("3", "1/5", "0.036465029102 0.223722843113 0.622355376221 1.734450043735 10.748531344872"),
    ("3", "1/2", "0.060508815475 0.368223624320 1 2.715741017015 16.526517535633"),
    ("3", "4/5", "0.093035966302 0.576551630076 1.606799006175 4.469816251593 27.423534948801"),
    ("2", "1/2", "0.112672939900 0.349915133947 0.628341645367 1 1.591490882982 2.857835809272 8.875245474970"),
]


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def floor_power(x, exponent):
    """Return floor(SCALE * x^exponent), testing the two bracketing powers."""
    require(x >= 0 and exponent > 0, (x, exponent))
    power = x ** exponent.numerator
    degree = exponent.denominator
    numerator = power.numerator * SCALE**degree
    denominator = power.denominator
    z = numerator // denominator
    lo = 0
    hi = 1 << ((z.bit_length() + degree - 1) // degree)
    while hi - lo > 1:
        trial = (hi + lo) // 2
        if trial**degree <= z:
            lo = trial
        else:
            hi = trial
    require(denominator * lo**degree <= numerator < denominator * (lo+1)**degree, "power")
    return lo


@dataclass(frozen=True)
class Band:
    """Closed nonnegative rational interval. Reject uncertified signs."""

    lo: Q
    hi: Q

    def __post_init__(self):
        require(0 <= self.lo <= self.hi, (self.lo, self.hi))

    def __add__(self, other):
        return Band(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Band(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        return Band(self.lo * other.lo, self.hi * other.hi)

    def __truediv__(self, other):
        require(other.lo > 0, "division")
        return Band(self.lo / other.hi, self.hi / other.lo)

    def power(self, exponent):
        return Band(Q(floor_power(self.lo, exponent), SCALE),
                    Q(floor_power(self.hi, exponent) + 1, SCALE))


def point(x):
    return Band(Q(x), Q(x))


@dataclass(frozen=True)
class Curve:
    p: Q
    a: Q
    b: Q

    @lru_cache(maxsize=None)
    def tangent(self, x):
        """The point at infinity is represented by None."""
        beta = 1 / self.p
        if x is None:
            return point(0), point(self.b).power(beta)
        if x == 0:
            return point(self.a).power(beta), point(0)
        base = point(self.a) + point(self.b) * point(x).power(self.p)
        factor = base.power(1 - beta)
        return point(self.a) / factor, point(self.b) * point(x).power(self.p - 1) / factor

    def mean(self, x, y):
        a, b = self.tangent(x)
        c, d = self.tangent(y)
        return (a - c) / (d - b)

    def over(self, x):
        if x is None:
            return self.tangent(None)
        a, b = self.tangent(x.lo)
        c, d = self.tangent(x.hi)
        return Band(c.lo, a.hi), Band(b.lo, d.hi)


def evaluate(f, g, xs):
    """Enclose both T(xs) and the objective J(xs) for rational xs."""
    require(xs[0] > 0 and all(a < b for a, b in zip(xs, xs[1:])), "order")
    cuts = [point(0)] + [f.mean(a, b) for a, b in zip(xs, xs[1:])] + [None]
    value = point(0)
    update = []
    for x, left, right in zip(xs, cuts, cuts[1:]):
        require(left.hi < x and (right is None or x < right.lo), "interlacing")
        al, bl = g.over(left)
        ar, br = g.over(right)
        mass = br - bl
        moment = al - ar
        a, b = f.tangent(x)
        value = value + a * mass + b * moment
        update.append(moment / mass)
    return update, value, cuts[1:-1]


def enclose(q, eps, guess):
    p = q / (q - 1)
    f, g = Curve(p, Q(1), Q(1)), Curve(p, eps, 1 - eps)
    lower = [x * (1 - PERTURBATION) for x in guess]
    upper = [x * (1 + PERTURBATION) for x in guess]
    tl, jl, sl = evaluate(f, g, lower)
    tu, ju, su = evaluate(f, g, upper)
    require(all(x < y.lo for x, y in zip(lower, tl)), "lower barrier")
    require(all(x > y.hi for x, y in zip(upper, tu)), "upper barrier")

    intercept = [f.tangent(x)[0] - f.tangent(y)[0] for x, y in zip(lower, upper)]
    slope = [f.tangent(y)[1] - f.tangent(x)[1] for x, y in zip(lower, upper)]
    mass = point(1 - eps).power(1 / p)
    moment = point(eps).power(1 / p)
    root = Band(max(jl.lo, ju.lo),
                min(jl.hi + moment.hi * max(b.hi for b in slope),
                    ju.hi + mass.hi * max(a.hi for a in intercept)))
    value = root.power(p)
    require(value.lo > 1 and value.hi - value.lo < Q(1, 10**7), "width")
    xs = [Band(x, y) for x, y in zip(lower, upper)]
    cuts = [Band(x.lo, y.hi) for x, y in zip(sl, su)]
    return value, xs + cuts


def decimal(n):
    return f"{n // 10**8}.{n % 10**8:08d}"


def main():
    previous = None
    for order, second, data in TRIALS:
        q, eps = Q(order), Q(second)
        guess = list(map(Q, data.split()))
        value, coordinates = enclose(q, eps, guess)
        lo = decimal(value.lo * 10**8 // 1)
        hi = decimal(-(-value.hi * 10**8 // 1))
        print(f"q={q}, epsilon={eps}, k={len(guess)-1}: K in [{lo}, {hi}]")
        if q == 3:
            scale = point(eps / (1 - eps)).power((q - 1) / q)
            normalized = [x / scale for x in coordinates]
            if previous is not None:
                prev, norm = previous
                require(all(x.hi < y.lo for x, y in zip(prev, coordinates)), "increase")
                require(all(x.lo > y.hi for x, y in zip(norm, normalized)), "decrease")
            previous = coordinates, normalized
    print("All rational barriers, objective bounds and sampled monotonicity checks passed.")


if __name__ == "__main__":
    main()
