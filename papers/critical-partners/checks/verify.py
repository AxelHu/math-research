"""Finite rational checks for the critical partner construction.

The large examples sum two constant-rate pieces by endpoint arithmetic.
Every transcendental quantity used in a comparison has a rational enclosure.
Run with Python 3.10 or later. No packages or generated input files are needed.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import floor


def check(predicate, label):
    if not predicate:
        raise ArithmeticError(label)


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        check(self.lo <= self.hi, "inverted interval")

    def shift(self, amount):
        return Interval(self.lo + amount, self.hi + amount)

    def scale(self, positive):
        check(positive >= 0, "negative multiplier")
        return Interval(self.lo * positive, self.hi * positive)

    def add(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def times(self, other):
        check(self.lo >= 0 and other.lo >= 0, "nonpositive factor")
        return Interval(self.lo * other.lo, self.hi * other.hi)

    def power(self, degree):
        check(self.lo >= 0 and degree > 0, "invalid power")
        return Interval(self.lo**degree, self.hi**degree)

    def reciprocal(self):
        check(self.lo > 0, "reciprocal through zero")
        return Interval(1 / self.hi, 1 / self.lo)

    def rounded(self, bits):
        denominator = 1 << bits
        return Interval(
            F(floor(self.lo * denominator), denominator),
            F(-floor(-self.hi * denominator), denominator),
        )


def exact(number):
    return Interval(F(number), F(number))


def logarithm_of_two():
    # ln 2 = 2 atanh(1/3). Bound the remainder by a geometric series.
    terms = 220
    total = sum(F(2, (2*j + 1) * 3**(2*j + 1)) for j in range(terms))
    rest = F(2, (2*terms + 1) * 3**(2*terms + 1)) * F(9, 8)
    return Interval(total, total + rest).rounded(655)


LN2 = logarithm_of_two()
HALF = F(1, 2)
N = 1 << 448
PIVOT = N // 2


def entropy(y):
    # y = 4 (p - 1/2)^2. The positive entropy deficit series uses
    # y^j / (2 j (2 j - 1) ln 2). Enclose the full tail below.
    y = y.rounded(190)
    check(0 <= y.lo <= y.hi < F(1, 500), "entropy expansion range")
    terms = 22
    lower = F(0)
    upper = F(0)
    for j in range(1, terms + 1):
        factor = 2*j * (2*j-1)
        lower += y.lo**j / factor
        upper += y.hi**j / factor
    upper += y.hi**(terms+1) / (1 - y.hi)
    return Interval(1 - upper / LN2.lo, 1 - lower / LN2.hi).rounded(175)


def root_bias(target):
    # The increasing branch p > 1/2 is determined by H_2(p)=target.
    left, right = F(0), F(1, 50)
    check(entropy(exact(4*right**2)).hi < target.lo, "initial bracket")
    check(target.hi < 1, "target below one")
    for _ in range(143):
        midpoint = (left + right) / 2
        value = entropy(exact(4*midpoint**2))
        if value.lo > target.hi:
            left = midpoint
        elif value.hi < target.lo:
            right = midpoint
        else:
            raise ArithmeticError("inconclusive bisection")
    return Interval(left, right)


@dataclass(frozen=True)
class Segment:
    u: Interval
    v: F

    @staticmethod
    def at(bits):
        check(bits % 3 == 0, "nonintegral cube root exponent")
        u = LN2.scale(bits).shift(1).reciprocal().rounded(620)
        v = F(1, 1 << (bits // 3))
        check(2*v < u.lo**2, "guard too large")
        return Segment(u, v)

    def rate(self, t, sign):
        return self.u.power(2).shift(t + sign*self.v)

    def entropies(self):
        # Here t=1/2. For the threshold use c²=ln 2 / 2 directly.
        u2 = self.u.power(2)
        flat = u2.shift(HALF).reciprocal().scale(HALF)
        root = root_bias(flat)
        step = self.u.power(12).rounded(185)
        minus = Interval(root.lo - step.hi, root.hi - step.lo)
        plus = root.add(step)
        return {
            "fair": exact(1),
            "c = 1/2": entropy(u2.scale(2)),
            "threshold": entropy(u2.times(LN2).scale(4)),
            "c = 3/4": entropy(u2.scale(F(9, 2))),
            "flat": flat,
            "flat - u^12": entropy(minus.power(2).scale(4)),
            "flat + u^12": entropy(plus.power(2).scale(4)),
        }


FIRST = Segment.at(360)
LAST = Segment.at(384)


class DigitCount:
    def __init__(self, t, sign):
        self.first = FIRST.rate(t, sign)
        self.last = LAST.rate(t, sign)
        for rate in (self.first, self.last):
            check(0 < rate.lo <= rate.hi < 1, "bit rate")
        self.cache = {}

    def cumulative_floor(self, length):
        total = self.first.scale(min(length, PIVOT))
        total = total.add(self.last.scale(max(0, length - PIVOT)))
        check(floor(total.lo) == floor(total.hi), "uncertain cumulative floor")
        return floor(total.lo)

    def count(self, length):
        if length not in self.cache:
            raw = self.cumulative_floor(length)
            removed = 0
            for j in range(1, length.bit_length()):
                begin = 1 << j
                end = min(begin + j, length)
                difference = self.cumulative_floor(end) - self.cumulative_floor(begin)
                check(0 <= difference <= j, "forced zero block")
                removed += difference
            check(removed <= length.bit_length() ** 2, "deletion budget")
            self.cache[length] = raw - removed
        return self.cache[length]

    def window(self, j, end):
        before = self.count(end) - self.count(j)
        first = self.count(min(end, PIVOT)) - self.count(min(j, PIVOT))
        check(0 <= first <= before, "window splitting")
        return first, before - first


def check_schedules():
    entropies = FIRST.entropies(), LAST.entropies()
    g = N >> 384
    check(g >= 448**2, "source error floor")
    cases = 0
    for sign in (-1, 1):
        counts = DigitCount(HALF, sign)
        endpoint = DigitCount(F(0), sign)
        signs = {
            "fair": 1,
            "c = 1/2": 1,
            "threshold": -1,
            "c = 3/4": -1,
            "flat": sign,
            "flat - u^12": 1,
            "flat + u^12": -1,
        }
        starts = [0, N // 4, PIVOT, N - N // 8, N - N // 997]
        for start in starts:
            size = N - start
            n1, n2 = counts.window(start, N)
            for name, expected in signs.items():
                mean = entropies[0][name].scale(n1).add(entropies[1][name].scale(n2))
                gap = mean.shift(-size * HALF)
                margin = gap.lo if expected == 1 else -gap.hi
                check(margin >= size * LAST.v / 3, f"wrong side for {name}")
                cases += 1
            check(sum(endpoint.window(start, N)) >= size * LAST.v / 3, "endpoint")
            a = size * LAST.v / 8
            check(a >= 12 * g, "insufficient window surplus")
            check(a**2 / (16 * N) >= 12 * g, "insufficient tail exponent")
            cases += 1
        # Compare endpoint compression with a direct enumeration of early bits.
        free = 0
        for i in range(1, 1025):
            forced = any((1 << j) < i <= (1 << j) + j for j in range(1, 11))
            if not forced:
                free += counts.cumulative_floor(i) - counts.cumulative_floor(i-1)
        check(free == counts.count(1024), "early prefix count")
    print(f"PASS {cases} window and prefix checks through length 2^448")
    print("PASS both signs, the exact threshold, and opposite order-12 perturbations")
    print("PASS forced blocks, moving-window deviation, and zero-dimensional schedules")


def check_endpoint():
    radius = F(1, 3) + F(1, 100)
    check(2 * radius < F(4, 5), "pairwise separation")
    check(1 - radius > 0 and (1 - radius)**2 > F(8, 25), "disk containment")
    low = F(1, 3) - F(1, 50)
    high = F(1, 3) + F(1, 50)
    check(low == F(47, 150) and high == F(53, 150), "difference-quotient bounds")
    check(12 > 1 / low**2, "entropy at 1/2")
    check(F(256, 9) < 1 / high**4, "entropy at 3/4")
    for n in (1, 2, 7, 101):
        head = sum(F(1, k) - F(1, k + 1) for k in range(1, n))
        check(head + F(1, n) == 1, "random cutoff tail")
    print("PASS planar endpoint geometry, parameter bracket and cutoff probabilities")


if __name__ == "__main__":
    check_schedules()
    check_endpoint()
