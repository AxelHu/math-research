"""Deterministic finite checks for labelled trees. Standard library only."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt


def binomial(n, p):
    for j in range(n + 1):
        yield j, comb(n, j) * p**j * (1 - p)**(n - j)


def evolve(law, branches, p, tagged):
    new = defaultdict(F)
    for z, mass in law.items():
        for j, transition in binomial(branches * z - int(tagged), p):
            new[j + int(tagged)] += mass * transition
    assert sum(new.values()) == 1
    return new


def check_counts():
    """Compute the two chains independently, including varying letters."""
    cases = 0
    for m, length in ((2, 4), (3, 3), (4, 2)):
        for labels in product((F(1, m), F(1, m + 2), F(3, 4)), repeat=length):
            base = {1: F(1)}
            spine = {1: F(1)}
            expectation = F(1)
            normalized_second = F(1)
            for p in labels:
                base = evolve(base, m, p, False)
                spine = evolve(spine, m, p, True)
                expectation *= m * p
                normalized_second += (1 - p) / expectation
                assert sum(j * q for j, q in base.items()) == expectation
                second = sum(j * j * q for j, q in base.items())
                assert second == normalized_second * expectation**2
                for j in set(base) | set(spine):
                    assert spine.get(j, 0) * expectation == j * base.get(j, 0)
            cases += 1
    print("Varying words, normalized second moments and size bias:", cases)


def check_critical_tilt():
    cases = 0
    for m, max_n in ((2, 6), (3, 4), (4, 3), (5, 3)):
        a = F(m - 1, 2 * m)
        law = {1: F(1)}
        for n in range(1, max_n + 1):
            law = evolve(law, m, F(1, m), True)
            for gap in (F(1, 2), F(1, 10), F(1, 1000)):
                u = (1 - gap) / (a * n)
                moment = sum((1 + u)**j * mass for j, mass in law.items())
                v = u
                chain_rule = 1 + u
                for _ in range(n):
                    chain_rule *= (1 + v / m)**(m - 1)
                    v = (1 + v / m)**m - 1
                b = a / (1 + 2 * a * u / gap)
                lower = (1 + u) / (1 - n * b * u)**2
                upper = (1 + u) / gap**2
                assert moment == chain_rule
                assert lower <= moment <= upper
                cases += 1
    print("Binomial tilt, chain rule and both pole bounds:", cases)


def check_first_level():
    """The one-representative obstruction and its sharp boundary."""
    cases = 0
    for n in range(2, 5):
        for m in range(n, 2 * n + 1):
            complete = 0
            double = 0
            for word in product(range(n), repeat=m):
                smallest = min(word.count(i) for i in range(n))
                complete += smallest > 0
                double += smallest > 1
            inclusion_exclusion = sum(
                (-1)**k * comb(n, k) * (n - k)**m for k in range(n + 1)
            )
            assert complete == inclusion_exclusion
            assert 0 < complete < n**m
            assert (double > 0) == (m >= 2 * n)
            cases += 1
    print("Coverage at the first generation:", cases)


def check_parameters():
    p = (F(2, 3), F(1, 6), F(1, 6))
    means = tuple(2 * x for x in p)
    assert sum(p) == 1
    assert means[0] > 1
    assert means[0]**2 * means[1] < 1  # 3 D1 < 0 after taking logs.
    assert sum(x * m for x, m in zip(p, means)) == 1  # kappa = 1
    c = (F(1, 4), F(3, 4))
    theta = sum(x**2 for x in c)
    assert theta < 1
    assert F(1, 2) / (1 - theta) == F(4, 3)  # E W^2 at unequal ratios.
    print("Mixed labels at kappa = 1 and unequal critical weights: pass")


def sqrt_below(x):
    scale = 1 << 96
    return F(isqrt(x.numerator * scale**2 // x.denominator), scale)


def check_stopping():
    """kappa = 2, L_j = sqrt(j+1). The budget updates are rational."""
    c = F(1, 2)
    delta = F(1, 2)
    b = F(1)
    upper_cost = F(0)
    for j in range(5000):
        x2 = (j + 1) * b / delta**2
        if x2 <= 1:
            after = F(0)
        else:
            after = b * (1 - c / x2)
            assert b - after == c * delta**2 / (j + 1)
        root = sqrt_below(b)
        assert 0 < root and root**2 <= b
        upper_cost += delta * (b - after) / root
        if x2 <= 1:
            assert j > 1000 and upper_cost < 2 * delta
            print("Adaptive stops, terminal index:", j)
            print("Rational upper cost rounded up to 10^-6:", 1 + int(upper_cost * 10**6))
            return
        b = after
    raise AssertionError("terminal trial not reached")


if __name__ == "__main__":
    check_counts()
    check_critical_tilt()
    check_first_level()
    check_parameters()
    check_stopping()
    print("PASS")
