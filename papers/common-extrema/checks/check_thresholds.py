"""Exact rational checks for the finite thresholds and the asymptotic constant."""

from fractions import Fraction


GRID = 10**60


def bracket(predicate):
    """Bracket a monotone threshold in [0, 1/5] on the fixed grid."""
    lower, upper = 0, GRID // 5
    assert predicate(Fraction(lower, GRID))
    assert not predicate(Fraction(upper, GRID))
    while upper > lower + 1:
        middle = (upper + lower) // 2
        if predicate(Fraction(middle, GRID)):
            lower = middle
        else:
            upper = middle
    return Fraction(lower, GRID), Fraction(upper, GRID)


def f(a, x):
    return x * (a**2 - (1 - x)**2) / (2 * a * (1 - x))


def g(x):
    return x + x**3 / (2 * (1 - x))


def check_rho():
    lo, hi = bracket(lambda z: 4 * (1 - z - z*z)**2 >= 3)
    for _ in range(4):
        v, _ = bracket(lambda x: g(x) <= lo)
        _, w = bracket(lambda x: g(x) < hi)
        lo, hi = f(Fraction(1), v), f(Fraction(1), w)
        assert 0 < lo < hi < Fraction(1, 5)
    assert Fraction("0.12286816467825")**16 < lo * (1 - hi)
    assert hi / (1 - hi) < Fraction("0.12286816467826")**16
    print("0.12286816467825 < rho < 0.12286816467826")


def check_endpoint(m, a, is_lower):
    lower, upper = [1 - a], [1 - a]
    for _ in range(2, m):
        low_squared = sum(x*x for x in lower)
        high_squared = sum(x*x for x in upper)
        lo, _ = bracket(lambda x: x < 1 - a or f(a, x)**2 <= low_squared)
        _, hi = bracket(lambda x: x < 1 - a or f(a, x)**2 < high_squared)
        assert lo > 1 - a
        lower.append(lo)
        upper.append(hi)
    assert 0 < sum(lower) <= sum(upper) < 1
    if is_lower:
        assert 2 * sum(lower) - sum(lower)**2 > a*a / 4
    else:
        assert 2 * sum(upper) - sum(upper)**2 < a*a / 4


def check_finite():
    for m, lower, upper in (
        (2, "0.89442719099991", "0.89442719099992"),
        (3, "0.98691870410777", "0.98691870410778"),
        (4, "0.99977648259477", "0.99977648259478"),
        (5, "0.99999994807074", "0.99999994807075"),
    ):
        check_endpoint(m, Fraction(lower), is_lower=True)
        check_endpoint(m, Fraction(upper), is_lower=False)
        print(f"{lower} < a_{m} < {upper}")


if __name__ == "__main__":
    check_rho()
    check_finite()
