"""Independent arithmetic checks for The two smallest height budgets.

The first two experiments use exact arithmetic in Q(sqrt(2),sqrt(3)).
The quadrature experiments use ordinary doubles and test selected
directions. They are diagnostics, independent of the proof of existence.
"""

from itertools import product
from math import comb, exp, fsum, gamma, isclose, sqrt
from typing import NamedTuple


def sign(n):
    return (n > 0) - (n < 0)


def sign_quadratic(a, b):
    """Sign of a+b sqrt(2) using integers only."""
    if a * b >= 0:
        return sign(a + b)
    return sign(a) * sign(a * a - 2 * b * b)


class Radical(NamedTuple):
    """A + B sqrt(2) + C sqrt(3) + D sqrt(6), all coefficients integral."""

    a: int = 0
    b: int = 0
    c: int = 0
    d: int = 0

    def __add__(self, other):
        return Radical(*(x + y for x, y in zip(self, other)))

    def __sub__(self, other):
        return Radical(*(x - y for x, y in zip(self, other)))

    def scale(self, n):
        return Radical(*(n * x for x in self))

    def square(self):
        a, b, c, d = self
        return Radical(a*a + 2*b*b + 3*c*c + 6*d*d,
                       2*a*b + 6*c*d, 2*a*c + 4*b*d, 2*a*d + 2*b*c)

    def sign(self):
        a, b, c, d = self
        u = sign_quadratic(a, b)
        v = sign_quadratic(c, d)
        if u * v >= 0:
            return sign(u + v)
        diff = sign_quadratic(a*a + 2*b*b - 3*c*c - 6*d*d, 2*a*b - 6*c*d)
        return u * diff

    def decimal(self):
        return fsum(n * sqrt(k) for n, k in zip(self, (1, 2, 3, 6)))


def assignments():
    """The seven exact membership masses in the optimizer of preprint 210."""
    g1 = Radical(0, 0, 1)
    g2 = Radical(0, 3, -2)
    g3 = Radical(3, -3, 1)
    mass = (None, g3, g2 - g3, g1 - g2.scale(2) + g3)
    assert all(m.sign() > 0 for m in mass[1:])
    budget = g1.square() + g2.square() + g3.square()
    assert budget == Radical(63, -18, 6, -18)
    rows = [tuple(i for i in range(3) if mask & (1 << i)) for mask in range(1, 8)]
    vectors = []
    for choices in product(*rows):
        v = [Radical() for _ in range(3)]
        for r, i in zip(rows, choices):
            v[i] += mass[len(r)]
        vectors.append(v)
    assert len(vectors) == 24
    return mass, budget, rows, vectors


def exact_split(signs, numerator, denominator, expected):
    """Each half-row has heights 1 +/- s_i * numerator / denominator.

    Assigning a row to a zero column is dominated by a positive column.
    Thus 24^2 choices suffice, even for a measure admitting subdivisions.
    The integer factor (2 denominator)^2 clears the denominators.
    """
    mass, budget, rows, vectors = assignments()
    ceiling = budget.scale((2 * denominator)**2)
    differences = []
    for x, y in product(vectors, repeat=2):
        score = Radical()
        for a, b, s in zip(x, y, signs):
            v = a.scale(denominator + s*numerator) + b.scale(denominator - s*numerator)
            score += v.square()
        differences.append((ceiling - score).sign())
    assert 0 in differences
    assert (-1 not in differences) == expected
    if expected:
        # Strict improvement follows already from nonproportionality.
        assert signs[0] != signs[1]
        t = numerator / denominator
        root = fsum(mass[len(r)].decimal()
                    * sqrt(fsum((1 + z*t*signs[i])**2 for i in r) / 3)
                    for r in rows for z in (-1, 1)) / 2
        value = root * root / budget.decimal()
        assert value > budget.decimal() / 3
        print(f"split b={signs} t={numerator}/{denominator} "
              f"certified unchanged cost, {differences.count(0)} maximizers, "
              f"value ~ {value:.10f}")
    else:
        print(f"split b={signs} t={numerator}/{denominator} "
              f"certified higher cost, {differences.count(-1)} exceeding assignments")


def check_splits():
    print(f"three-indicator benchmark ~ {assignments()[1].decimal()/3:.10f}")
    for signs, low, high in [((1, 0, 0), 222389, 222390),
                             ((1, -1, -1), 112569, 112570)]:
        exact_split(signs, low, 10**6, True)
        exact_split(signs, high, 10**6, False)
    exact_split((1, 0, 0), 1, 5, True)
    exact_split((1, -1, -1), 1, 10, True)


def positive_sphere(n, p):
    pts = [[float(i == j) for i in range(n)] for j in range(n)]
    pts.extend([[1.] * n,
                [1. if i < 2 else 0. for i in range(n)],
                [2.**(-i) for i in range(n)],
                [1. + (i*7) % 5 for i in range(n)]])
    for pt in pts:
        norm = fsum(x**p for x in pt)**(1/p)
        yield [x/norm for x in pt]


def independent_grid(p, density):
    """Grid on the original independent logarithmic heights.

    These numerical grids use one spacing throughout each column.
    The intervals have fixed tails and do not implement adaptive strips.
    """
    low = int(-3*density)
    high = int((32/(p-1))*density)
    cells = []
    for k in range(low, high + 1):
        x = k/density
        t = exp(-p*x)
        cells.append((exp(x), (p*t*exp(-t))/density))
    return cells


def independent_support(cols, y):
    """Compute each support value by sweeping the discrete CDF."""
    events = sorted((yi*x, i, mass) for i, (col, yi) in enumerate(zip(cols, y))
                    for x, mass in col)
    probabilities = [0.] * len(cols)
    increments = []
    for v, i, mass in events:
        # Increment of the product of column distribution functions.
        change = mass
        for j, prob in enumerate(probabilities):
            if j != i:
                change *= prob
        increments.append(v*change)
        probabilities[i] += mass
    return fsum(increments)


def independent_error(p, densities):
    cols = [independent_grid(p, d) for d in densities]
    target = gamma(1-1/p)
    errors = [abs(independent_support(cols, y)/target-1)
              for y in positive_sphere(len(cols), p)]
    return max(len(col) for col in cols), max(errors)


def check_independence():
    # Compare with product enumeration on a tiny grid, including ties.
    cols = [[(.5, .2), (1., .3), (2., .5)], [(1., .4), (2., .6)], [(1., 1.)]]
    for y in positive_sphere(len(cols), 2):
        direct = fsum(max(y[0]*x, y[1]*z, y[2]*t)*wx*wz*wt
                      for (x, wx), (z, wz), (t, wt) in product(*cols))
        assert isclose(direct, independent_support(cols, y), rel_tol=1e-14)
    print("independent log grids: sampled relative errors at matched maximum budgets")
    for p, ratios in [(2., [1., sqrt(2), sqrt(3)]), (3., [1., sqrt(2), sqrt(3), sqrt(5)])]:
        for step in (2, 4, 8, 16, 32):
            rates = [step * d for d in ratios]
            m, error = independent_error(p, rates)
            m_same, same_error = independent_error(p, [max(rates)]*len(rates))
            assert m == m_same
            print(f"p={p:g} n={len(rates)} m={m:4} distinct={error:.6e} aligned={same_error:.6e}")
            assert error < .05 and same_error < .05
        assert error < same_error / 10


def beta_cdf(x):
    """CDF on [-1/16,1/16] of a scaled beta(8,8) bump."""
    z = min(1., max(0., .5 + 8*x))
    return fsum(comb(15, k) * z**k * (1-z)**(15-k) for k in range(8, 16))


def first_grid(d):
    """Uniform convolution sampled at the first lattice.

    zeta(k/d)/d is the integral of the bump over the kth cell.
    In particular the weights sum to one without renormalization.
    """
    n = int(d/16 + .5)
    return [(k/d, beta_cdf((k+.5)/d) - beta_cdf((k-.5)/d))
            for k in range(-n, n+1)]


def check_translation():
    for m in range(1, 150):
        for d in (m, 1.25*m, 1.875*m, 2.*m):
            first = first_grid(d)
            assert len(first) <= m
            assert isclose(fsum(w for _, w in first), 1., abs_tol=2e-14)
            assert min(w for _, w in first) >= -1e-14
    # Numerical experiment with n=3, p=2. Truncate each outer log
    # coordinate to [-14,14] and use one grid throughout each column.
    p = 2
    target = gamma(.5)
    coeff = p**2 * gamma(3 - 1/p)
    ys = list(positive_sphere(3, p))
    print("translated ratio grids: sampled relative errors, including m1=1")
    for d1 in (1., 31.5):
        for d2 in (2., 4., 8.):
            d3 = d2 * sqrt(2.)
            first = first_grid(d1)
            second = [k/d2 for k in range(-int(14*d2), int(14*d2) + 1)]
            third = [k/d3 for k in range(-int(14*d3), int(14*d3) + 1)]
            support = [0.] * len(ys)
            for t, w in first:
                factors = [(exp(x-t), exp(-p*(x-t))) for x in third]
                scale = coeff*w/(d2*d3)
                for x in second:
                    u = exp(x-t)
                    a = exp(-p*(x-t))
                    for v, b in factors:
                        mass = scale*a*b / (1+a+b)**(3 - 1/p)
                        for j, y in enumerate(ys):
                            support[j] += max(y[0], y[1]*u, y[2]*v) * mass
            error = max(abs(v/target-1) for v in support)
            counts = (len(first),len(second),len(third))
            assert error < .06
            print(f"nodes={counts} sampled error={error:.6e}")


def main():
    check_splits()
    check_independence()
    check_translation()
    print("PASS exact finite assignments and floating-point diagnostics")


if __name__ == "__main__":
    main()
