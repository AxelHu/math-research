"""Exact checks of the profile and the nonlinear scale step."""

from fractions import Fraction as F
from itertools import product
from math import ceil


def profile():
    checks = 0
    for j in range(1, 21):
        root = F(j, 21)
        a = root * root
        v0 = 1 / (1 + root)
        peak = 2 * a / (1 + root) ** 2
        assert peak < F(1, 2)
        for v in [F(i, 32) for i in range(33)] + [v0]:
            low = 2 * (1 - v) / (1 - v + a * v)
            bound = a * v * low
            assert bound == (1 - v) * (2 - low) <= peak
            assert (bound == peak) == (v == v0)
            for x in [F(i, 16) for i in range(33)]:
                assert min(a * v * x, (1 - v) * (2 - x)) <= bound
                checks += 1
    print(f"rational profile comparisons {checks}, endpoints and exact maxima included")


def scale_step():
    # Write a, b as 2^(-A), 2^(-B), with r=2^(-m), h=2^(-l).
    checks = 0
    for l in [1, 2, 5, 8]:
        for alpha in [F(1), F(3, 5), F(1, 4)]:
            m0 = ceil(l / alpha)
            assert (m0 - 1) * alpha < l <= m0 * alpha
            for m in [m0, m0 + l]:
                for A in range(l + 1):
                    for B in range(A + 1):
                        for d in [F(1), F(5, 4), F(5, 3), F(2)]:
                            # Taylor errors in u and in the selected spatial variable.
                            assert m * (1 + alpha) >= m + l
                            assert (m + B) * (1 + alpha) >= m + A
                            # Product of the three conditional mass charges.
                            exact = d * B + d * m + A - B
                            common = d * m + (d - 2) * l + A + B
                            assert exact >= common
                            # Test a highly unbalanced normalized cell as well.
                            for log_reciprocal in [2 * m, 10 * m + 1]:
                                log_density = log_reciprocal - d * m - (d - 2) * l
                                assert log_density >= 0
                                assert 2 * l - log_density + log_reciprocal == d * (m + l)
                            checks += 1
    print(f"exact two-scale charge tests {checks}")


def nonlinear():
    # Identify (a,b) with a+ib. Test phi=x+x^2/8+(u+i u^2)y.
    # The Jacobian of (position, velocity) has diagonal blocks
    # 1+x/4 and 1+2iu. The derivative in y may even vanish at u=0.
    count = 0
    for a, b, u in product([F(i, 8) for i in range(-8, 9)], repeat=3):
        x_det = (1 + a / 4) ** 2 + (b / 4) ** 2
        velocity_det = 1 + 4 * u * u
        assert x_det >= F(9, 16)
        assert x_det * velocity_det >= F(9, 16)
        assert (u * u + u ** 4 == 0) == (u == 0)
        count += 1
    print(f"nonlinear rank examples {count}, including the singular y-derivative at u=0")


if __name__ == "__main__":
    profile()
    scale_step()
    nonlinear()
