#!/usr/bin/env python3
"""Check the finite inequalities in Parallel pieces of planar self-conformal sets."""

from fractions import Fraction as Q
from math import factorial


N = 1024
EPSILON = Q(1, 1000 * N)
DISK_RADIUS = 16 * EPSILON
SIGNS = (-1, 1)


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def check_real_system():
    centers = {
        (sign, j): sign * (1 + Q(j, 10 * N))
        for sign in SIGNS for j in range(N)
    }
    ordered = sorted(centers.values())
    require(len(set(ordered)) == 2 * N, "centers repeat")
    require(sum(p < 0 for p in ordered) == N, "sign weights differ")
    min_gap = min(b - a for a, b in zip(ordered, ordered[1:])) - 2 * DISK_RADIUS
    require(min_gap == 68 * EPSILON, "gap between adjacent disks")
    require(max(map(abs, ordered)) + DISK_RADIUS < 8, "image leaves the large disk")

    # On |w| <= 8 the exceptional denominator has modulus in [1/2, 3/2].
    denominator_low = 1 - Q(8, 16)
    denominator_high = 1 + Q(8, 16)
    require(8 * EPSILON / denominator_low == DISK_RADIUS, "image radius")
    lower = EPSILON / denominator_high**2
    upper = EPSILON / denominator_low**2
    require(lower == Q(1, 2250 * N) < EPSILON, "lower divided difference")
    require(EPSILON < upper == Q(1, 250 * N) < 1, "upper divided difference")
    fixed = 1 / (1 - EPSILON)
    require(abs(fixed - centers[(1, 0)]) < DISK_RADIUS, "fixed point location")
    require((2 * N)**2 > 2250 * N, "dimension not above one half")
    require(2 * N < 250 * N, "dimension not below one")
    # Stronger rational margins for the two logarithmic endpoints.
    require((2 * N)**25 > (2250 * N)**13, "lower endpoint not above 13/25")
    require((2 * N)**8 < (250 * N)**5, "upper endpoint not below 5/8")
    print(f"letters={len(ordered)}  separated disks: minimum gap={min_gap}")
    print(f"real divided differences in [{lower}, {upper}]")
    print("dimension margins: 13/25 < s <= t < 5/8")
    return ordered


def check_exponential(centers):
    # Bound exp(2) by Taylor through degree 8 with a geometric majorant.
    partial = sum(Q(2**j, factorial(j)) for j in range(9))
    tail = Q(2**9, factorial(9)) / (1 - Q(2, 10))
    require(partial + tail < 8, "bound for exp(2)")

    # Lower and upper rectangles for pi/4 = integral_0^1 1/(1+x^2) dx.
    mesh = 32
    terms = [Q(mesh, mesh**2 + j**2) for j in range(mesh + 1)]
    require(4 * sum(terms[1:]) > 2, "period too small")
    arg_bound = DISK_RADIUS / (1 - DISK_RADIUS)
    log_bound = (Q(1, 10) + DISK_RADIUS) / (1 - DISK_RADIUS)
    for p in centers:
        require(1 <= abs(p) < Q(11, 10), "center outside sign band")
    require(1 - DISK_RADIUS > 0, "logarithm branch")
    require(log_bound / 2 < 1, "real part of inverse")
    require(sum(terms[:-1]) + arg_bound / 2 < 1, "imaginary part of inverse")
    derivative_bound = 32 * EPSILON / (1 - DISK_RADIUS)
    require(2 * derivative_bound**2 < 1, "maximum-metric contraction")
    print(f"exponential chart: derivative <= {derivative_bound}")


def check_cubic(centers):
    perturbation = Q(1, 100)
    require(10 * (10 + perturbation)**2 < 32**2, "cubic image bound")
    require((30 + perturbation) / 4 < 8, "cubic derivative")
    # Rewrite 2 - sqrt(3) - 1/100 > 1/4 before squaring.
    cutoff = 2 - perturbation - Q(1, 4)
    require(cutoff > 0 and cutoff**2 > 3, "inverse Lipschitz bound")
    radial_min, radial_max = Q(3, 2), Q(5, 3)
    for p in centers:
        require(radial_min**3 < 4 * abs(p) < radial_max**3, "root band")
    # cos(pi/6) > 5/6, and cos(pi/6) < 1.
    require(Q(5, 3)**2 < 3, "cosine lower bound")
    require(2 - radial_max > 0, "root left edge")
    require(2 - radial_min * Q(5, 6) < Q(5, 6), "root right edge")
    require(radial_max / 2 == Q(5, 6), "strict imaginary edge from root band")
    error = perturbation * radial_max / 4
    require(error == Q(1, 240), "perturbation bound")
    margin = Q(1, 6) / 16 - error
    require(margin == Q(1, 160) > DISK_RADIUS, "small disks not covered")
    derivative_bound = 16 * 4 * EPSILON * 8
    require(2 * derivative_bound**2 < 1, "maximum-metric contraction")
    print(f"cubic chart: covered radius={margin}  derivative <= {derivative_bound}")


def main():
    centers = check_real_system()
    check_exponential(centers)
    check_cubic(centers)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
