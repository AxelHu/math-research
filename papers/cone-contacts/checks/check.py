"""Independent numerical checks for Contacts and domination on cones.

The proofs in the paper do not use these samples.  Run with Python 3
and the standard library, with assertions enabled.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q


def exact_euclidean_checks():
    """Rational parameters on the left semicircle, including both limits."""
    count = 0
    for denominator in range(1, 33):
        for numerator in range(denominator + 1):
            a = Q(numerator, denominator)
            width = 2 * a / (1 + a * a)
            y = (1 - a * a) / (1 + a * a)
            beta = 1 - y
            assert width * width + y * y == 1
            # Supporting form l = k (1, width, -y) - (1, 0, -1).
            k = (1 + y) / 2
            b, v1, v2 = k - 1, k * width, 1 - k * y
            assert b - v1 * width + v2 * y == -beta
            assert b + v2 >= 0
            assert b + v1 * width - v2 * y == 0
            sq = b * b + v1 * v1 + v2 * v2
            assert sq == 2 * beta - beta * beta / 2
            assert (2 - beta) ** 2 == 4 - 2 * sq
            count += 1
    tie = (-Q(1, 3), -Q(2, 3), Q(1, 3))
    assert sum(z * z for z in tie) == Q(2, 3)
    assert tie[0] + 2 * tie[1] - tie[2] == -2
    far = (Q(0), Q(-1), Q(0))
    assert sum(z * z for z in far) == 1
    assert far[0] + far[1] * 3 == -3
    print(f"{count} rational supporting-form checks and both jump contacts passed.")


def flatness_bounds(n, beta):
    """Explicit feasible horizontal shift and coordinatewise upper bound."""
    d = beta
    for _ in range(n - 1):
        shift = (d * (2 - d)).sqrt()
        d = beta + shift
    lower = shift
    upper = D(0)
    phi = beta
    for _ in range(n - 1):
        upper += (2 * (beta + upper)).sqrt()
        phi += 2 * phi.sqrt()
    return lower, upper, phi


def exact_width(n, beta):
    """A supporting normal giving the exact largest negative first coordinate.

    At each stage its prefix norm L_i satisfies
    u_i=(1-beta)/sum_{l>=i}(1/L_l).  This forces every coordinate
    from 2 through n of the supported point to equal 1-beta.
    """
    prefix_norm = D(1)
    reciprocal_sum = D(0)
    coefficient_sum = D(0)
    for _ in range(n - 1):
        t = prefix_norm * reciprocal_sum
        coefficient = (1 - beta) * prefix_norm / (1 + t)
        coefficient_sum += coefficient
        reciprocal_sum += 1 / prefix_norm
        # Stable form of sqrt(L_i^2-u_i^2).
        prefix_norm *= ((t + beta) * (2 + t - beta)).sqrt() / (1 + t)
    width = prefix_norm * reciprocal_sum
    tilt = prefix_norm / coefficient_sum
    intercept = tilt * width - beta
    assert intercept > 0
    return width, (tilt * tilt + intercept * intercept).sqrt()


def largest_scale(phi, beta):
    """Original Euclidean base, with chi=1 and rho(s)=s^2."""
    lo, hi = D(0), 2 * phi.sqrt()
    theta = (2 - beta) * beta
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid + mid * mid / phi < 1 + (theta / mid).sqrt():
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def euclidean_limits():
    errors = [D(0)] * 5
    count = 0
    for n in range(2, 15):
        gamma = D(1) / (2 ** (n - 1))
        exponent = 1 / (1 - gamma)
        constant = 2 ** (1 - gamma)
        for k in (12, 17, 24):
            beta = D(10) ** (-k * 2 ** (n - 1))
            lower, upper, phi = flatness_bounds(n, beta)
            width, eps = exact_width(n, beta)
            scale = largest_scale(phi, beta)
            slack = D("1e-120")
            assert lower <= width * (1 + slack)
            assert width <= upper * (1 + slack)
            target = constant * beta ** gamma
            quotients = [
                lower / target,
                width / target,
                upper / target,
                scale / (constant * beta ** (gamma / 2)),
                beta / (2 * gamma ** exponent * eps ** exponent),
            ]
            for i, ratio in enumerate(quotients):
                errors[i] = max(errors[i], abs(ratio - 1))
            count += 1
    limits = ["5.1e-25", "7.1e-25", "1.1e-12", "1.1e-6", "2.1e-24"]
    assert all(e < D(limit) for e, limit in zip(errors, limits))
    print(f"{count} Euclidean limit checks passed. Maximum relative errors")
    print(*(format(e, ".5e") for e in errors))


def irregular_limits():
    """Check both ends of a smoothed segment using the exact 4D formula.

    At the end of a smoothing interval the curve and its derivative
    equal those of the adjacent linear segment. The chosen radii are
    the node values raised to the power 3/2.
    """
    p = D(9) / 8
    nodes = ["1e-36", ".015625", ".25", ".8", ".95"]
    error = D(0)
    count = 0
    for gamma in (D(".25"), D(".5"), D(".75")):
        exponent = 1 / (1 - gamma)
        for factor in nodes:
            lam = D(factor)
            slope_factor = (1 - lam ** gamma) / (1 - lam)
            for A in (D(".5"), D(1), D(5)):
                large = D("1e-42")
                small = lam * large
                slope = A * slope_factor * large ** (gamma - 1)
                expected = (A * slope_factor) ** exponent
                for node, sign in ((large, -1), (small, 1)):
                    z = node * (1 + sign * node.sqrt())
                    beta = 1 - (1 - p * z) ** (1 / p)
                    width = A * large ** gamma + slope * (z - large)
                    derivative = slope * (1 - beta) ** (p - 1)
                    t = 1 / derivative
                    u = t * width - beta
                    den = 1 + t * t + (1 + u) ** 2
                    norm = ((u * u + 2 * t * t) / den).sqrt()
                    assert 0 < norm < (D(2) / 3).sqrt()
                    assert u > 0
                    target = expected if sign == -1 else lam * expected
                    ratio = beta / (norm ** exponent * target)
                    error = max(error, abs(ratio - 1))
                    count += 1
    assert error < D("1e-16")
    print(f"{count} irregular contact checks passed. Maximum relative error {error:.5e}")


def plateau_witness(m, z):
    """Recover the contact, supporting form, and nearest perturbation.

    z contains 1 minus the inverse norm of each prefix from 3 to n.
    The first two coordinates of the normal have combined norm one.
    """
    inverse_norms = [D(1)] + [1 - value for value in z]
    S = sum(inverse_norms)
    root = (2 * S * S - 1).sqrt()
    d, e = (root - 1) / (2 * S), (root + 1) / (2 * S)
    normal = [d, -e]
    norm_sq = D(1)
    for inv in inverse_norms[1:]:
        new_sq = 1 / (inv * inv)
        normal.append((new_sq - norm_sq).sqrt())
        norm_sq = new_sq
    point = [2 + d * S, -e * S]
    for i in range(2, m + 1):
        point.append(normal[i] * sum(inverse_norms[i - 1:]))
    c = sum(1 / inv for inv in inverse_norms) + 2 * d
    q = [c] + [-value for value in normal]
    height = point[0]
    tolerance = D("1e-130")
    assert abs(height + point[1] - 1) < tolerance
    assert all(1 - y < height for y in point[2:])
    assert abs(c - sum(a * b for a, b in zip(point, normal))) < tolerance

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    # Project onto the plane via its two spanning vectors.
    a1 = [D(0), D(1)] + [D(0)] * m
    diff = [D(1), D(-1), D(-1)] + [D(0)] * (m - 1)
    gram = dot(q, q) * dot(diff, diff) - dot(q, diff) ** 2
    L = (dot(q, a1) * dot(diff, diff) - dot(diff, a1) * dot(q, diff)) / gram
    w = (L * dot(q, diff) - dot(a1, diff)) / dot(diff, diff)
    assert L >= -tolerance and 0 < w < 1
    ell = [L * x - y - w * v for x, y, v in zip(q, a1, diff)]
    assert abs(dot(ell, q)) < tolerance
    assert abs(dot(ell, diff)) < tolerance
    assert abs(dot(ell, [D(1)] + point) + height) < tolerance
    sq = dot(ell, ell)
    assert abs(sq - (D(2) / 3 - (sum(1 / x for x in inverse_norms) - e) ** 2 / (3 * gram))) < tolerance
    return height, sq


def plateau_checks():
    count = 0
    worst = D(0)
    step = D("1e-28")
    for m in (1, 2, 3, 4, 5, 7, 10, 16, 28, 48, 96):
        base, start = plateau_witness(m, [D(0)] * (m - 1))
        if m == 1:
            assert base == 2 and abs(start - D(2) / 3) < D("1e-130")
            continue
        assert D(".5") < start < D(2) / 3
        M = D(m)
        root = (2 * M * M - 1).sqrt()
        d, e = (root - 1) / (2 * M), (root + 1) / (2 * M)
        dp, ep = (1 + 1 / root) / (2 * M * M), (1 / root - 1) / (2 * M * M)
        c = M + 2 * d
        H = c - 1 / M
        den = 3 * (c * c + 1) - H * H
        den_prime = (4 * c + 2 / M) * (1 - 2 * dp) + 6 / (M - 1) + 2 * H / M ** 2
        minus_derivative = (M - e) * (2 * (1 + ep) * den - (M - e) * den_prime) / (3 * den ** 2)
        assert minus_derivative > 0
        point, sq = plateau_witness(m, [step / (m - 1)] * (m - 1))
        assert point < base and sq < start
        predicted = 2 * start.sqrt() * M / root / minus_derivative
        actual = (base - point) / (start.sqrt() - sq.sqrt())
        worst = max(worst, abs(actual / predicted - 1))
        for power in (1, 2, 5, 12):
            weights = [D(k) ** power for k in range(1, m)]
            unequal = [step * z / sum(weights) for z in weights]
            height, competitor = plateau_witness(m, unequal)
            assert abs(height - point) < D("1e-130")
            if m > 2:
                assert competitor > sq
            count += 1
    assert worst < D("1e-24")
    print(f"{count} equal-height comparisons passed. Maximum left-slope error {worst:.5e}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    with localcontext() as ctx:
        ctx.prec = 160
        exact_euclidean_checks()
        euclidean_limits()
        irregular_limits()
        plateau_checks()
