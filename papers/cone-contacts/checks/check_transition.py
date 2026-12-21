"""Arithmetic and independent profile checks for sections 8 and 9.

This script is supplementary. The proofs do not rely on numerical
approximations. Run with Python 3.10+ and assertions enabled.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import sqrt


def threshold_checks():
    count = 0
    for m in range(2, 161):
        d = m - 1
        c = Q(1, d) + Q(1, 1 + m * m)
        a = c / (1 + c)
        b = 1 - a
        t = m * b / (1 + m * m)
        assert (m * t - b) ** 2 + a * a + b * b / d + t * t == a
        assert b > m * t
        assert a < Q(1, m) + Q(1, 1 + m * m)
        if m == 2:
            assert a == Q(6, 11) < Q(4, 7)
        else:
            assert c < Q(1, 2) + Q(1, d)
        allowed = 0
        for k in range(m - 1, 0, -1):
            allowed += (k + 1) ** 2
            ck = Q(1, k) + Q(1, 1 + allowed)
            assert Q(1, k) > Q(m, 1 + allowed)
            assert ck > Q(2, 1 + allowed)
            assert ck == c if k == d else ck > c
            count += 1
    print(f"{count} rational active-set bounds passed.")


def half_integer_power(z, a):
    # All exponents needed for the mixed-ball check are nonnegative halves.
    twice = int(2 * a)
    assert twice >= 0 and twice == 2 * a
    return z ** (twice // 2) * (z.sqrt() if twice % 2 else 1)


def mixed_point(ps, t):
    """Recover the normal directly from the separate ball support equations."""
    qs = [p / (p - 1) for p in ps]
    minimum = [min(qs[j:]) for j in range(len(ps))]
    u = [half_integer_power(abs(t), 1 / (q - 1)) for q in minimum]
    for _ in range(10):
        denominators = []
        for j, q in enumerate(qs):
            norm_power = 1 + sum(half_integer_power(x, q) for x in u[:j + 1])
            denominators.append(norm_power ** (1 - 1 / q))
        updated = []
        for i, x in enumerate(u):
            factor = sum(
                half_integer_power(x, qs[j] - minimum[i]) / denominators[j]
                for j in range(i, len(ps))
            )
            updated.append(half_integer_power(abs(t) / factor, 1 / (minimum[i] - 1)))
        if all(abs(a / b - 1) < D("1e-75") for a, b in zip(updated, u)):
            break
        u = updated
    else:
        raise AssertionError("Normal iteration did not stabilize")
    h = D(1)  # The second ball
    coordinates = [D(0)] * len(ps)
    for j, q in enumerate(qs):
        y = u[:j + 1]
        h_j = (1 + sum(half_integer_power(x, q) for x in y)) ** (1 / q)
        h += h_j
        for i, x in enumerate(y):
            coordinates[i] += half_integer_power(x / h_j, q - 1)
    assert all(abs(z / abs(t) - 1) < D("1e-72") for z in coordinates)
    return h, [x.copy_sign(t) for x in u]


def mixed_checks():
    count = 0
    worst = D(0)
    for d in range(1, 5):
        m = d + 1
        c = D(1) / d + D(1) / (1 + m * m)
        a = c / (1 + c)
        b = 1 - a
        t0 = m * b / (1 + m * m)
        for ps in product((D("1.5"), D(2), D(3)), repeat=d):
            exponent = ps[-1] - 1
            j = sum(
                D(ps[i:].count(ps[-1])) ** (-exponent)
                for i in range(d) if max(ps[i:]) == ps[-1]
            )
            for t in [D("1e-28"), D("-1e-28")]:
                h, u = mixed_point(ps, t)
                p = sum(u)
                # Minimize the squared norm in T,B by normal equations.
                g11 = h * h + 1 + p * p / d
                g12 = p / d - h
                g22 = 2 + D(1) / d
                det = g11 * g22 - g12 * g12
                scale, weight = -g12 / det, g11 / det
                alpha = [(weight + scale * p) / d - scale * z for z in u]
                assert all(x > 0 for x in alpha) and 0 < weight < 1 and scale > 0
                assert abs(sum(alpha) - weight) < D("1e-90")
                norm2 = (h * scale - weight) ** 2 + (1 - weight) ** 2 + scale ** 2
                norm2 += sum((x + scale * z) ** 2 for x, z in zip(alpha, u))
                jump = (2 * t0 * b * j / d * half_integer_power(abs(t), exponent))
                worst = max(worst, abs((norm2 - a) / jump.copy_sign(t) - 1))
                count += 1
    assert worst < D("1e-11")
    print(f"{count} mixed-power checks passed. Maximum relative error {worst:.4e}.")


def direct_minimum(m, h, p):
    """Quadratic minimization, separate from the derivative routine."""
    d = m - 1
    r = h - p / d
    s = 1 + h * h + p * p / d
    b = s / ((2 + 1 / d) * s - r * r)
    t = r * b / s
    assert 0 < b < 1 and t > 0
    return (t * h - b) ** 2 + (1 - b) ** 2 + t * t + (b + t * p) ** 2 / d


def integrate_piece(m, eps0, initial, x, step, slope, offset):
    d = m - 1

    def field(x, state):
        p, h = state
        num = h - p / d
        den = 1 + h * h + p * p / d
        cost = 1 + 1 / d - num * num / den
        fac = 2 * num / (den * den * (1 + cost) ** 2)
        dm_dp = fac * (den + p * num) / d
        dm_dh = fac * (h * num - den)
        height = slope * x + offset
        dp = 2 * (eps0 + x) / (dm_dp + height * dm_dh)
        return dp, dp * height

    def advance(direction, fraction):
        return tuple(a + fraction * step * b for a, b in zip(initial, direction))

    a = field(x, initial)
    b = field(x + step / 2, advance(a, 0.5))
    c = field(x + step / 2, advance(b, 0.5))
    e = field(x + step, advance(c, 1))
    weighted = [(u + 2 * v + 2 * w + z) / 6 for u, v, w, z in zip(a, b, c, e)]
    return advance(weighted, 1)


def jump_checks():
    """Rebuild the cap from L and recover inverse heights on both sides.

    The prescribed graph is affine on each piece with a jump at each
    break outside zero. Use the RK4 data for P only and a trapezoidal
    integral in the height variable to reconstruct the norm.
    """
    count = 0
    largest = 0
    for m in (2, 3, 5, 10, 20, 40):
        eps0 = sqrt(direct_minimum(m, m, 0))
        for direction in (-1, 1):
            state = (0, m)
            area = 0
            old_t = 0
            x = 0
            step = direction * 1e-4 / 64
            for piece in range(6):
                offset = direction * piece * 5e-4
                slope = 1 if direction < 0 else 3
                t = slope * x + offset
                p, _ = state
                if piece:
                    for fraction in (0, 0.25, 0.5, 0.75, 1):
                        mid = old_t + fraction * (t - old_t)
                        support = m + mid * p - (area + (mid - old_t) * p)
                        value = sqrt(direct_minimum(m, support, p))
                        largest = max(largest, abs(value - eps0 - x))
                        count += 1
                area += (t - old_t) * p
                for _ in range(64):
                    previous = state
                    state = integrate_piece(m, eps0, state, x, step, slope, offset)
                    x += step
                    t = slope * x + offset
                    p, h = state
                    area += (previous[0] + p) / 2 * slope * step
                    support = m + t * p - area
                    assert abs(support - h) < 1e-9
                    value = sqrt(direct_minimum(m, support, p))
                    largest = max(largest, abs(value - eps0 - x))
                    count += 1
                old_t = t
    assert largest < 1e-11
    print(f"{count} graph and jump checks passed. Maximum inverse error {largest:.4g}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    threshold_checks()
    with localcontext() as ctx:
        ctx.prec = 125
        mixed_checks()
    jump_checks()
