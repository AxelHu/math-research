"""Finite regression checks for the extra construction in Section 23.

All comparisons are rational.  The first check uses a local dyadic model
for G with G(x) = 2 D x.  It implements the scalar function L on long
flat and descending runs.  No infinite packing is simulated.
"""
from fractions import Fraction as Q
from random import Random


def gamma(u):
    return u - u * u


def scalar_test():
    b = 256
    eta = Q(1, 4096)
    c0 = Q(1, 16)            # p = 16
    assert b > 2 * 6 / c0 and eta < Q(1, 4 * b)
    tested = 0
    thresholds = 0
    for scale in (11, 14, 17, 21):
        radius = Q(1, 2**scale)
        depth = radius**12
        step = eta * depth
        for offset in (-1, 0, 1):
            for flat in (0, 5, 9, 12, 45, 130):
                u0 = radius + offset * radius**3
                # After 'flat' steps the selected run is continued until
                # u = 0. The exact number of remaining weights is huge.
                assert (u0 / step).denominator == 1 and u0 > 256 * step

                def u(j):
                    return u0 - step * max(0, j - flat)

                # At tau_i = 1 the h-th local knot is b * 2^(-h).
                # Bound the unsummed cost beyond the last explicit knot
                # by the geometric tail, using 0 <= w_h <= eta D.
                stop = 112
                upper_error = 2 * step * b / (2**stop)
                cost = [Q(0) for _ in range(stop + 1)]
                for j in reversed(range(stop)):
                    w = gamma(u(j)) - gamma(u(j + 1))
                    assert 0 <= w <= step
                    cost[j] = cost[j + 1] + w * b / (2**j)
                for t in (Q(1, 2), Q(5, 8), Q(13, 16), Q(1)):
                    ratios = [Q(1, 2), Q(3, 4), 1 - 4 * radius**2,
                              Q(1), 1 + 4 * radius**2, 1 + 8 * radius,
                              Q(3, 2), Q(2), Q(5), Q(6)]
                    for ratio in ratios:
                        s = t * ratio
                        j = next(h for h in range(stop) if s * 2**h >= b)
                        # L(s) / s lies between lo and hi, inclusive.
                        hi = gamma(u(j)) - cost[j] / s
                        lo = hi - upper_error / s
                        goal = gamma(radius)
                        assert goal - 2 * radius**3 <= lo <= hi <= goal + 2 * radius**3
                        assert cost[j] + upper_error <= 2 * depth * c0 * t / 4
                        if s * 2**j == b:
                            # Both one-sided derivatives must give the same value.
                            assert hi == gamma(u(j + 1)) - cost[j + 1] / s
                            thresholds += 1
                        if abs(ratio - 1) <= 4 * radius**2:
                            # Room for W and for the primary loss 6 a_i.
                            assert hi * ratio + 2 * depth < radius - 12 * depth
                        if ratio >= 1 + 8 * radius:
                            # Exclusion of a radial term outside the narrow cap.
                            assert lo * ratio > radius + radius**2
                        tested += 1
    return tested, thresholds


def direction_test():
    random = Random(21923)
    tested = 0
    for root in range(1, 5):
        p = root**2
        c0 = Q(1, 4 * root)
        e = Q(1, root)
        # Rational stereographic coordinates. The horizontal norm in
        # x is represented by one scalar, the y component by p scalars.
        zero = [Q(0)] * p
        probes = [(Q(j, 256), zero) for j in range(257)]
        for _ in range(128):
            raw = [random.randrange(-8, 9) for _ in range(p)]
            average = Q(sum(raw), p)
            tangent = [(entry - average) / 2**15 for entry in raw]
            probes.append((Q(random.randrange(-32, 33), 2**15), tangent))
        for j in range(10, 25):
            for sign in (-1, 1):
                probes.append((Q(0), [Q(sign * (1 - p), 2**j)]
                               + [Q(sign, 2**j)] * (p - 1)))
        for h, tangent in probes:
            assert sum(tangent) == 0
            delta = h**2 + sum(x**2 for x in tangent)
            x = 2 * h / (1 + delta)
            y = [(e * (1 - delta) + 2 * w) / (1 + delta) for w in tangent]
            assert x**2 + sum(z**2 for z in y) == 1
            theta2 = x**2 + sum((z - e)**2 for z in y)
            excess = root * max(y) + 2 * abs(x) - 1
            assert excess >= 0 and excess**2 >= theta2 / 32**2
            # Only one uncancelled y index may remain. In the small-x
            # case that index alone must suffice, wherever it occurs.
            if abs(x) < Q(1, 4):
                assert min(y) >= c0
            assert x**2 + min(z * z for z in y) >= c0**2
            tested += 1
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    scalar, knots = scalar_test()
    directions = direction_test()
    print(f"Section 23: scalar {scalar}, knots {knots}, directions {directions}")
