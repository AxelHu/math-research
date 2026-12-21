"""Supplementary exact and numerical checks for sections 10 to 12."""

from fractions import Fraction as Q
from math import exp, hypot, sqrt


def inner(a, b):
    return sum(x * y for x, y in zip(a, b))


def scale(t, v):
    return tuple(t * x for x in v)


def greedy_cuts(sizes, costs, zeta):
    """Use all updated halfspaces and rational points on a small spherical cap."""
    candidates = []
    for i in range(-9, 10):
        s = Q(i, 1024)
        candidates.append(((s * s - 1) / (s * s + 1), 2 * s / (1 + s * s)))
    previous = []
    for j, price in enumerate(costs):
        feasible = []
        for v in candidates:
            radius = Q(1, 32)
            for i, (old_r, u) in enumerate(previous):
                dot = inner(u, v)
                assert dot * zeta >= 1
                threshold = old_r - (costs[i] - price) / sizes[i]
                radius = min(radius, threshold / dot)
            feasible.append((radius, v))
        r, v = max(feasible)
        assert r > price / sizes[j]
        assert sizes[j] ** 2 + (r * sizes[j] - price) ** 2 <= (zeta * sizes[j]) ** 2
        assert inner(v, v) == 1
        # This halfspace even contains [0,1] x [-1,1].
        assert abs(v[1]) <= r - price / sizes[j]
        if previous:
            old_radius, _ = previous[-1]
            step = (costs[j - 1] - price) / sizes[j - 1]
            assert 0 <= old_radius - r <= step
        previous.append((r, v))
    return previous


def check_supports(cuts, sizes, costs):
    steps = [(a - b) / t for a, b, t in zip(costs, costs[1:] + [0], sizes)]
    assert all(x > 0 for x in steps)
    vertices = []
    for j, (radius, direction) in enumerate(cuts):
        for k in range(j, len(cuts)):
            if radius <= 0:
                break
            assert radius <= cuts[k][0]
            vertices.append((scale(radius, direction), costs[k]))
            next_radius = radius - steps[k]
            if k + 1 < len(cuts):
                other_cost = costs[k + 1] if next_radius > 0 else 0
                distance = min(radius, steps[k])
                assert costs[k] - other_cost >= sizes[k] * distance
            radius = next_radius
    count = 0
    for (r, v), t, cost in zip(cuts, sizes, costs):
        intercept = t * r - cost
        assert intercept >= 0
        for point, height in vertices:
            assert height - t * inner(v, point) + intercept >= 0
            count += 1
    return count


def test_cuts():
    count = 0
    for zeta in (Q(1001, 1000), Q(101, 100), Q(9, 8), Q(2)):
        sizes = [Q(1, 8) / zeta ** i for i in range(32)]
        # Alternating full depths, including very small positive updates.
        costs = [t * (1 + (zeta - 1) * (i % 4) / 8) / 2 ** 18
                 for i, t in enumerate(sizes)]
        cuts = greedy_cuts(sizes, costs, zeta)
        count += check_supports(cuts, sizes, costs)
        assert len({v for _, v in cuts}) > 3
        # Finite version of the summable case, with a final height of zero.
        steps = [(a - b) / t for a, b, t in zip(costs, costs[1:] + [0], sizes)]
        line = [(sum(steps[i:]), (-1,)) for i in range(len(steps))]
        count += check_supports(line, sizes, costs)
    print(f"{count} exact support comparisons passed.")


def test_planar_profiles():
    """Use a solvable graph with both a plateau and a jump.

    The slope parameter t is reciprocal to z, not the perturbation size.
    The height equals t^2 except on [a,b), where it is a^2.
    The function Q(t) is its integral against dt/t^2.
    """
    a, b = Q(1, 16), Q(1, 8)
    records = []
    for i in range(1, 97):
        t = Q(i, 512)
        if t <= a:
            q, height = t, t * t
        elif t < b:
            q, height = 2 * a - a * a / t, a * a
        else:
            q, height = 2 * a - a * a / b + t - b, t * t
        u = t * q
        width = q + height / t
        cost1 = u * u + t * t
        constant = (2 + u) / (1 + t * t + (1 + u) ** 2)
        cost2 = (constant * (1 + u) - 1) ** 2
        cost2 += (constant * t) ** 2 + (1 - constant) ** 2
        assert (1 + q * q) / cost1 == 1 / t ** 2
        assert (1 + q * q / 2) * (1 / cost2 - Q(1, 2)) == (1 / t + q / 2) ** 2
        assert u - t * width == -height
        assert 1 + u - t * width - (1 - height) == 0
        records.append((t, q, width, height, cost1, cost2))
    for first, second in zip(records, records[1:]):
        assert first[-2] < second[-2] and first[-1] < second[-1]
        assert first[2] <= second[2]
    # Fill the missing height interval at its unique common supporting slope.
    values = [(width, height) for _, _, width, height, _, _ in records]
    jump_q = 2 * a - a * a / b
    for i in range(1, 20):
        height = a * a + (b * b - a * a) * i / 20
        values.append((jump_q + height / b, height))
    candidates = {}
    count = 0
    for width, height in values:
        times = []
        for t, q, _, _, _, _ in records:
            slack = q + height / t - width
            assert slack >= 0
            if slack == 0:
                times.append(t)
            count += 1
        assert times
        if a * a < height <= b * b:
            assert times == [b]
        candidates[height] = min(times)
    assert candidates[a * a] == a
    for t, _, _, height, _, _ in records:
        recovered = max(z for z, first in candidates.items() if first <= t)
        assert recovered == height
    print(f"{count} exact planar comparisons passed, including the jump and plateau.")


def test_singular_end():
    """Solve the inverse ODE for g(eps) = eps / log(1/eps)^2.

    Use h = 1/log(1/eps) to cancel the singularity, then check contact
    costs from the original affine coefficients, without differentiating.
    """
    maximum = 0.0
    checks = 0
    for dim in (1, 2):
        def field(h, q):
            if dim == 1:
                root = sqrt(1 + q * q)
                return root / (1 + h * h * q / root)
            eps = exp(-1 / h) if h else 0.0
            root = sqrt(1 + q * q / 2)
            damping = sqrt(1 - eps * eps / 2)
            return root / (damping * (1 + h * h * (q * damping / root - eps) / 2))

        step = 1 / 4096
        q = 0.0
        data = []
        for i in range(1024):
            h = i * step
            a = field(h, q)
            b = field(h + step / 2, q + step * a / 2)
            c = field(h + step / 2, q + step * b / 2)
            d = field(h + step, q + step * c)
            q += step * (a + 2 * b + 2 * c + d) / 6
            h += step
            if (i + 1) % 8:
                continue
            eps = exp(-1 / h)
            height = eps * h * h
            if dim == 1:
                t = eps / sqrt(1 + q * q)
                norm = hypot(t, t * q)
            else:
                t = eps / (sqrt((1 + q * q / 2) * (1 - eps * eps / 2)) - eps * q / 2)
                u = t * q
                scale_factor = (2 + u) / (1 + t * t + (1 + u) ** 2)
                # Stable expressions for scale_factor*(1+u)-1 and 1-scale_factor.
                den = 1 + t * t + (1 + u) ** 2
                constant = (u - t * t) / den
                vertical = (u + t * t + u * u) / den
                norm = hypot(constant, scale_factor * t, vertical)
            maximum = max(maximum, abs(norm / eps - 1))
            width = q + height / t
            data.append((t, q, width, height))
        for t, q, _, _ in data:
            for _, _, width, height in data:
                assert height + t * (q - width) >= -1e-12 * max(t, height)
                checks += 1
    assert maximum < 2e-14
    print(f"{checks} logarithmic-profile comparisons passed. Maximum relative error {maximum:g}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    test_cuts()
    test_planar_profiles()
    test_singular_end()
