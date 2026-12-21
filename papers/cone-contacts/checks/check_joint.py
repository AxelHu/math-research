"""Deterministic finite checks for the contact constructions of Sections 15--18.

Only the standard library is used.  The ODE solutions on the jump intervals
tested here are straight lines.  The checks use the unreduced support
inequalities in the plane, including angles, intercepts and continuations.
"""

from dataclasses import dataclass
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q

getcontext().prec = 136
ZERO, ONE, TWO = D(0), D(1), D(2)
TOL = D("1e-113")
RADIUS = ONE / 16


def near(a, b):
    assert abs(a - b) <= TOL * max(abs(a), abs(b), D("1e-50")), (a, b)


def direction(s):
    return ((1 - s * s) / (1 + s * s), 2 * s / (1 + s * s))


def rotate(e, angle):
    """Taylor series on angles smaller than 2^-20."""
    assert 0 < angle < D("1e-6")
    sine = sine_term = angle
    cosine = cosine_term = ONE
    for j in range(1, 15):
        sine_term *= -(angle * angle) / ((2 * j + 1) * (2 * j))
        cosine_term *= -(angle * angle) / ((2 * j) * (2 * j - 1))
        sine += sine_term
        cosine += cosine_term
    out = (e[0] * cosine - e[1] * sine, e[1] * cosine + e[0] * sine)
    near(dot(out, out), ONE)
    return out


def dot(v, w):
    return v[0] * w[0] + v[1] * w[1]


def guard(e, f):
    return (1 + dot(e, f)) / 2


def slope(tau, radius, beta):
    ratio = beta / tau
    # The quadratic root, computed independently of the ODE formula.
    t = tau * ((1 + radius * radius - ratio * ratio).sqrt()
               + radius * ratio) / (1 + radius * radius)
    near(t * t + (t * radius - beta) ** 2, tau ** 2)
    inverse = ((1 + radius * radius - ratio * ratio).sqrt()
               - radius * ratio) / (tau * (1 - ratio * ratio))
    near(t * inverse, ONE)
    assert 1 <= inverse * tau <= D("1.5")
    return t


def cost(t, radius, beta):
    squared = t * t + (t * radius - beta) ** 2
    return (squared / (1 + squared)).sqrt()


@dataclass(frozen=True)
class Point:
    block: int
    e: tuple
    r: D
    b: D


@dataclass(frozen=True)
class Support:
    point: Point
    t: D

    def check(self, y, guarded=False):
        x, t = self.point, self.t
        intercept = t * x.r - x.b
        assert intercept > 0
        cosine = guard(x.e, y.e) if guarded else dot(x.e, y.e)
        value = y.b - t * y.r * cosine + intercept
        assert value >= -TOL * t, (x.block, y.block, value / t)


@dataclass(frozen=True)
class Arc:
    top: Point
    bottom: Point
    t: D
    tminus: D
    tplus: D


def build_arcs(count):
    tau = [TWO ** (-i - 5) for i in range(count + 1)]
    jump = [D("0.75") * x for x in tau]
    beta = [t * D(550 + (i * 71) % 211) / D("1e8")
            for i, t in enumerate(tau)]
    for i in range(10, count, 19):
        beta[i] = beta[i + 1]  # A block of zero height range.
    rays = [direction(D(j) / 256) for j in range(-7, 8)]
    arcs = []
    for j in range(count):
        gap = (beta[j] - beta[j + 1]) / tau[j]
        assert gap >= 0

        def bound(e):
            upper = RADIUS
            for i, arc in enumerate(arcs):
                c = guard(arc.top.e, e)
                assert c >= D("0.9")
                rhs = arc.bottom.r - (arc.bottom.b - beta[j]) / arc.tminus
                if i + 1 == j:
                    rhs -= (1 - c) * 3 * gap
                upper = min(upper, rhs / c)
            return upper

        e = max(rays, key=bound)
        r = bound(e)
        if j:
            assert arcs[-1].bottom.r - TOL <= r <= arcs[-1].top.r + TOL
        t = slope(jump[j], r, beta[j])
        rho = r - (beta[j] - beta[j + 1]) / t
        near(slope(jump[j], rho, beta[j + 1]), t)
        assert gap <= r - rho <= 3 * gap
        assert RADIUS * 3 / 4 <= r <= RADIUS
        assert r > 100 * beta[j] / tau[j]
        x, y = Point(j, e, r, beta[j]), Point(j, e, rho, beta[j + 1])
        arc = Arc(x, y, t, slope(tau[j+1], rho, y.b), slope(tau[j], r, x.b))
        assert arc.tminus <= arc.t <= arc.tplus
        if j:
            assert arc.tplus <= arcs[-1].tminus + TOL
        arcs.append(arc)
    return arcs, jump


def supports_and_points(arcs):
    supports, points, extensions = [], [], []
    for j, arc in enumerate(arcs):
        x, y = arc.top, arc.bottom
        supports.extend([Support(x, arc.tplus), Support(y, arc.tminus)])
        for i in range(5):
            a = D(i) / 4
            z = Point(j, x.e, a*x.r + (1-a)*y.r, a*x.b + (1-a)*y.b)
            supports.append(Support(z, arc.t))
            points.append(z)
    return supports, points, extensions


def add_extensions(arcs, jump, extensions):
    for j, arc in enumerate(arcs):
        y = arc.bottom
        for i in range(j + 1, len(arcs)):
            later = arcs[i]
            assert y.r <= later.top.r + TOL
            t = slope(jump[i], y.r, y.b)
            r = y.r - (y.b - later.bottom.b) / t
            assert r > 0 and r <= later.bottom.r + TOL
            y = Point(j, y.e, r, later.bottom.b)
            extensions.append(y)


def cone_copies(arcs, jump, points, supports, extensions):
    """Rotate whole inward continuations and check support after rescaling."""
    new_points, new_supports = [], []
    indexes = [0, 1, 5, 14, 15, 30]
    for phase, j in enumerate(indexes):
        arc = arcs[j]
        x = arc.top
        threshold = jump[j] / (1 + jump[j] ** 2).sqrt()
        near(cost(arc.t, x.r, x.b), threshold)
        last = cost(arc.tplus, x.r, x.b)
        for k in range(6):
            angle = TWO ** (-20 - phase - len(indexes) * k)
            e = rotate(x.e, angle)
            scale = 1 - angle * angle / 32

            def copied(y):
                return Point(j, e, scale * y.r, y.b)

            for point in points + extensions:
                if point.block == j:
                    new_points.append(copied(point))
            for support in supports:
                if support.point.block != j:
                    continue
                shifted = Support(copied(support.point), support.t / scale)
                near(shifted.point.r * shifted.t, support.point.r * support.t)
                new_supports.append(shifted)
            current = cost(arc.t / scale, scale * x.r, x.b)
            assert threshold < current < last
            last = current
    return new_supports, new_points, len(indexes) * 6


def opposite(y):
    return Point(y.block, (-y.e[0], -y.e[1]), y.r, y.b)


def check_quotient_example():
    """Check boundary segments of the nonconvex lift against rational grids."""
    tests = 0
    # At the midpoint of the bottom edge the extra variable must be positive.
    # At the neighbors it may equal |x|. Mixtures matter at all tie points.
    for i in range(-24, 25):
        for j in range(-24, 25):
            x, y = Q(i, 24), Q(j, 24)
            a, b = abs(x) if i else Q(1, 100), abs(y) if j else Q(1, 100)
            for n in range(1, 8):
                t = Q(n, 8)
                z, h = t*x + (1-t)*y, t*a + (1-t)*b
                assert h >= abs(z)
                if z == 0:
                    assert h > 0
                if h == abs(z):
                    assert x*y > 0
                tests += 1
    return tests


def main():
    arcs, jump = build_arcs(52)
    directions = len(set(arc.top.e for arc in arcs))
    assert 2 <= directions < len(arcs)
    print("rational lift checks", check_quotient_example())
    print("arcs", len(arcs), "distinct directions", directions,
          "flat blocks", sum(x.top.b == x.bottom.b for x in arcs))
    supports, points, extensions = supports_and_points(arcs)
    add_extensions(arcs, jump, extensions)
    for support in supports:
        for point in points:
            support.check(point, guarded=True)
        for point in extensions:
            support.check(point)
    print("guarded primary inequalities", len(supports) * len(points))
    print("inward continuation inequalities", len(supports) * len(extensions))
    new_supports, new_points, count = cone_copies(
        arcs, jump, points, supports, extensions)
    for support in supports + new_supports:
        for point in new_points:
            support.check(point)
    for support in new_supports:
        for point in points + extensions:
            support.check(point)
    print("coupled angle inequalities",
          (len(supports) + len(new_supports)) * len(new_points)
          + len(new_supports) * (len(points) + len(extensions)))
    print("strictly decreasing copy costs", count)
    # Every test here uses literal coordinates of the opposite cap.
    other_points = [opposite(y) for y in points + extensions]
    other_supports = [Support(opposite(x.point), x.t) for x in supports]
    for support in supports + new_supports:
        for point in other_points:
            support.check(point)
    for support in other_supports:
        for point in points + extensions + new_points:
            support.check(point)
    print("opposite cap inequalities",
          (len(supports) + len(new_supports)) * len(other_points)
          + len(other_supports) * (len(points) + len(extensions) + len(new_points)))
    print("PASS")


if __name__ == "__main__":
    main()
