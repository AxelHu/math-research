"""Finite checks for the attainable budgets in Sections 19 and 20.

The first check is exhaustive on a small discrete grid with both left and
right jumps.  The second uses an exact piecewise linear primary arc with
several simultaneous angular copies, including delayed plateau contacts.
The elementary slope helper comes from Section 18.  Extra precision is used
to recover slopes independently from short chords of length comparable to
the fourth power of a small angle.
"""

from decimal import Decimal as D, getcontext
from itertools import combinations_with_replacement

from check_joint import Point, Support, cost, direction, near, rotate, slope

getcontext().prec = 220


def inverse_check():
    """Test the lower inverse of the modified profiles on all compact pieces."""
    tests = 0
    open_endpoints = 0
    for data in combinations_with_replacement(range(1, 6), 9):
        left, value, right = data[::3], data[1::3], data[2::3]
        eligible = [(i, b) for i in range(3)
                    for b in range(left[i], value[i] + 1)]
        for mask in range(1, 1 << len(eligible)):
            chosen = [p for k, p in enumerate(eligible) if mask & (1 << k)]
            for eta in range(1, 6):
                modified = [max([0, right[i] - eta]
                                + [b for j, b in chosen if j <= i])
                            for i in range(3)]
                assert all(right[i] - eta <= modified[i] <= right[i]
                           for i in range(3))
                assert modified == sorted(modified)
                for b in set(b for _, b in chosen):
                    first = min(i for i, y in chosen if y == b)
                    actual = next(i for i, y in enumerate(modified) if y >= b)
                    assert actual == first
                    for i in range(first, 3):
                        assert b <= value[i]
                        if value[i] == b:
                            assert value[first] == b
                    if first > 0 and value[first-1] < b == right[first-1]:
                        open_endpoints += 1
                    tests += 1
    print("integer lower inverse equalities", tests,
          "including excluded upper jump endpoints", open_endpoints)


B0 = D("0.00001")
BM = D("0.00004")
B1 = D("0.00008")
R0 = D("0.04")
A0 = D("0.010")
UM = D("0.012")
VM = D("0.014")
U1 = D("0.017")
V1 = D("0.019")
A1 = D("0.020")
AXIS = direction(D(0))


def budget(t):
    return t / (1 + t * t).sqrt()


def primary_arc(phase, eta, angle, points, supports):
    """The mid height BM is delayed from UM to VM whenever eta is positive."""
    e = AXIS if angle == 0 else rotate(AXIS, angle)
    knots = [(B0, A0), (BM - eta, UM)]
    if eta:
        knots.append((BM, VM))
    knots.extend([(B1, U1)])
    z = Point(phase, e, R0, B0)
    out = [z]
    supports.append(Support(z, slope(A0, z.r, z.b)))
    for height, tau in knots[1:]:
        t = slope(tau, z.r, z.b)
        y = Point(phase, e, z.r + (height - z.b)/t, height)
        near(t, slope(tau, y.r, y.b))
        near(cost(t, y.r, y.b), budget(tau))
        supports.extend([Support(z, t), Support(y, t)])
        out.append(y)
        if height == BM:
            near(cost((height-z.b)/(y.r-z.r), y.r, y.b),
                 budget(VM if eta else UM))
        z = y
    supports.append(Support(z, slope(A1, z.r, z.b)))
    points.extend(out)
    return out


def delayed_top(phase, angle, original, points, supports):
    x, y = original[-1], original[-2]
    e = rotate(AXIS, angle)
    scale = 1 - angle * angle / 32
    t = slope(V1, scale*x.r, x.b)
    old_threshold = cost(scale*t, x.r, x.b)
    assert budget(U1) < old_threshold < budget(V1)
    xi = angle ** 4
    old_slope = (x.b - y.b) / (x.r - y.r)
    old_radius = x.r - xi / old_slope
    lower_scale = (scale*x.r - xi/t) / old_radius
    assert scale < lower_scale < 1
    copied = Point(phase, e, scale*x.r, x.b)
    blocker = Point(phase, e, lower_scale*old_radius, x.b-xi)
    for z in original[:-1]:
        points.append(Point(phase, e, lower_scale*z.r, z.b))
    points.extend([copied, blocker])
    supports.append(Support(copied, t))
    projected = (copied.b - blocker.b) / (copied.r - blocker.r)
    assert abs(projected / t - 1) < D("1e-83")
    near(cost(t, copied.r, copied.b), budget(V1))


def angular_checks():
    points, supports = [], []
    original = primary_arc(0, D(0), D(0), points, supports)
    delayed = 0
    for j in range(24):
        angle = D(2) ** (-20 - j)
        if j % 3 == 0:
            delayed_top(j+1, angle, original, points, supports)
            delayed += 1
        elif j % 3 == 1:
            arc = primary_arc(j+1, angle**4, angle, points, supports)
            assert arc[-1].r < original[-1].r
        else:
            scale = 1 - angle*angle/32
            e = rotate(AXIS, angle)
            for z in original:
                points.append(Point(j+1, e, scale*z.r, z.b))
            y = points[-1]
            t = slope(U1, original[-1].r, B1) / scale
            assert budget(U1) < cost(t, y.r, B1) < budget(V1)
            supports.append(Support(y, t))
    # Test the common lower part and the anchor extremes as well.
    for j in range(101):
        u = D(j) / 100
        points.append(Point(-1, AXIS, u*R0, u*u*B0))
    points.extend([Point(-2, AXIS, D(1), D(1)),
                   Point(-3, (-AXIS[0], -AXIS[1]), D(1), D(1))])
    for support in supports:
        for point in points:
            support.check(point)
    print("rotated support checks", len(points) * len(supports))
    print("delayed grid tops", delayed, "interior plateau adjustments", 8)


if __name__ == "__main__":
    inverse_check()
    angular_checks()
    print("PASS")
