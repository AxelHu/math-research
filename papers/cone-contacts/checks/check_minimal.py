"""Finite checks for Sections 24-26, independent of the proofs.

The polyhedral computations use exact rational arithmetic. The tests of
the two lifted bases use a flat-sided stadium and explicit radial exits.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import sqrt
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def scale(x, factor):
    return tuple(t * factor for t in x)


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def project_away(x, orthogonal):
    result = x
    for vector in orthogonal:
        result = sub(result, scale(vector, dot(result, vector) / dot(vector, vector)))
    return result


def projection_on_span(columns, p):
    """Least squares on one independent sublist, or None if dependent."""
    n = len(columns)
    matrix = [[dot(x, y) for y in columns] + [dot(x, p)] for x in columns]
    for j in range(n):
        pivot = matrix[j][j]
        if not pivot:
            return None
        matrix[j] = [a / pivot for a in matrix[j]]
        for i in range(n):
            if i == j:
                continue
            matrix[i] = [a - matrix[i][j] * b for a, b in zip(matrix[i], matrix[j])]
    return [row[-1] for row in matrix]


def project_cone(p, rays):
    """Solve by enumerating independent active sublists and checking polarity."""
    for size in range(min(len(p), len(rays)) + 1):
        for active in combinations(rays, size):
            weights = projection_on_span(active, p)
            if weights is None or any(w < 0 for w in weights):
                continue
            residual = p
            for vector, w in zip(active, weights):
                residual = sub(residual, scale(vector, w))
            if all(dot(residual, x) <= 0 for x in rays):
                proj = sub(p, residual)
                assert dot(proj, residual) == 0
                return proj, sum(weights, Q(0))
    raise AssertionError("no active sublist")


def polyhedral_tests():
    rng = Random(240025)
    trials = ties = zero_projection = 0
    for length in range(1, 6):
        coordinate = [tuple(Q(i == j) for i in range(length)) for j in range(length)]
        for iteration in range(48):
            def vector():
                return tuple(Q(rng.randint(-4, 4)) for _ in coordinate)

            hidden = []
            for _ in range(iteration % 3):
                direction = project_away(vector(), hidden)
                if any(direction):
                    hidden.append(direction)
            a = [project_away(e, hidden) for e in coordinate]
            assert all(dot(q, z) == 0 for q in a for z in hidden)
            p = project_away(vector(), hidden)
            j0 = [i for i in range(length) if rng.randrange(4)]
            active = [i for i in j0 if rng.randrange(2)]
            u = tuple(sum((a[i][j] for i in active), Q(0)) for j in range(length))
            gain, _ = project_cone(p, [a[i] for i in active])
            polar = [scale(a[i], -1) for i in j0] + [a[i] for i in active]
            defect, weight_sum = project_cone(p, polar)
            corrected = sub(p, defect)
            assert all(corrected[i] >= 0 for i in j0)
            assert all(corrected[i] == 0 for i in active)
            assert dot(corrected, u) == 0 and dot(p, defect) == dot(defect, defect)
            # The lower component bound comes from the auxiliary section
            # points. Choose an x component large enough to meet that bound.
            px = max(Q(0), -min(p) / 2)
            sigma2 = px**2 + dot(gain, gain)
            assert all(p[i] <= 0 or p[i]**2 <= sigma2 for i in active)
            assert dot(defect, defect)**2 <= 4 * sigma2 * weight_sum**2
            assert dot(p, u) <= 0 or dot(p, u)**2 <= sigma2 * dot(u, u)
            trials += 1
            ties += bool(active)
            zero_projection += not any(gain)
    return trials, ties, zero_projection


def stadium(x, z):
    """Normalized section [-1,0] x {1} plus the closed unit disk."""
    offset = max(x, -1 - x, 0)
    theta = 2 * z - z * z - offset**2
    phi = 2 * sqrt(z) - x
    if z == 0:
        least_scale = -x
    elif x >= 0:
        least_scale = (x**2 + z**2) / (2 * z)
    elif -x <= z / 2:
        least_scale = z / 2
    else:
        least_scale = z - x - sqrt(-2 * x * z)
    return theta, phi, 1 - least_scale


def inside(s, x, z, u, ordered):
    theta, phi, amount = (s * value for value in stadium(x, z))
    assert min(theta, phi, amount) >= 0
    r = [s * v for v in u]
    squared = dot(r, r)
    left = s**2 + squared
    right = s + sqrt(s * theta)
    if ordered:
        previous = phi + sqrt(theta)
        for entry in r:
            previous = entry + sqrt(previous)
            if previous < 0:
                return False
        if not previous or (squared and not amount):
            return False
        left += (squared**2 / amount if amount else 0) + s**4 / previous
    else:
        numer = max(0, s**2 - r[0])**4
        if numer and not phi:
            return False
        left += numer / phi if phi else 0
    return left <= right


def base_tests():
    # Cover the mark, both ends and interior of the flat bottom, points
    # on other faces, and points with each formula for the radial exit.
    points = [(0, 0), (-1, 0), (-0.5, 0), (-0.25, 0),
              (0, 2), (-1, 2), (-0.5, 2), (-2, 1), (1, 1),
              (0, 1), (-0.125, 1), (-1, 1), (0.25, 0.5)]
    direct = ordered = mixed = 0
    s = 2.0**-48
    rng = Random(260025)
    for length in range(1, 6):
        samples = []
        for x, z in points:
            theta, phi, amount = stadium(x, z)
            assert (theta == 0) == ((x, z) in points[:9])
            assert (phi == 0) == (x == z == 0)
            assert (amount > 0) == (theta > 0 or (z == 0 and x > -1))
            for u in product((-3, 0, 2), repeat=length):
                first = next((v for v in u if v), 0)
                if x == z == 0:
                    expected = first > 0
                else:
                    expected = amount > 0 or not first
                assert inside(s, x, z, u, True) == expected
                ordered += 1
                if expected:
                    samples.append((x, z, u))
                if length == 1:
                    assert inside(s, x, z, u, False) == (phi > 0 or first > 0)
                    direct += 1
        for _ in range(256):
            x, z, u = rng.choice(samples)
            x1, z1, u1 = rng.choice(samples)
            t = rng.choice([0.25, 0.5, 0.75])
            xm, zm = t * x + (1 - t) * x1, t * z + (1 - t) * z1
            um = [t * a + (1 - t) * b for a, b in zip(u, u1)]
            am = stadium(xm, zm)[-1]
            assert am + 1e-12 >= t * stadium(x, z)[-1] + (1 - t) * stadium(x1, z1)[-1]
            assert inside(s, xm, zm, um, True)
            mixed += 1
    return direct, ordered, mixed


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("rational projections, ties, zero projections", *polyhedral_tests())
    print("ordinary extra directions, ordered directions, mixtures", *base_tests())
