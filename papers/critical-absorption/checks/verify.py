"""Independent finite tests for Critical absorption. Python 3 standard library."""

from fractions import Fraction as Q
from math import cos, exp, fsum, isclose, log, pi, sin
from random import Random


def check_family_law():
    # Weight step +/-log(2), with Q probabilities 1/2 each.
    # Under the tree law every sibling has the same displacement.
    # N equals 1 or 2 with probabilities 3/4 and 1/4, independently
    # of the sign. A negative displacement has probability 1/5.
    atoms = [
        (n, sign, pn * ps, Q(2) ** (-sign))
        for n, pn in [(1, Q(3, 4)), (2, Q(1, 4))]
        for sign, ps in [(-1, Q(1, 5)), (1, Q(4, 5))]
    ]
    mass = sum(p * d * w for d, _, p, w in atoms)
    center = sum(p * d * w * x for d, x, p, w in atoms)
    assert (mass, center) == (1, 0)
    # Tilt the path-law probabilities toward the smaller family,
    # then normalize exactly under the weighted one-step law.
    tilt = [(p, d * w * Q(1, d)) for d, _, p, w in atoms]
    scale = sum(p * y for p, y in tilt)
    family = [(p, y / scale) for p, y in tilt]
    cap = max(y for _, y in family)
    assert sum(p * y for p, y in family) == 1
    # Parent totals are independent across the two families.
    for share in [Q(0), Q(1, 5), Q(1, 2), Q(7, 8), Q(1)]:
        moment = sum(
            p * q * (share * y + (1 - share) * z) ** 2
            for p, y in family for q, z in family
        )
        assert moment <= 1 + max(share, 1 - share) * cap
    print("siblings perfectly correlated, exact rational family moments verified")


def check_interval(width, steps):
    # Q(-1)=2/3, Q(2)=1/3. The tilted sine coefficient vanishes at
    # t=log(sec(k))/3. Use direct recursion for the killed probabilities.
    k = pi / width
    tilt = -log(cos(k)) / 3
    rate = (2 * exp(-tilt) * cos(k) + exp(2 * tilt) * cos(2 * k)) / 3
    wave = [exp(tilt * j) * sin(k * j) for j in range(width + 1)]

    def advance(v):
        return [
            (2 * (v[j - 1] if j else 0) + (v[j + 2] if j + 2 <= width else 0)) / 3
            for j in range(width + 1)
        ]

    for value, target in zip(advance(wave), wave):
        assert value + 1e-13 >= rate * target
    alive = [1.0] * (width + 1)
    for _ in range(steps):
        alive = advance(alive)
    for j, value in enumerate(alive):
        assert value + 1e-13 >= (rate**steps) * wave[j] / max(wave)
    print(f"width {width:3d}, time {steps:5d}, midpoint survival {alive[width // 2]:.10f}")


def hierarchy(depth, theta, clocks):
    # Symbolic first-order jets in rational arithmetic. Starting from
    # independent clock values, differentiate by the recursive chain
    # rule instead of substituting either claimed Riccati identity.
    speed, derivative = Q(1), Q(0)
    p = dp = s = Q(0)
    for i in range(depth + 2):
        old = speed
        speed = old / clocks[i]
        derivative = (derivative * clocks[i] - old * old) / clocks[i]**2
        if i < depth:
            p += speed
            dp += derivative
            s += speed**2
            assert 2 * dp + p**2 == -s
        elif i == depth:
            d, dd = speed, derivative
        else:
            e, de = speed, derivative
    y = p + (1 + theta) * d - e
    dy = dp + (1 + theta) * dd - de
    assert 2 * dy + y**2 == -s - (1 - theta**2) * d**2 - 2 * theta * d * e + 3 * e**2
    # At b=1 the derivative of the lower-wall reserve dominates
    # half the next squared speed. Ignoring -3 S'/2 can only reduce it.
    z, dz = p + d, dp + dd
    gain = (Q(3, 2) * (1 - s) - (1 + z)) / 3 - dz - 1 / (6 * (1 + z)**2)
    assert gain == d**2 / 2 + z**3 * (4 + 3*z) / (6 * (1 + z)**2)


def check_hierarchy():
    rng = Random(20261221)
    for depth in range(20):
        for _ in range(15):
            clocks = [Q(rng.randint(1, 10**3), rng.randint(1, 10)) for _ in range(depth + 2)]
            theta = Q(rng.randint(0, 50), 7)
            hierarchy(depth, theta, clocks)
    print("300 exact jet tests, logarithmic depths 0 through 19")


def check_tail():
    # Positive contribution from the tail beyond W. Truncated sums are
    # caught between the two neighboring integral estimates.
    for width in [32, 256, 4096, 65536]:
        end = 6 * width
        partial = fsum(1 / (j * log(j)**2) for j in range(width + 1, end + 1))
        low = 1 / log(width + 1) - 1 / log(end + 1)
        high = 1 / log(width) - 1 / log(end)
        assert low < partial < high
        assert isclose(log(width) * (partial + 1 / log(end)), 1, rel_tol=0.01)
    print("bounded-offspring example, truncated tail between integral bounds")


def main():
    check_family_law()
    for width in [16, 32, 64, 96]:
        check_interval(width, width * width // 3)
    check_hierarchy()
    check_tail()
    print("FINITE_TESTS_PASS")


if __name__ == "__main__":
    main()
