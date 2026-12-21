"""Deterministic independent checks for two periodic fronts.

Run with Python 3.10 or newer and the standard library. The finite walk,
family, and differential checks use exact rational arithmetic. The final
periodic example is a numerical diagnostic.
"""

from fractions import Fraction as F
from itertools import product
from math import cos, fsum, pi, prod, sqrt, tau
from random import Random


def arctangent_partial(reciprocal, last):
    return sum(
        F((-1) ** k, (2 * k + 1) * reciprocal ** (2 * k + 1))
        for k in range(last + 1)
    )


def walk_checks():
    # A stricter rational test of the exact finite-width inequality.
    # Machin's identity with upper and lower alternating partial sums.
    pi_upper = F(355, 113)
    assert 16 * arctangent_partial(5, 8) - 4 * arctangent_partial(239, 3) < pi_upper
    laws = [
        [(-1, 1), (1, 1)],
        [(-1, 2), (2, 1)],
        [(-4, 1), (-1, 3), (0, 4), (1, 7)],
        [(-2, 1), (3, 1)],
        [(0, 1)],
    ]
    total_cases = 0
    informative = 0
    for law in laws:
        den = sum(w for _, w in law)
        centered = sum(w * d for d, w in law) == 0
        second = F(sum(w * d * d for d, w in law), den)
        for width in (1, 5, 12, 24):
            # Paths are weighted by integer multiplicities, for every start.
            ways = [1] * (width + 1)
            denominator = 1
            for n in range(1601):
                if n in (0, 1, 9, 101, 1600):
                    worst = F(max(ways), denominator)
                    for cutoff in (0, 1, 2, 4):
                        keep = [(d, w) for d, w in law if abs(d) <= cutoff]
                        m = [F(sum(w * d**j for d, w in keep), den) for j in range(3)]
                        var = m[0] * m[2] - m[1] ** 2
                        pair = sum(w * v * (d - e) ** 2
                                   for (d, w), (e, v) in product(keep, repeat=2))
                        assert F(pair, den**2) == 2 * var
                        if centered and cutoff:
                            tail = F(sum(w * d**2 for d, w in law if abs(d) > cutoff), den)
                            assert second - tail - 2 * (second / cutoff) ** 2 <= var
                        factor = 1 - (pi_upper / (width + 1 + 8 * cutoff))**2 * var
                        assert 0 <= factor <= 1
                        rhs = (width + 1) * factor**n
                        assert worst**2 <= rhs
                        total_cases += width + 1
                        informative += int(rhs < 1 and worst > 0)
                ways = [
                    sum(w * ways[x + d] for d, w in law if 0 <= x + d <= width)
                    for x in range(width + 1)
                ]
                denominator *= den
    assert informative > 0
    print(f"Exact walk tests: {total_cases} starts, {informative} nontrivial positive maxima")


def differential_checks():
    rng = Random(290073)
    grid = [F(j, 8) for j in range(-8, 9)]
    for _ in range(600):
        M = F(rng.randint(1, 7))
        eps = F(rng.randint(1, 12), 12)

        def draw():
            return M * rng.choice(grid)

        p = F(rng.randint(1, 8), 8)
        k, m, U, lam, B = (draw() for _ in range(5))
        A, H, x = draw(), draw(), draw() * eps
        q, dx, dq = draw() * eps**2, draw() * eps**2, draw() * eps**3
        h = (A * x**2 + k * H * q) / 2
        dh = ((p - 1) * x**2 + 2 * A * x * dx + k * (1/p - m) * q + k * H * dq) / 2
        assert abs(h) <= M**3 * eps**2
        for sign, c, base, oldc, oldbase in ((1, 1, m, p, 1/p), (-1, p, 1/p, 1, m)):
            new = 2 * (dx + sign * dh) + c * (x + sign * h)**2 + k * base * q
            old = 2 * dx + oldc * x**2 + k * oldbase * q
            residual = sign * (2 * A * x * dx + k * H * dq) + c * (2 * sign * x * h + h**2)
            assert new - old == residual
            assert abs(residual) <= 6 * M**7 * eps**3
        dU = (1 - k * B - lam - U**2) / 2
        numerator = 1 + U + p * x
        lifted = 2 * (dU - U * p * x + p * dx - numerator) + numerator**2 + k * (B + q)
        assert lifted == -lam + 2 * p * dx + p**2 * x**2 + k * q
        u, v = -abs(draw()), abs(draw())
        du, dv = ((lam/p - p * y**2) / 2 for y in (u, v))
        floor = F(1, 8)
        level = F(rng.randint(1, 8), 8)
        speed = floor * p * (v - u) * (1 - level) / 4
        y = (1 - level) * u + level * v
        dy = (1 - level) * du + level * dv + speed * (v - u)
        assert 2 * dy + p * y**2 - lam/p <= -p * floor * (1 - level) * (v - u)**2 / 2
    print("Exact differential tests: 600 jets with both directions and the limiting speed")


def family_checks():
    grid = [F(i, 4) for i in range(5)]
    cases = 0
    for n in range(5):
        for vec in product(grid, repeat=n):
            s = 1 - prod(1 - x for x in vec)
            for c in grid:
                # Each success probability is set at its worst allowed value.
                assert c * s <= 1 - prod(1 - c * x for x in vec)
                cases += 1
    print(f"Exact conditional product tests: {cases} families and scales")


def periodic_example():
    n = 8192
    values = [cos(tau * j / n) for j in range(n)]
    assert max(abs(4 * c + (1 - (1 + 4 * c / (2 + c))) * (2 + c))
               for c in values) < 1e-13
    mean = fsum((2 + c)**2 for c in values) / n
    inverse = fsum((2 + c)**-2 for c in values) / n
    coupling = mean * inverse
    assert abs(coupling - sqrt(3)) < 1e-13
    print(f"Periodic example: coupling={coupling:.14f}, threshold={1/coupling:.14f}")
    assert 3.14 < pi < 355/113


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the checks enabled.")
    walk_checks()
    differential_checks()
    family_checks()
    periodic_example()
