"""Check the explicit coarse inequalities in the finite-alphabet construction.

Every operation below is rational.  Irrational endpoints are enclosed by the
displayed squared inequalities. For 0 <= s < 1 we use exp(s) <= 1/(1-s).
"""
from fractions import Fraction as Q


sigma = Q(1, 10**30)
w = Q(1, 10**100)
u = w**-3
gamma = Q(1, 100)
J = 10**7
H = 10**4
L = 1000
A = (u + 1) / (u - 1)
B = 1 + gamma * (A - 1)


def powers_and_markov_bounds():
    assert (10**402 * gamma * w**4, 10**402 * w**4) == (1, 100)
    assert Q(".447") ** 2 < Q(1, 5)
    assert Q(".866") ** 2 < Q(3, 4)
    assert 1 - 2 * Q(".447") == Q(".106")
    assert 1 - Q(".866") == Q(".134")
    assert 2 - 1 / Q(".866") > Q(4, 5)
    # If P00 >= 4/5 then -2 log(P00) <= 2*(1/P00 - 1) < 1.
    assert 2 * (Q(5, 4) - 1) < 1
    assert Q(32, J) < Q(1, 10 * H)
    assert Q(1, J - 1) < Q(1, 2)
    assert 1 - 636 * sigma > 1 - Q(".447")
    assert 1 / ((1 - 636 * sigma) * Q(".866")) < 1 + Q(".447")
    assert 4 * w - 5 * w**2 > B - 1
    assert 1 - (1 - 3 * w)**2 < 6 * w
    assert gamma * (1 - 3 * w)**2 > Q(".005")
    print("Ordinary digit counts, root probability, connection count and shifts passed.")


def two_moments():
    assert Q(".01") <= gamma * A <= Q(".01001")
    p = Q(".106")
    tail_mass = Q(1, 4) / (L - p)**2
    tail_moment = Q(1, 2) / (L - p) + p * Q(1, 4) / (L - p)**2
    assert tail_mass < Q(3, 10**7) and tail_moment < Q(".00051")
    floor = Q(1, 10**12)
    Mlo = Q(".01") - Q(3, 10**7) - floor * L
    Tlo = Q(".01") - Q(".00051") - floor * L**2 / 2
    for M in (Mlo, Q(".01001")):
        for T in (Tlo, Q(".01001")):
            alpha = 20 * (Q("1.25") * M - T)
            beta = 20 * (T - Q(".75") * M)
            assert Q(".03") < min(alpha, beta) <= max(alpha, beta) < Q(".07")
    assert floor * L**3 < Q(".2")
    assert (floor + Q(".07")) * Q("1.3")**3 < Q(".2")
    assert floor / 8 > Q(1, 10**13)
    # Two moments in every inverted row, including exits into other nonroot states.
    for z in (1 - 2 * w, 1 - Q("2.1") * w):
        tau = w**4
        s = u**-2
        f0, f1 = w**2 - gamma * s, w**2 - s
        v0, v = (1 - gamma * w) / (1 - gamma * tau), (1 - w) / (1 - tau)
        b0 = 1 - z**2 - w**2
        for j in (0, 1):
            H0 = (B - gamma * A * s * u**j - f0 * v0**j
                  - gamma * (A - 1) * f1 * v**j - B * b0) / z**2
            Hk = A * (1 - s * u**j - f1 * v**j - b0) / z**2
            assert H0 == B and Hk == A
            assert Hk * (u - 1) / (u + 1) == 1
            assert H0 - 2 * gamma / (u - 1) == 1
    print("Tail bounds, four moment corners and offset inversion passed.")


def density_and_quantile_estimates():
    p = Q(".134")
    t = Q(".145")
    assert p + p**2 / (2 * (1 - p)) < t
    assert p + (1 - p) * (1 + t) / 2 < Q(".7")
    assert Q(".447")**2 * (1 - t**2) > (2 * t)**2
    ratio = 1 / (1 - 2 * p)
    assert ratio**3 / 2 < 2
    assert ratio**3 / 2 * (1 + 3 * ratio) < 10
    assert 1 - (4 * sigma + 2 * w) > Q(".8")
    assert 1 / (1 - 4 * sigma - 2 * w) < Q("1.2")
    # log(y/x) >= 1 - x/y for y > x > 0.
    for a in (Q(".5"), Q(".553")):
        base = (a, Q(".7"), Q(".8"), Q("1.2"), Q("1.3"), Q(L))
        cuts = base + tuple(x * u for x in base)
        assert min(1 - x / y for x, y in zip(cuts, cuts[1:])) > Q(".07")
    assert 2 * H * sigma < Q(".07")
    assert Q(10**4) * w / sigma**2 == Q(1, 10**36)
    assert 2 * (10**4 + 1) / (u - 1) < Q(1, 10**294)
    assert Q(1, 10**14) / (u * L)**2 == Q(1, 10**620)
    assert H * sigma * 2 * 10**18 < 1
    # exp(1) < 2.72 by summing through order 5 and geometrically bounding the tail.
    exp_bound = 1 + 1 + Q(1, 2) + Q(1, 6) + Q(1, 24) + Q(1, 120) + Q(7, 6 * 720)
    assert exp_bound < Q("2.72")
    assert 12 * exp_bound**2 / H < Q(".009")
    assert Q(".009") * 11 / (1 - 11 * sigma) < Q(".11")
    assert Q(".11") / (1 - Q(".11") * sigma) < 1
    assert Q(3, 4) * (38 / (1 - Q(19, H)) + 2) < 32
    delta = Q(1, 10 * H)
    assert (Q(1, H) + delta) / (2 * (1 - delta)) < Q(1, H)
    print("Bounded rectangles, log supports, inverses and quantile estimates passed.")


if __name__ == "__main__":
    powers_and_markov_bounds()
    two_moments()
    density_and_quantile_estimates()
