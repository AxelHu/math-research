"""Exact spot checks on pairs of genuine finite tails. Standard library only."""

from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Enable assertions")


def tail(N, parity):
    """The size j+1 occurs binom(N,j) times on the chosen parity."""
    e = [1] + [0] * (N + 1)
    for j in range(parity, N + 1, 2):
        count = comb(N, j)
        e = [
            sum(e[d - i] * comb(count, i) * (j + 1) ** i for i in range(d + 1))
            for d in range(N + 2)
        ]
    return e


@cache
def cubic(i, j, k):
    """Ordered monomial kernel of the three mass-recursion terms times 12."""
    E, G, U = (comb(i, d) for d in (2, 3, 4))
    H_j, H_k = int(j == 0), int(k == 0)
    EE = E * comb(j, 2)
    logarithm = 12 * (E * j * k + 2 * G * j + U) - 6 * EE
    first = 6 * (E * j + G) * H_k
    second = 4 * (E * (1 + j) + EE + G * (3 + j) + 2 * U)
    second += 8 * EE + E * H_j * (3 * (k - 1) + 2 * H_k)
    return logarithm + first + second


def raw_quotient(N, u, parity):
    e = tail(N, parity)
    q = e[1]
    # [w^d]P = (v-1)^d (v e_d - u e_{d-1}).
    P = []
    for d, value in enumerate(e):
        coeff = [0] * (d + 2)
        for i in range(d + 1):
            a = comb(d, i) * (-1) ** (d - i)
            coeff[i + 1] += a * value
            if d:
                coeff[i] -= a * u * e[d - 1]
        P.append(coeff)

    denominator = [Q(0)] * (N + 2)
    numerator = [Q(0)] * (N + 2)
    for d in range(1, N + 2):
        for h, multiplier in enumerate((4, 4 * (q - u), (q - u) ** 2)):
            if d - h >= 1:
                denominator[d] += Q(
                    multiplier * (P[d - h][0] + (q - u) * (d - h == 1)), 2
                )
        # Integrate the v monomial of the three slots against dv/v.
        by_power = [0] * (d + 4)
        for a in range(1, d + 1):
            for b in range(d - a + 1):
                for i, x in enumerate(P[a]):
                    if i < 2:
                        continue
                    for j, y in enumerate(P[b]):
                        for k, z in enumerate(P[d - a - b]):
                            by_power[i + j + k] += x * y * z * cubic(i, j, k)
        numerator[d] = sum(Q(c, 12 * i) for i, c in enumerate(by_power) if c)

    assert denominator[1] == 2 * q
    ratio = []
    for d in range(N + 1):
        prev = sum(c * denominator[d + 1 - i] for i, c in enumerate(ratio))
        ratio.append((numerator[d + 1] - prev) / denominator[1])
    assert ratio[0] == Q(5, 24)
    return q, ratio


def mass_coefficients(limit):
    # Invert y = r-r^2/2 and use r'(y) = 1/(1-r) before extracting [y^m].
    F = []
    for m in range(1, limit + 2):
        earlier = sum(comb(2 * m - i, m - i) * c for i, c in enumerate(F))
        F.append(Q(2 * comb(2 * m, m - 1) - earlier, m + 1))
    return [c / (-2) ** i for i, c in enumerate(F)]


def main():
    for N in range(4, 13):
        for u in (0, 7):
            q, first = raw_quotient(N, u, 0)
            q_other, second = raw_quotient(N, u, 1)
            assert q == q_other and first[:N] == second[:N]
            diff = (-1) ** N * factorial(N)
            answer = q * (first[N] - second[N]) / diff
            assert answer == Q(5 * u, 24 * N) + Q(18 * q, prod(range(N, N + 5)))
    print("Finite tails passed for N=4..12, u=0,7")

    g = mass_coefficients(120)
    assert g[:4] == [1, -Q(1, 3), Q(5, 24), -Q(37, 240)]
    for n in range(3, 61):
        assert min(g[n : 2 * n]) < 0 < max(g[n : 2 * n + 1])
    for k in range(3, 119):
        j = k + 2
        negative = any(
            all(not t for t in g[n:j]) and (-1) ** (n + j) * comb(j, n) * g[j] < 0
            for n in range(3, j + 1)
        )
        assert g[j] and negative == (g[j] < 0)
    print("Mass coefficient signs passed through index 120")
    print("First exceptional k", [k for k in range(3, 21) if g[k + 2] < 0])


if __name__ == "__main__":
    main()
