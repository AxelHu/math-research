"""Exact finite checks for the supplement to Preprint 247.

Run with Python 3.10 or later. Only standard-library integer and rational
arithmetic is used. The examples illustrate the arguments at finite lengths.
"""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


def require(statement, message):
    if not statement:
        raise ArithmeticError(message)


def affine_cuts():
    """Translations are recorded by their numerators with denominator b**n."""
    b = 4
    levels = [{0}]
    for _ in range(5):
        levels.append({b * u + j for u in levels[-1] for j in (0, 1, b)})
    require(len(levels[2]) == 8, "the length-two relation is missing")
    examined = 0
    maximal = 0
    for n in range(1, 6):
        for m in range(1, 6):
            counts = {}
            for u, v in product(levels[n], levels[m]):
                z = b**m * u + v
                counts[z] = counts.get(z, 0) + 1
                examined += 1
            maximal = max(maximal, max(counts.values()))
    require(maximal == 2, "cut multiplicity changed")
    print("Affine cuts:", examined, "decompositions, maximum multiplicity", maximal)


def affine_parity():
    """Check sufficient strict inequalities without listing the large alphabet."""
    q = a = Q(1, 2)
    P = Q(3, 4)
    N = 3
    m = 256
    xi = a - q * P
    zeta = Q(9, 64)
    s = zeta / (3 * a)
    eta = min((zeta - xi) / 2, a / 2 - xi)
    require(0 < xi < a / 2 and xi < zeta < (1 + Q(1, N)) * xi, "tilts")
    require((m * P).denominator == 1 and m * P >= 1, "dyadic mass")
    require(1 + a - m * eta < 0, "all-even test")
    for j in range(1, N + 1):
        # log_2(1 - 2**(-m*P)) >= -1.
        lower = (xi * (j + 1) - zeta * j) * m - q * j - a * s * (j + 1)
        require(lower > 0, "odd test")
    print("Affine parity: all even lengths and odd lengths through", 2 * N + 1,
          "at s =", s)


def compose(M, W):
    a, b, c, d = M
    e, f, g, h = W
    return (a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h)


def norm(M):
    """Supremum of the derivative modulus on [0,1] for a fractional linear map."""
    a, b, c, d = M
    require(min(d, c+d) > 0, "pole or wrong denominator sign")
    return abs(a*d - b*c) / min(d, c+d)**2


def root64_floor(x, bits):
    """Return the floor of 2**bits times the positive 64th root."""
    num = x.numerator << (64 * bits)
    den = x.denominator
    k = num // den
    for _ in range(6):
        k = isqrt(k)
    require(k**64 * den <= num < (k+1)**64 * den, "root enclosure")
    return k


def separated_parity():
    """Bound W_n(1/32,1) and certify the cap condition for every odd test."""
    t = Q(1971, 2000)
    u = (1 - t) / 4
    v = u * (1 + t)
    epsilon = Q(1, 2**24)
    f = (v/2 - t, (1+t)/2 - v/4, v, 1-v/2)
    g = (u, Q(0), Q(0), Q(1))
    f_min = (f[0] + f[1]) / (f[2] + f[3])
    f_max = f[1] / f[3]
    require(0 < u < f_min < f_max < 1, "separated intervals")
    rho = max(norm(f), norm(g))
    require(0 < rho < 1 and 1 - rho > Q(13, 2048), "duration lower bound")
    bits = 44
    unit = 1 << bits
    current = [((Q(1), Q(0), Q(0), Q(1)), Q(1))]
    for n in range(1, 10):
        current = [(compose(M, A), p*w) for M, p in current
                   for A, w in ((f, 1-epsilon), (g, epsilon))]
        # Strong separation gives distinct maps at each depth.
        lo = sum(root64_floor(p**32 * norm(M), bits) for M, p in current)
        hi = lo + len(current)
        if n % 2:
            require(lo > unit, f"odd pressure at n={n}")
            # For the normalized weights a fixed g marginal is at most
            # sqrt(epsilon) * (1 + sqrt(epsilon))**(n-1) / W_n.
            require(Q(1, 4096) * (1 + Q(1, 4096))**(n-1) < Q(1, 2048),
                    "binary entropy bound")
        else:
            require(hi < unit, f"even pressure at n={n}")
        print(f"Separated parity: n = {n}, scaled (W_n - 1) in [{lo-unit}, {hi-unit})")
    print("Scaling factor:", unit)


def one_low():
    """High slope 2/3 with translations 0 and 1/3, low slope 1/2."""
    checked = 0
    for h in range(1, 5):
        digits = [sum(k * 2**i * 3**(h-1-i) for i, k in enumerate(word))
                  for word in product((0, 1), repeat=h)]
        require(len({d % 3**h for d in digits}) == 2**h, "block congruence")
        for ell in range(1, 5):
            P, D = 2**h, 3**h * 2**ell
            values = {0}
            for n in range(1, 4):
                values = {D * v + P**(n-1) * z for v in values for z in digits}
                require(len(values) == 2**(n*h), "collision between complete blocks")
                checked += len(values)
    print("One low letter:", checked, "products in 48 block tests")


if __name__ == "__main__":
    affine_cuts()
    affine_parity()
    separated_parity()
    one_low()
