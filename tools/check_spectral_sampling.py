#!/usr/bin/env python3
"""Small exact checks for Sharp block entropy bounds from eigenfunction approximation.

Run with Python 3.10 or newer.  Checks also run with -O.  The sample
moments use pairs of rational numbers, and the marker tests use only
integers.  This is not a numerical test of an infinite spectral expansion.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from random import Random


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


ZERO = (F(0), F(0))
PHASES = [(F(1), F(0)), (F(0), F(1)), (F(-1), F(0)), (F(0), F(-1))]


def scale(a, z):
    return a * z[0], a * z[1]


def times(z, w):
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def subtract(z, w):
    return z[0] - w[0], z[1] - w[1]


def square(z):
    return z[0] ** 2 + z[1] ** 2


def total(vectors):
    x, y = ZERO
    for u, v in vectors:
        x += u
        y += v
    return x, y


def rounding(z):
    x, y = z
    weights = (
        1 - (abs(x) + abs(y)) / 4,
        (abs(x) + x) / 8,
        (abs(y) + y) / 8,
        (abs(x) - x) / 8,
        (abs(y) - y) / 8,
    )
    values = [ZERO] + [scale(4, v) for v in PHASES]
    require(min(weights) >= 0 and sum(weights) == 1, "invalid probabilities")
    return [(p, q) for p, q in zip(weights, values) if p]


def check_rounding():
    count = 0
    for x, y in product(range(-32, 33), repeat=2):
        z = F(x, 16), F(y, 16)
        if square(z) > 4:
            continue
        law = rounding(z)
        second = sum(p * square(q) for p, q in law)
        require(total(scale(p, q) for p, q in law) == z, "rounding mean")
        require(second == 4 * (abs(z[0]) + abs(z[1])), "second moment")
        require(second**2 <= 32 * square(z), "second moment bound")
        count += 1
    return count


def check_shared_sample():
    # The four target frequencies are read from one common triple of outputs.
    g = [(F(1), F(-1, 4)), (F(0), F(3, 2)), ZERO, (F(-3, 5), F(2, 5))]
    atoms = [(p / 4, t, q) for t in range(4) for p, q in rounding(g[t])]
    targets = [scale(F(1, 4), total(times(PHASES[-i * t % 4], z)
                                          for t, z in enumerate(g)))
               for i in range(4)]
    expected = sum(p * square(q) for p, _, q in atoms)
    losses = [F(0)] * 4
    mass = F(0)
    n = 3
    for sample in product(atoms, repeat=n):
        probability = prod(p for p, _, _ in sample)
        mass += probability
        for i in range(4):
            value = scale(F(1, n), total(times(PHASES[-i * t % 4], q)
                                        for _, t, q in sample))
            losses[i] += probability * square(subtract(value, targets[i]))
    require(mass == 1, "product mass")
    for i, loss in enumerate(losses):
        require(n * loss == expected - square(targets[i]), "sample variance")
    return len(atoms) ** n


def atan_interval(divisor):
    # Alternating bounds for arctan(1/divisor).
    total = F(0)
    for k in range(14):
        total += F((-1) ** k, (2 * k + 1) * divisor ** (2 * k + 1))
    return total, total + F(1, 29 * divisor**29)


def check_chord_ratio():
    # Machin's formula gives a short enclosure before the sine evaluations.
    a, b = atan_interval(5)
    c, d = atan_interval(239)
    low_pi = F(3141592653589793, 10**15)
    high_pi = low_pi + F(1, 10**15)
    require(low_pi < 16 * a - 4 * d <= 16 * b - 4 * c < high_pi, "pi enclosure")

    def sine(x, terms):
        return sum((-1) ** i * x ** (2 * i + 1) / factorial(2 * i + 1)
                   for i in range(terms))

    # The first chord is exactly two.  On all other arguments sine is
    # increasing.  Successive Taylor truncations bracket its value.
    n = 48
    lower = [F(2)] + [2 * sine(low_pi / 2**j, 10) for j in range(2, n + 1)]
    upper = [F(2)] + [2 * sine(high_pi / 2**j, 11) for j in range(2, n + 1)]
    require(all(0 < x <= y for x, y in zip(lower, upper)), "chord interval")
    first_tail = 2 * high_pi / 2**n
    second_tail = 4 * high_pi**2 / (3 * 4**n)
    lo = sum(lower) / (sum(x*x for x in upper) + second_tail)
    hi = (sum(upper) + first_tail) / sum(x*x for x in lower)
    require(F(7308706535149, 10**13) < lo <= hi < F(7308706535150, 10**13),
            "optimal chord ratio")
    return "0.7308706535149 < kappa < 0.7308706535150"


def check_gap():
    count = 0
    for denominator in range(3, 10001):
        d = F(1, denominator)
        m = 1
        while 2 * m <= F(2, 3) / d:
            m *= 2
        u = m * d
        require(F(1, 3) < u <= F(2, 3), "dyadic choice")
        require((u - u * u) / 4 >= F(1, 18), "dyadic obstruction")
        count += 1
    return count


def valuation(x):
    return (x & -x).bit_length() - 1 if x else -1


def check_subsets():
    rng = Random(276)
    probes = 0
    for k, markers in [(2, 0), (3, 1), (4, 2)]:
        # markers is the integer K*(1-2a) at this choice of scales.
        levels = 12 // k
        periods = [1 << (k * i) for i in range(1, levels + 1)]
        for _ in range(12):
            u = rng.randrange(periods[-1])
            selected = []
            word = bytearray(periods[-1])
            for i, period in enumerate(periods, 1):
                slots = range(1 << (i - 1), period, 1 << i)
                subset = set(rng.sample(slots, 1 << (markers * i)))
                selected.append(subset)
                for v in subset:
                    for t in range((v - u) % period, len(word), period):
                        require(not word[t], "overlapping markers")
                        word[t] = 1
            recovered = [set() for _ in selected]
            for t, bit in enumerate(word):
                if bit:
                    i = valuation(t + u)
                    require(0 <= i < levels, "unexpected marker")
                    recovered[i].add((t + u) % periods[i])
            require(recovered == selected, "subset decoding")
            probes += len(word)
    return probes


def check_odometer():
    primes = (3, 5, 11, 17, 37, 67)
    rng = Random(17276)
    observations = 0
    for depth in range(1, len(primes) + 1):
        moduli = primes[:depth]
        for _ in range(8):
            u = rng.randrange(1 << depth)
            odd = [rng.randrange(p) for p in moduli]
            recovered = [None] * depth
            horizon = 2 * 4**depth
            bits = []
            for t in range(horizon):
                j = valuation(u + t)
                fired = 0 <= j < depth and (odd[j] + t) % moduli[j] == 0
                bits.append(j if fired else None)
                if fired:
                    recovered[j] = -t % moduli[j]
            require(recovered == odd, "odometer decoding")
            # A term's dependence on lower odd coordinates is determined
            # by the separation of the markers in its truncated window.
            for i in range(depth):
                window = 2 * (depth - i - 1) + 1
                for t, label in enumerate(bits):
                    if label != i:
                        continue
                    for s in range(max(0, t - window + 1), min(horizon, t + window)):
                        low = bits[s]
                        if low is not None and low < i:
                            require((1 << low) < window, "spurious lower coordinate")
                    observations += 1
    return observations


if __name__ == "__main__":
    print("rounding inputs", check_rounding())
    print("common sample triples", check_shared_sample())
    print(check_chord_ratio())
    print("dyadic thresholds", check_gap())
    print("subset positions", check_subsets())
    print("odometer marker windows", check_odometer())
    print("all finite checks passed")
