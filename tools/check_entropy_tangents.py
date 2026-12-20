#!/usr/bin/env python3
"""Reproduce finite checks for Preprint 232.

The modular and word counts are exact. Complex identities and entropy
bounds are evaluated in double precision as diagnostics. The proof of
the theorems does not depend on the sampled parameters.
"""
import cmath
from collections import defaultdict
from fractions import Fraction
from math import fsum, gcd, log, pi


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def close(lhs, rhs, context):
    error = abs(lhs - rhs)
    require(error <= 2e-9 * (1 + abs(rhs)), (context, lhs, rhs, error))


def root(index, modulus):
    return cmath.exp(2j * pi * ((index % modulus) / modulus))


def factors(n):
    out = {}
    trial = 2
    while trial * trial <= n:
        while n % trial == 0:
            n //= trial
            out[trial] = out.get(trial, 0) + 1
        trial += 1
    if n > 1:
        out[n] = 1
    return out


def adjust(p, b):
    left = factors(p)
    right = factors(b)
    ratio = min(Fraction(right.get(s, 0), e) for s, e in left.items())
    power, denominator = b ** ratio.denominator, p ** ratio.numerator
    q, rem = divmod(power, denominator)
    require(rem == 0, (p, b, "nonintegral adjusted multiplier"))
    if q == 1:
        raise ValueError("multiplicatively dependent pair")
    require(any(q % s for s in left), (p, b, q, "no missing prime"))
    return q


def classes(p, q, h, d, length):
    modulus = p ** ((q + 2) * d)
    require(0 < h < 2 ** d, "frequency outside tested regime")
    rows = []
    owner = {}
    for i in range(d):
        groups = defaultdict(list)
        residue = (p ** i * h) % modulus
        for j in range(length):
            require(residue, (p, q, i, j, "zero frequency"))
            require(owner.setdefault(residue, i) == i,
                    (p, q, h, d, i, j, "cross-row collision"))
            positions = groups[residue]
            if positions:
                require(j - positions[-1] >= d,
                        (p, q, h, i, j, "adjacent collision"))
            positions.append(j)
            residue = residue * q % modulus
        require(max(map(len, groups.values())) <= length // d + 1,
                (p, q, h, "capacity"))
        rows.append(groups)
    return modulus, rows


def check_orthogonality(p, q, h, d, length):
    modulus, rows = classes(p, q, h, d, length)
    coefficients = [
        [complex((j * 13 + i * 5) % 7 - 3, (j * 17 + 2 * i) % 11 - 5)
         for j in range(length)]
        for i in range(d)
    ]
    grouped = sum(
        abs(sum(coefficients[i][j] for j in positions)) ** 2
        for i, groups in enumerate(rows)
        for positions in groups.values()
    )
    frequencies = [
        [(p ** i * h * pow(q, j, modulus)) % modulus for j in range(length)]
        for i in range(d)
    ]
    roots = [root(r, modulus) for r in range(modulus)]
    samples = [
        sum(coefficients[i][j] * roots[(freq * r) % modulus]
            for i, row in enumerate(frequencies)
            for j, freq in enumerate(row))
        for r in range(modulus)
    ]
    close(sum(samples) / modulus, 0, "mean over inverse branches")
    close(fsum(abs(z) ** 2 for z in samples) / modulus, grouped,
          "residue Parseval")
    return d * length - sum(map(len, rows))


def entropy(weights):
    return -fsum(x * log(x) for x in weights if x > 0)


def check_conditional_words(q, length):
    size = q ** length
    # Unequal weights, empty suffixes and some deterministic digit laws.
    counts = [((19 * i + 3) % 29) ** 2
              if (i % 7 not in (0, 3) and i % q != 0) else 0
              for i in range(size)]
    total = sum(counts)
    require(total > 0, "empty word law")
    prob = [value / total for value in counts]
    z, innovations, means = [], [], []
    deficit = length * log(q) - entropy(prob)
    cost = 0.0
    for j in range(length):
        suffix = q ** (length - j - 1)
        layer = [root(x, q * suffix) for x in range(size)]
        z.append(layer)
        given = [[0] * q for _ in range(suffix)]
        for x, count in enumerate(counts):
            given[x % suffix][(x // suffix) % q] += count
        expected = []
        for word, row in enumerate(given):
            mass = sum(row)
            if not mass:
                expected.append(0j)
                continue
            law = [value / mass for value in row]
            drift = sum(
                law[r] * root(r * suffix + word, q * suffix)
                for r in range(q)
            )
            digit_cost = log(q) - entropy(law)
            require(abs(drift) ** 2 <= 4 * digit_cost + 2e-12,
                    (q, length, j, word, "digit drift"))
            expected.append(drift)
            cost += mass / total * digit_cost
        means.append([expected[x % suffix] for x in range(size)])
        innovations.append([v - m for v, m in zip(layer, means[-1])])
    close(cost, deficit, "suffix entropy chain")
    for i, first in enumerate(innovations):
        for second in innovations[:i]:
            close(sum(weight * f * g.conjugate()
                      for weight, f, g in zip(prob, first, second)),
                  0, "orthogonal innovations")
    for modulus in range(1, length + 1):
        groups = [list(range(i, length, modulus)) for i in range(modulus)]
        cap = max(map(len, groups))
        moment = fsum(
            prob[x] * abs(sum(z[j][x] for j in group)) ** 2
            for x in range(size)
            for group in groups
        )
        require(moment <= 2 * length + 8 * cap * deficit + 2e-10,
                (q, length, modulus, moment, deficit))
    return size


def check_windows(bound):
    checked = 0
    for length in range(1, bound + 1):
        for mask in range(1 << length):
            visits = [s for s in range(length) if (mask >> s) & 1]
            # The empty continuation minimizes every shifted count.
            for k in range(length + 1):
                active = [s for s in visits if (mask >> s).bit_count() > k]
                require(len(active) == max(0, len(visits) - k),
                        (length, mask, k, active))
                extension = ((3 * mask + 1) % (1 << length)) << length
                word = mask | extension
                for s in active:
                    window = (word >> s) % (1 << length)
                    require(window.bit_count() > k, ("shift", word, s, k))
                checked += 1
    return checked


def check_branches(p, q):
    shared, coprime = 1, p
    while gcd(coprime, q) > 1:
        factor = gcd(coprime, q)
        shared *= factor
        coprime //= factor
    require(coprime > 1, (p, q, coprime))
    for r in range(p):
        permitted = {s for s in range(p) if (s - r) % coprime == 0}
        require(len(permitted) == shared, ("capacity", p, q, r))
        for j in range(25):
            for s in range(p):
                shifted = (pow(q, j, p) * (s - r)) % p
                require(shifted != 0 or s in permitted, (p, q, r, j, s))

        for weights in ([int(i == r) for i in range(p)],
                        [(i + 3) ** 2 for i in range(p)]):
            law = [w / sum(weights) for w in weights]
            cost = log(p) - entropy(law)
            for listed, cap in ((set(), 1), ({r}, 1), (permitted, shared)):
                error = sum(law[i] for i in range(p) if i not in listed)
                for penalty in (1e-3, 0.5):
                    bound = log(p / cap) - penalty - error * log(p / (cap * penalty))
                    require(cost + 1e-12 >= bound, ("list", p, q, r, cost, bound))
    return coprime, shared


def check_mixtures():
    # lambda with added atomic mass t. Both 0 and the uniform grid
    # of denominator five are invariant under the pair (2, 3).
    for support in (1, 5):
        previous = 1.0
        for n in (4, 8, 16, 24):
            scale = 2 ** (n * n)
            t = Fraction(1, n)
            background = (1 - t) / scale
            special = background + t / support
            require((scale - support) * background + support * special == 1,
                    "mixture mass")
            deficit = float((scale - support) * background) * log(scale * background)
            deficit += float(support * special) * log(scale * special)
            slope = deficit / (float(t) * log(scale))
            require(0 <= 1 - slope < previous, ("slope", n, slope, previous))
            previous = 1 - slope
            fourier = sum(root(j, support) for j in range(support)) / support
            close(fourier, int(support == 1), ("grid average", support))
        print(f"mixture support={support} final normalized deficit={slope:.8f}")


def main():
    for p, b in ((2, 3), (3, 5), (6, 10), (6, 2), (12, 18), (30, 42), (8, 6)):
        q = adjust(p, b)
        coprime, shared = check_branches(p, q)
        for d in range(1, 5):
            for h in range(1, 2 ** d):
                classes(p, q, h, d, 100)
        print(f"p={p} b={b} q={q} coprime={coprime} shared={shared}")
    for p, b in ((2, 4), (9, 3), (36, 216)):
        try:
            adjust(p, b)
        except ValueError:
            continue
        raise AssertionError(("dependent pair", p, b))

    collisions = sum(check_orthogonality(*args)
                     for args in ((2, 3, 1, 2, 320), (6, 2, 1, 1, 160)))
    require(collisions > 0, "test must include repeated residues")
    print(f"residue identities, repeated positions={collisions}")
    words = sum(check_conditional_words(*args)
                for args in ((2, 8), (3, 5), (6, 4)))
    print(f"finite conditional laws, words={words}")
    print(f"sliding windows, mask-threshold pairs={check_windows(11)}")
    check_mixtures()
    print("finite checks passed")


if __name__ == "__main__":
    main()
