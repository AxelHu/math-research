#!/usr/bin/env python3
"""Recompute the seven conditional entropies in Section 8 using integer powers.

The coarse observations are tuples. The script uses neither the integer
packing of these tuples nor the directed logarithms of the Lean proof.
"""

from collections import Counter
from itertools import product
from math import gcd, log, prod


def check(condition, case):
    if not condition:
        raise ArithmeticError(case)


def observe(m, sign, x, y):
    c = [a + b for a, b in zip(x, y)]
    if m == 3:
        carry, low = divmod(x[0] - 2*y[0] + 3*x[1] - 6*y[1], 9)
        return (low,), (c[2] + sign*y[0] + carry) % 3
    if m == 4:
        coarse = c[0], x[1] - y[0], y[1], c[2]
        return coarse, (c[3] - y[2] + sign*y[0]) % 3
    carry, digit = divmod(c[4] - y[3], 3)
    coarse = c[0], c[1] - y[0], c[3], digit
    return coarse, (c[2] - y[1] + sign*y[0] + carry) % 3


def samples(m, sign):
    # Check both orders of d and e, including neighbouring positions.
    delays = {3: [(1, 1)], 4: [(1, 2), (2, 1), (3, 7), (7, 3)],
              5: [(2, 2), (4, 4)]}
    for d, e in delays[m]:
        k = d + e
        pos = {3: [0, 1, 2], 4: [0, d, e, k],
               5: [0, d, k, d-1, k-1]}[m]
        check(len(set(pos)) == m and max(pos) == k, pos)
        for p, t in [(1, 0), (-2, 1), (5, -3)]:
            u = sign*p + 3*t if sign else 0
            q = (1 - 3**d)*p + 3**k*u
            yield p, q, pos, 3**k


def mass(hist):
    return prod(size**size for size in hist.values())


def exponents(a, b):
    """Factor a/b over {2,3,5,7} and check there is no residual factor."""
    factors = []
    for prime in [2, 3, 5, 7]:
        power = 0
        while a % prime == 0:
            power += 1
            a //= prime
        while b % prime == 0:
            power -= 1
            b //= prime
        factors.append(power)
    check(a == b == 1, (a, b))
    return tuple(factors)


def certificate(m, sign, expected):
    words = []
    coarse, refined = Counter(), Counter()
    for x in product(range(2), repeat=m):
        for y in product(range(2), repeat=m):
            h, digit = observe(m, sign, x, y)
            words.append((x, y, h, digit))
            coarse[h] += 1
            refined[h, digit] += 1
    # On each class of h, the actual sum and the proposed high digit
    # differ by a constant modulo 3^(k+1) after scaling by p*3^k.
    for p, q, pos, level in samples(m, sign):
        offsets = {}
        for x, y, h, digit in words:
            label = sum(3**j * (p*a + q*b) for j, a, b in zip(pos, x, y))
            offset = (label - p*level*digit) % (3*level)
            check(offsets.setdefault(h, offset) == offset, (p, q, pos, x, y))
    n = len(words)
    check(n == 4**m, n)
    a, b = mass(coarse), mass(refined)
    common = gcd(a, b)
    a //= common
    b //= common
    powers = exponents(a, b)
    check(powers == expected, (m, sign, powers))
    # log_3(a/b)/n > 4859/5000. No floating-point input to this test.
    check(a**5000 > b**5000 * 3**(4859*n), (m, sign, 'gap'))
    display = (log(a) - log(b))/(n*log(3))
    print(m, sign, n, len(coarse), len(refined), *powers,
          f'{display:.12f}', sep='\t')


if __name__ == '__main__':
    print('pairs\tsign\twords\tcoarse\trefined\tv2\tv3\tv5\tv7\tdisplay')
    for case, expected in [
        ((3, 1), (122, 0, -10, 0)),
        ((3, -1), (90, 6, 0, 0)),
        ((4, 1), (612, -108, -20, 0)),
        ((4, -1), (612, -108, -20, 0)),
        ((5, 1), (1912, 48, -160, -14)),
        ((5, -1), (1368, 168, -20, 0)),
        ((5, 0), (1912, 48, -160, -14)),
    ]:
        certificate(*case, expected)
