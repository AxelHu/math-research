"""Finite checks for the grid comparison and common-window estimates.

Only integer and rational arithmetic is used. The maximal test checks
finite invariant arrays. The concentration theorem is an input on paper.
"""

from collections import Counter, deque
from fractions import Fraction as F
from math import gcd


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def radical(m):
    result = 1
    p = 2
    while p * p <= m:
        if m % p == 0:
            result *= p
            while m % p == 0:
                m //= p
        p += 1
    return result * m


def paths(m):
    certificates = {1 % m: (0, 1)}
    queue = deque([1 % m])
    while queue:
        v = queue.popleft()
        steps, value = certificates[v]
        for p in (2, 3):
            w = v * p % m
            if w not in certificates:
                certificates[w] = (steps + 1, value * p)
                queue.append(w)
    return certificates


def dist(a, m):
    residue = a % m
    return min(residue, m - residue)


def kernels():
    table = {}
    cases = 0
    for m in range(1, 351):
        if gcd(m, 6) != 1:
            continue
        r = radical(m)
        group = paths(m)
        f = m * len(paths(r)) // len(group)
        kernel = {v for v in group if (v - 1) % r == 0}
        check(f % r == 0 and m % f == 0, "kernel index")
        check(kernel == {(1 + j) % m for j in range(0, m, f)}, "kernel coset")
        tau = max(group[v][0] for v in kernel)
        check(tau < len(group), "word depth")
        check(all(group[v][1] <= 3**tau for v in kernel), "common envelope")
        for v, (small, _) in table.items():
            if m % v == 0:
                check(f % small == 0 and f <= (m // v)**2 * small, "nested depths")
        for a in range(1, m):
            threshold = 8 if (f * a) % m else 8 * f
            good = sum(threshold * dist(v * a, m) >= m for v in kernel)
            check(2 * good >= len(kernel), "escape proportion")
            cases += 1
        table[m] = (f, tau)
    check(table[125][0] == table[25][0] == 5, "residual denominator example")
    print("kernel moduli", len(table), "nonzero points", cases)


def code(word):
    if word.count(word[0]) == len(word):
        return "0" + word[0], 0
    half = len(word) // 2
    left, a = code(word[:half])
    right, b = code(word[half:])
    return "1" + left + right, a + b + 1


def dyadics(n):
    length = 2
    while length <= n:
        yield length
        length *= 2


def words():
    cases = roots = 0
    for d in range(5, 55):
        if gcd(d, 6) != 1:
            continue
        lower = (2 * d - 1).bit_length()
        n = 1 << (lower - 1).bit_length()
        codes = {}
        nodes = {}
        for residue in range(1, d):
            bits = format((residue << n) // d, "0" + str(n) + "b")
            description, count = code(bits)
            check(count >= 1 and len(description) == 3 * count + 2, "root code")
            codes[residue], nodes[residue] = description, count
            roots += 1
        ordered = sorted(codes.values())
        check(all(not right.startswith(left) for left, right in zip(ordered, ordered[1:])),
              "prefix condition")
        for width in (4 * lower, 4 * lower + 3):
            array = [[pow(2, i, d) * pow(3, j, d) % d for j in range(width)]
                     for i in range(2 * width)]
            group_size = len(paths(d))
            for a in range(1, d):
                if gcd(a, d) != 1:
                    continue
                fibre = Counter(a * v % d for row in array[:width] for v in row)
                size = len(fibre)
                check(size >= min(width, group_size), "number of outputs")
                check(size * max(fibre.values()) <= 4 * width**2, "fiber multiplicity")
                total = sum(nodes[v] * weight for v, weight in fibre.items())
                check(size**(width**2) <= 2**(7 * total), "word cost")
                charge = 0
                for b in dyadics(n):
                    hits = sum(dist(a * v, d) * (1 << b) >= d for row in array for v in row)
                    charge += (n // b) * hits
                check(total <= charge, "shifted dyadic window")
                cases += 1
    print("binary records", roots, "rectangular estimates", cases)


def nearest(x, k):
    return F((k * x + F(1, 2)) // 1, k) % 1


def common_grid():
    cases = 0
    for ell in range(1, 75):
        if gcd(ell, 6) != 1:
            continue
        for k in range(1, ell + 1):
            m = ell // gcd(k, ell)
            width = 4 * (2 * m - 1).bit_length()
            # 2^(-8N) < exp(-5N) since e^5 < 256.
            for a in {0, 1 % ell, ell // 3, ell - 1}:
                for sign in (-1, 1):
                    x = (F(a, ell) + F(sign, ell << (8 * width))) % 1
                    y = nearest(x, ell)
                    z = (k * y) % 1
                    check(m % z.denominator == 0, "residual order")
                    check((nearest(x, k) == y) == (z == 0), "matching grids")
                    delta = (z - k * x) % 1
                    check(12**width * min(delta, 1 - delta) < F(1, 2 << width),
                          "common shifted error")
                    cases += 1
    print("perturbed grid pairs", cases)


def maximal():
    # Weights 3,1,4 on three frequencies, dyadic lengths up to 16.
    tested = 0
    for d in (5, 7, 11, 13, 17, 25, 35, 49, 55, 65):
        values = {}
        for a in range(d):
            values[a] = sum(w * (16 // b)
                            for k, w in ((1, 3), (5, 1), (7, 4))
                            for b in dyadics(16) if dist(a * k, d) * (2 << b) >= d)
        distribution = Counter()
        for a in range(d):
            maximum = F(0)
            for width in range(1, 17):
                weight = sum(values[a * 2**i * 3**j % d]
                             for i in range(2 * width) for j in range(width))
                maximum = max(maximum, F(weight, width**2))
            distribution[maximum] += 1
        count = 0
        for threshold in sorted(distribution, reverse=True):
            count += distribution[threshold]
            check(threshold * count <= 36 * sum(values.values()), "weak maximal bound")
            tested += 1
    print("weighted maximal thresholds", tested)


if __name__ == "__main__":
    kernels()
    words()
    common_grid()
    maximal()
