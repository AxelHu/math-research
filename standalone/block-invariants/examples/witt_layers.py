"""Exact finite checks for the Witt layer formulas. No spectra are simulated.

Examples:
  python3 tools/witt_layers.py
  python3 tools/witt_layers.py 2 8 4 3
Use a prime, the maximum K degree, then the truncation exponents.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
import sys


def split(q, p):
    e = 0
    while q % p == 0:
        q //= p
        e += 1
    return e, q


def subsets(indices):
    return (part for d in range(len(indices) + 1) for part in combinations(indices, d))


def supports(q):
    return (tuple(q[i] for i in S) for S in subsets(range(len(q))) if S)


def ray_layers(q, p, limit):
    """Layer h+1 is indexed by h. Uses all nonempty supports."""
    ans = Counter()
    for vec in supports(q):
        r = len(vec)
        parts = [split(v, p) for v in vec]
        for h in range(max(v * (limit // 2 + 1) for v in vec).bit_length()):
            step = p**h
            allowed = [range(1, v * (limit // 2 + 1) // step + 1) for v in vec]
            if any(not a for a in allowed):
                break
            for z in product(*allowed):
                pivot = next((i for i, w in enumerate(z) if w % p), None)
                if pivot is None:
                    continue
                if any(e <= h and w % b == 0 for w, (e, b) in zip(z, parts)):
                    continue
                m = [w * step for w in z]
                base = sum((w - 1) // v for w, v in zip(m, vec))
                if 2 * base >= limit:
                    continue
                indices = [i for i in range(r) if i != pivot]
                for chosen in subsets(indices):
                    d = r - len(chosen) + 2 * base + 2 * sum(m[i] % vec[i] == 0 for i in chosen)
                    for n in range(d, limit + 1, 2):
                        ans[h, n] += 1
    return ans


def mul(a, b, limit):
    c = [0] * (limit + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[: limit + 1 - i]):
            c[i + j] += x * y
    return c


def generating(q, p, limit):
    """Factorized computation with no subset or ray enumeration."""
    ans = Counter()
    for h in range(max(x * (limit // 2 + 1) for x in q).bit_length()):
        terms = []
        for include in (1, p):
            row = [1] + [0] * limit
            for v in q:
                e, b = split(v, p)
                factor = [1] + [0] * limit
                a = p**h * include
                for i in range(1, (limit // 2 + 1) * v // a + 1):
                    if h >= e and i * include % b == 0:
                        continue
                    d = 2 * ((a * i - 1) // v) + (a * i % v == 0)
                    for j in (d, d + 1):
                        if j <= limit:
                            factor[j] += 1
                row = mul(row, factor, limit)
            terms.append(row)
        # Divide the difference by (1+x)(1-x^2), multiply by x.
        for n in range(1, limit + 1):
            ans[h, n] = (
                terms[0][n - 1]
                - terms[1][n - 1]
                - ans[h, n - 1]
                + ans[h, n - 2]
                + ans[h, n - 3]
            )
            assert ans[h, n] >= ans[h + 1, n] >= 0
    for (h, n), x in ans.items():
        assert x >= ans[h + 1, n]
    return +ans


def check_units(q, p, ans):
    # Frobenius on 1+radical has image 1+span of pth powers of monomials.
    def box(a):
        return prod((v + a - 1) // a for v in q)

    for h in range(max(q).bit_length() + 1):
        assert ans[h, 1] == box(p**h) - box(p ** (h + 1))


def cyclic(q, p, limit):
    # W_(mq)/V_q W_m, split on p-typical coordinates.
    e, b = split(q, p)
    ans = Counter()
    for m in range(1, (limit + 1) // 2 + 1):
        for c in range(1, m * q + 1):
            if c % p == 0:
                continue
            h = 0
            while c * p**h <= m * q and (c % b != 0 or h < e):
                ans[h, 2 * m - 1] += 1
                h += 1
    return ans


def tame(q, p, limit):
    # Big Witt truncation sets on every support, tensored by exterior powers.
    ans = Counter()
    assert all(v % p for v in q)
    for vec in supports(q):
        ranges = [range(1, v * (limit // 2 + 1) + 1) for v in vec]
        r = len(vec)
        for z in product(*ranges):
            if any(w % v == 0 for w, v in zip(z, vec)) or all(w % p == 0 for w in z):
                continue
            for h in range((max(vec) * (limit // 2 + 1)).bit_length()):
                d = 2 * sum((w * p**h - 1) // v for w, v in zip(z, vec)) + 1
                if d > limit:
                    break
                for i in range(r):
                    for n in range(d + i, limit + 1, 2):
                        ans[h, n] += comb(r - 1, i)
    return ans


def group_ring(q, p, limit):
    ans = Counter()
    assert all(split(v, p)[1] == 1 for v in q)
    h = 0
    while r := sum(v > 1 for v in q):
        factor = prod(q)
        q = tuple(v // p for v in q if v > 1)
        factor -= prod(q)
        for n in range(1, limit + 1):
            for j in range(1, (n + 3) // 2):
                i = n - (2 * j - 1)
                dim = (i == 0) if r == 1 else comb(i + r - 2, r - 2)
                ans[h, n] += j * factor * dim
        h += 1
    return +ans


def check_character(p, degree, coordinates, limit=7):
    """Check one prime-order character in Z[y]/(1+y+...+y^(d-1)).
    A coordinate (e,c) denotes order p^e with eigenvalue y^c.
    """
    assert degree != p and all(degree % i for i in range(2, degree))
    assert sorted((e, p * c % degree) for e, c in coordinates) == sorted(coordinates)
    layers = Counter()
    for S in subsets(range(len(coordinates))):
        if not S:
            continue
        q = [p ** coordinates[i][0] for i in S]
        for h in range(min(coordinates[i][0] for i in S)):
            step = p**h
            for z in product(*(range(1, (limit // 2 + 1) * v // step + 1) for v in q)):
                pivot = next((i for i, w in enumerate(z) if w % p), None)
                if pivot is None:
                    continue
                weight = sum(w * coordinates[i][1] for w, i in zip(z, S)) % degree
                d = 1 + 2 * sum((w * step - 1) // v for w, v in zip(z, q))
                if d > limit:
                    continue
                for i in range(len(z)):
                    if i == pivot:
                        continue
                    d += int(z[i] * step % q[i] == 0)
                for i in range(len(z)):
                    for n in range(d + i, limit + 1, 2):
                        layers[h, n, weight] += comb(len(z) - 1, i)
    for h in range(max(e for e, c in coordinates)):
        f0 = prod(p ** (e - h) for e, c in coordinates if e > h and not c)
        f1 = prod(p ** (e - h - 1) for e, c in coordinates if e > h and not c)
        # Homology series, one exterior and one divided power factor.
        series = Counter({(0, 0): 1})
        for e, c in coordinates:
            if e <= h:
                continue
            temp = Counter()
            for (n, w), v in series.items():
                for r in range(limit - n):
                    temp[n + r, (w + ((r + 1) // 2) * c) % degree] += v
            series = temp
        for n in range(1, limit + 1):
            diff = []
            for w in range(degree):
                a = (
                    layers[h, n, w]
                    + layers[h, n - 1, w]
                    - layers[h, n - 2, w]
                    - layers[h, n - 3, w]
                )
                diff.append(a - (f0 - f1) * series[n - 1, w])
            assert len(set(diff)) == 1, (p, degree, coordinates, h, n, diff)


def display(q, p, limit):
    layers = generating(q, p, limit)
    depth = max((h for h, n in layers), default=0)
    print(f"p={p}, exponents {q}, degrees 1 through {limit}")
    for h in range(depth + 1):
        vals = [layers[h, n] - layers[h + 1, n] for n in range(1, limit + 1)]
        if any(vals):
            print(f"  exact W_{h + 1} multiplicities", vals)


def check():
    checks = Counter()
    for p in (2, 3, 5, 7):
        for q in range(2, 24):
            assert generating((q,), p, 20) == cyclic(q, p, 20)
            checks["one variable"] += 1
        for r in (2, 3):
            for vec in combinations_with_replacement(range(2, 7 if r == 2 else 5), r):
                limit = 7
                ans = generating(vec, p, limit)
                check_units(vec, p, ans)
                checks["units"] += 1
                rays = ray_layers(vec, p, limit)
                assert rays == ans, (vec, p, rays - ans, ans - rays)
                checks["ray vs product"] += 1
                if all(v % p for v in vec):
                    assert tame(vec, p, limit) == ans
                    checks["tame"] += 1
        for r in range(1, 6):
            for exponents in combinations_with_replacement(range(1, 5), r):
                vec = tuple(p**e for e in exponents)
                assert generating(vec, p, 12) == group_ring(vec, p, 12)
                checks["abelian group"] += 1
    for p, d, coords in (
        (2, 3, [(2, 1), (2, 2)]),
        (2, 3, [(1, 1), (1, 2), (2, 0)]),
        (2, 3, [(2, 1), (2, 2), (1, 0)]),
        (2, 7, [(1, 1), (1, 2), (1, 4)]),
        (3, 2, [(2, 1), (1, 0)]),
        (3, 2, [(1, 1), (2, 1), (1, 0)]),
        (5, 3, [(1, 1), (1, 2), (1, 0)]),
        (7, 3, [(2, 2), (1, 0)]),
    ):
        check_character(p, d, coords)
        checks["automorphism"] += 1
    for name, count in sorted(checks.items()):
        print(name, count, "passed")
    for p, q in ((2, (4, 2)), (2, (4, 3)), (2, (4, 8, 2)), (3, (6, 9)), (3, (9, 9, 3))):
        display(q, p, 10)


if __name__ == "__main__":
    if not sys.argv[1:]:
        check()
    else:
        p, limit, *q = map(int, sys.argv[1:])
        if p < 2 or limit < 1 or not q or min(q) < 1 or any(p % d == 0 for d in range(2, p)):
            raise ValueError("expected a prime, a positive degree and positive truncations")
        display(tuple(q), p, limit)
