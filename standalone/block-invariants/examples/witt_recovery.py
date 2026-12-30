"""Recover the finite coefficient field and the unordered tuple of truncations.

The input to recover() is the prime detected by K_1 and the numbers of
elementary divisors reaching each p-power in each degree. Index both
by (zero-based layer, positive degree). All logarithms are integral.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, prod

from witt_layers import generating


def exponent(n, p):
    assert n > 0
    e = 0
    while n > 1:
        n, r = divmod(n, p)
        assert not r
        e += 1
    return e


def step(total, p):
    s = 0
    while p**s < total + 1:
        s += 1
    return s, p**s


def sample(q, P, d):
    """Odd observation for known non-powers, all weights combined."""
    slots = ([0] + [z for z in range(1, v + 1) if P * z % v] for v in q)
    value = 0
    for z in product(*slots):
        r = sum(a != 0 for a in z)
        cost = sum(a * P // v for a, v in zip(z, q))
        if r > 0 and cost <= d:
            value += sum(comb(r - 1, i) for i in range(0, min(r, 2 * (d - cost) + 1), 2))
    return value


def recover(p, layers):
    top = max(h for h, n in layers)

    def log_image(s, n):
        return sum(layers[h, n] for h in range(s, top + 1))

    total = log_image(0, 1)
    assert total > 0
    s, P = step(total, p)
    onset = next((a for a in range(P // 2 + 1) if log_image(s, 2 * a + 1)), None)
    if onset is not None:
        first = log_image(s, 2 * onset + 1)
        second = log_image(s, 4 * onset + 2)
        m = 1 + second * 2 // first
        f = first // m
    else:
        rank = 1 + layers[0, 2] // layers[0, 1]
        f = layers[0, 1] * p**rank // (p**rank - 1) - total
    assert f > 0 and total % f == 0
    Q = 1 + total // f
    result = []
    for v in range(Q, 1, -1):
        if Q % v or P % v == 0:
            continue
        a = P // v
        count = log_image(s, 2 * a + 1) // f - sample(result, P, a)
        assert count >= 0
        result.extend([v] * count)

    def level(j):
        u = 1 + log_image(j, 1) // f
        known = prod((v - 1) // p**j + 1 for v in result)
        assert u % known == 0
        return exponent(u // known, p)

    heights = [level(j) for j in range(s + 2)]
    for j in range(1, s + 1):
        amount = heights[j - 1] - 2 * heights[j] + heights[j + 1]
        assert amount >= 0
        result.extend([p**j] * amount)
    assert prod(result) == Q
    return f, tuple(sorted(result))


def check():
    checks = Counter()
    cases = [
        (2, 2, (4, 4, 3)),
        (2, 1, (2, 3, 3)),
        (5, 2, (2, 2, 2)),
        (3, 2, (2, 6)),
        (2, 2, (2, 2, 2, 2)),
        (3, 1, (3, 3, 3)),
        (2, 3, (4, 2, 4)),
    ]
    for p in (2, 3, 5):
        for f in (1, 2, 3):
            for r in (1, 2, 3):
                for q in combinations_with_replacement(range(2, 9), r):
                    if step(f * (prod(q) - 1), p)[1] <= 64:
                        cases.append((p, f, q))
    for p, f, q in sorted(set(cases)):
        s, P = step(f * (prod(q) - 1), p)
        ans = generating(q, p, 2 * P + 2)
        layers = Counter({key: f * n for key, n in ans.items()})
        observed = recover(p, layers)
        assert observed == (f, tuple(sorted(q))), (p, f, q, observed)
        checks["pure" if all(P % v == 0 for v in q) else "other"] += 1
    print("Recovery with unknown residue field degree")
    for kind, count in sorted(checks.items()):
        print(kind, count, "passed")
    print("Total", sum(checks.values()))


if __name__ == "__main__":
    check()
