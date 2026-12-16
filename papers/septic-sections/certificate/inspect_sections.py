"""Read one entire list of Frobenius survivors on standard input.
Two special quadrics and products of planes are treated in the text."""

from collections import Counter
from itertools import product, combinations_with_replacement
import sys

import numpy as np

from params import classes, cut, exps


def rank7(q):
    v = np.zeros((4, 4), dtype=np.int64)
    for e, x in zip(exps(2), q):
        i, j = (t for t, d in enumerate(e) for _ in range(d))
        v[i, j] += x
        v[j, i] += x
    v %= 19
    r = 0
    for j in range(4):
        for i in range(r, 4):
            if v[i, j]:
                break
        else:
            continue
        v[[i, r]] = v[[r, i]]
        v[r] = v[r] * pow(int(v[r, j]), -1, 19) % 19
        for i in range(r + 1, 4):
            v[i] = (v[i] - v[i, j] * v[r]) % 19
        r += 1
    return r


def septic(q):
    r = rank7(q)
    if r <= 2:
        return f"rank {r}"
    q = [x * pow(q[4], -1, 19) % 19 for x in q]
    assert q == [0, 0, 0, 0, 1, 0, 18, 0, 0, 0]
    return "Segre"


def plane_counts():
    u = [i for i in range(1, 19) if pow(i, 6, 19) == 1]
    assert sorted(i * j % 19 for i in (1, 2, 4) for j in u) == list(range(1, 19))
    values = [
        sum(
            (1 + sum(x * y for x, y in zip(t, r))) % 19 == 0
            for r in product(u, repeat=3)
        )
        for t in combinations_with_replacement([1, 2, 4], 3)
    ]
    assert values == [15, 10, 9, 14, 11, 14, 9, 11, 11, 10]


def sextic(k, q, I, d):
    if k == 2 and q == [0, 0, 1, 0, 1, 5, 0, 1, 10, 5]:
        return "Kummer"
    V = np.asarray(q, dtype=np.int64)
    count = 0
    for i in range(108):
        m = I.count(i)
        for w in range(m + 2):
            if (cut(k, i, w) @ V % 13).any():
                assert w >= m
                break
            if w >= m:
                count += 1
    assert count == d
    return "lines"


if __name__ == "__main__":
    D, d = map(int, sys.argv[1:])
    assert D in (6, 7) and d in ((0, 12, 13) if D == 6 else (12, 13))
    plane_counts()
    catalog = {j: (k, I) for j, d0, g, k, I in classes() if d0 == d}
    if D == 6 and d == 0:
        catalog = {6: (2, [])}
    stats = Counter()
    for line in sys.stdin:
        j, k, *q = map(int, line.split())
        assert any(q) and len(q) == len(exps(k))
        if D == 6:
            assert catalog[j][0] == k and (d == 0) == (k == 2)
            v = sextic(k, q, catalog[j][1], 12 if d == 0 else d)
        else:
            assert j == 7 and k == 2
            v = septic(q)
        stats[k, v] += 1
    print(sorted(stats.items()))
