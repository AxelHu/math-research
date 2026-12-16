"""Verify full splitting after subtracting the fixed lines, and the star types."""
from collections import Counter
import numpy as np
from geometry import base, classes, cut, exps, lines, p


def shape(R):
    if max(R.values()) == 1:
        return "simple"
    assert max(R.values()) == 2
    # All lines are in the same family. They meet iff they share a row
    # or a column (and then meet at the corresponding center).
    assert len(set(lines[i][0] for i in R)) == 1
    S = {(lines[i][1], lines[i][2]): r for i, r in R.items()}
    if len({a for a, b in S}) == 1 or len({b for a, b in S}) == 1:
        return "one"
    ((u, v),) = [pair for pair, r in S.items() if r == 2]
    assert all(a == u or b == v for a, b in S)
    assert sum(a == u for a, b in S) >= 4 and sum(b == v for a, b in S) >= 4
    return "two"


catalog = {j: (d, k, I) for j, d, g, k, I in classes()}
counts = Counter()
for row in (base/"survivors.txt").read_text().splitlines():
    j, k, *coeff = map(int, row.split())
    d, k0, I = catalog[j]
    assert k == k0 and len(coeff) == len(exps(k))
    assert all(0 <= c < p for c in coeff) and any(coeff)
    V = np.asarray(coeff, dtype=np.int64)
    R = Counter()
    for i in range(108):
        # Witness enough vanishing; total degree then forces exactness.
        for w in range(I.count(i)+2):
            if (cut(k, i, w) @ V % p).any():
                break
            R[i] += 1
    for i in I:
        assert R[i] > 0
        R[i] -= 1
        if not R[i]:
            del R[i]
    assert sum(R.values()) == d
    counts[shape(R)] += 1
assert counts == {"simple": 267, "one": 3, "two": 15}
print("All special cycles certified:", dict(counts))
