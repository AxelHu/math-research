"""Line convention, geometric motions and line jets on the split sextic."""
from collections import Counter
from functools import cache
from itertools import product, permutations
from math import comb
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("assertions required")

base = Path(__file__).resolve().parent
p, zeta = 13, 2
assert pow(zeta, 12, p) == 1 and min(pow(zeta, 6, p), pow(zeta, 4, p)) != 1
pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
lines = [(f, a, b) for f in range(3) for a in range(int(f == 0), 12, 2)
         for b in range(int(f == 0), 12, 2)]
sign = [1, 1, -1, -1]
index = {v: i for i, v in enumerate(lines)}


def classes():
    for row in (base/"classes.txt").read_text().splitlines():
        j, d, g, k, *I = map(int, row.split())
        assert 8 <= d <= 11 and 2 <= k <= 6 and len(I) == 6*k-d
        assert all(0 <= i < 108 for i in I) and max(Counter(I).values()) <= 2
        yield j, d, g, k, I


def image(line, perm, shift):
    # The new coordinate perm[i] is zeta^(-shift[i]) times the old i.
    f, a, b = line
    table = {}
    for (i, j), h in zip(pairs[f], (a, b)):
        h += shift[j] - shift[i]
        i, j = perm[i], perm[j]
        table[min(i, j), max(i, j)] = (h if i < j else -h) % 12
    new = tuple(sorted(table))
    return index[(pairs.index(new), *(table[t] for t in new))]


def motions():
    s = (0, 0, 1, 1)
    for perm in permutations(range(4)):
        for sh in product(range(0, 12, 2), repeat=3):
            shift = tuple(a+s[perm[i]]-s[i] for i, a in enumerate((0,)+sh))
            yield perm, shift


@cache
def exps(k):
    return [e for e in product(range(k+1), repeat=4) if sum(e) == k and e[0] < 6]


@cache
def cut(k, line, w):
    """Coefficient vector in T of the w-th Taylor coefficient in h."""
    assert 0 <= w < p-1
    f, a, b = lines[line]
    (i, j), (l, m) = pairs[f]
    R = np.zeros((k+6*w+1, len(exps(k))), dtype=np.int64)
    for col, e in enumerate(exps(k)):
        c = pow(zeta, a*e[i]+b*e[l], p)
        for t in range(w+1):
            u = sum((-1)**(t-r)*comb(t, r)*comb(e[i]+6*r, w) for r in range(t+1))
            R[e[i]+e[j]+6*t, col] = c*u % p
            c = c*(-sign[j]*sign[m])*(e[l]-6*t)*pow(6*(t+1), -1, p) % p
    return R


def basis(k, I):
    V = np.eye(len(exps(k)), dtype=np.int64)
    for line, m in Counter(I).items():
        for w in range(m):
            for row in cut(k, line, w):
                v = row @ V % p
                if not v.any():
                    continue
                i = np.argmax(v != 0)
                V = (V - V[:, i, None] @ (v*pow(int(v[i]), -1, p))[None, :]) % p
                V = np.delete(V, i, 1)
                if V.shape[1] == 0:
                    return V
    return V
