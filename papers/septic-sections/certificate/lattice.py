"""Recompute all contact classes and check every displayed presentation."""

from collections import Counter
from math import isqrt
import runpy
import subprocess
import sys
import sympy as sp
import numpy as np
from params import base, motions, image, lines, classes

if len(sys.argv) != 2:
    raise SystemExit("usage: python3 lattice.py /path/to/enumerate")
# Run the earlier certificate (including its checks of the basis and LDL).
dct = runpy.run_path(str(base.parents[1] / "sextic-contacts/certificate/check.py"))
assert dct["lines"] == lines
R, M, W = (dct[key] for key in ("R", "M", "W"))
U, weights, den = (dct[key] for key in ("upper", "weights", "den"))
m0 = [int(t) % 6 for t in dct["m0"]]
perms = dct["rational"]
assert all(sorted(p) == list(range(50)) for p in perms)

# Arithmetic range for enumerate.cpp, via the triangular recursion itself.
bound = 2022 * den  # 6*13^2 + 72*14
assert 0 < bound < 2**120 and all(0 < w < 2**120 for w in weights)
u = [0] * 25
for i in reversed(range(25)):
    a = U[i][i]
    b = sum(abs(U[i][j]) * u[j] for j in range(i + 1, 25))
    h = isqrt(bound // weights[i])
    assert 0 < a <= 3100 and h <= 90000 and b < 4_000_000
    u[i] = (h + b) // a
assert max(u) < 12000 and max(map(abs, R)) <= 4
assert max(map(abs, dct["U"])) <= 3100


def enumerate_all():
    data = [[den], weights, *U, *R.tolist(), m0, *perms]
    text = "\n".join(" ".join(map(str, row)) for row in data) + "\n"
    proc = subprocess.run(
        [sys.argv[1]], input=text, text=True, check=True, stdout=subprocess.PIPE
    )
    for row in proc.stdout.splitlines():
        d, g, *x = map(int, row.split())
        assert len(x) == 50 and 12 <= d <= 13 and 0 <= g <= 28
        assert all(0 <= t < d for t in x)
        yield d, g, np.asarray(x, dtype=np.int64)


def canonical(t):
    """Lexicographic minimum of rows."""
    L = np.arange(len(t))
    for h in range(t.shape[1]):
        a = t[L, h]
        L = L[a == a.min()]
        if len(L) == 1:
            break
    return tuple(t[L[0]])


I = np.asarray(dct["ids"])
P = np.asarray([[image(v, perm, sh) for v in lines] for perm, sh in motions()])
assert P.shape == (5184, 108)
assert (np.sort(P, axis=1) == np.arange(108)).all() and len(set(map(tuple, P))) == 5184
motions50 = I[P]
scale = sp.ilcm(*(w.q for w in W))
assert scale < 10000 and max(map(abs, W)) < 100
J = np.asarray((scale * W).tolist(), dtype=np.int64)
tests = [
    (3 if name in "CD" else 2, indices)
    for name, (form, indices) in dct["cases"].items()
    if name != "H"
]


def check(d, x, t):
    # Intersect against known effective curves of degree 6 and 7, then all
    # translates of the candidate itself unless they have identical contacts.
    if any(t[:, rows].sum(axis=1).max() > h * d for h, rows in tests):
        return False
    bad = t @ (J @ x) < 0
    return not (bad.any() and (t[bad] != x[I]).any())


initial, retained = Counter(), Counter()
needed = set()
for d, g, x in enumerate_all():
    initial[d] += 1
    t = x[motions50]
    if check(d, x, t):
        retained[d] += 1
        needed.add((d, g, canonical(t)))

supplied, labels = set(), set()
M = np.asarray(M.tolist(), dtype=np.int64)
for j, d, g, k, lines0 in classes():
    assert j not in labels
    labels.add(j)
    contacts = k - M[:, lines0].sum(axis=1)
    assert (contacts >= 0).all() and (contacts < d).all()
    assert 2 * (g - 1) == 2 * d + k * d - contacts[lines0].sum()
    supplied.add((d, g, canonical(contacts[P])))
assert supplied == needed and len(labels) == len(supplied)
for c in (initial, retained, Counter(row[0] for row in needed)):
    print([c[i] for i in range(12, 14)])
print("All sextic presentations certified.")
