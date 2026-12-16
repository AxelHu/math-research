"""The line lattice and the small systems.  Zero-based labels throughout."""

from itertools import permutations, product

import sympy as S
from sympy.matrices.normalforms import hermite_normal_form

families = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
lines = list(product(range(3), range(5), range(5)))


def entry(i, a, b):
    return 6 * i + (
        0 if a == b == 0 else 1 if a * b == 0 else 1 + b * pow(a, -1, 5) % 5
    )


reps = [next(l for l in lines if entry(*l) == k) for k in range(18)]
triples = []
for a in product(range(5), repeat=3):
    w = (0,) + a
    triples.append(
        [
            (j, (w[y] - w[x]) % 5, (w[v] - w[u]) % 5)
            for j, ((x, y), (u, v)) in enumerate(families)
        ]
    )
planes = {tuple(entry(*l) for l in t) for t in triples}


def meet(v, w):
    if v[0] == w[0]:
        return -3 if v == w else int(v[1] == w[1] or v[2] == w[2])
    return int(any(v in t and w in t for t in triples))


def image(l, perm):
    j, a, b = l
    d = {}
    for (x, y), z in zip(families[j], (a, b)):
        x, y = perm[x], perm[y]
        if x > y:
            x, y, z = y, x, (-z) % 5
        d[x, y] = z
    e = tuple(sorted(d))
    return (families.index(e), *(d[p] for p in e))


def candidates():
    perms = [[entry(*image(l, p)) for l in reps] for p in permutations(range(4))]
    paired = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        (r,) = [a for a in (1, 4) if meet((i, 1, a), (j, 0, 0))]
        (s,) = [a for a in (1, 4) if meet((j, 1, a), (i, 0, 0))]
        paired.append((i, j, r, s))
    M = S.Matrix([[meet(v, w) for v in lines] for w in lines])
    P = S.Matrix([[int(k == entry(*v)) for k in range(18)] for v in lines])
    I = list(M.rref()[1])
    assert len(I) == 37
    R = M[I, :]
    H = hermite_normal_form(R)
    G = H.inv()
    # Only necessity is used: every selected contact vector has integral G-image.
    assert all(v.is_Integer for v in G * R)
    T = R[:, I].inv() * P[I, :]
    check = P - M[:, I] * T
    square = P[I, :].T * T
    integrality = G * P[I, :]
    out = []
    for d in range(8, 12):
        for t in product((1, 2), repeat=3):
            if sum(d - 4 * u for u in t) > d:
                continue
            for v in product(*(range(-t[i], 1 + t[j]) for i, j, r, s in paired)):
                m = [{} for _ in t]
                for a, (i, j, r, s) in zip(v, paired):
                    m[i][r], m[j][s] = t[i] + a, t[j] - a
                rem = [d - u - e[1] - e[4] for u, e in zip(t, m)]
                for z in product(
                    *(
                        [(k, b - k) for k in range(b + 1) if (2 * k - b) % 5 == 0]
                        for b in rem
                    )
                ):
                    raw = [
                        n
                        for u, e, (a, b) in zip(t, m, z)
                        for n in (d - 4 * u, u, e[1], a, b, e[4])
                    ]
                    if max(raw) >= d or any(
                        raw[i] + raw[j] + raw[k] > d for i, j, k in planes
                    ):
                        continue
                    if any([raw[k] for k in p] < raw for p in perms):
                        continue
                    x = S.Matrix(raw)
                    if any(check * x) or not all(v.is_Integer for v in integrality * x):
                        continue
                    g = 1 + (d + (x.T * square * x)[0]) / 2
                    assert g.is_Integer
                    if g >= 0:
                        out.append((d, int(g), raw))
    return sorted(out)


def L(i):
    return (i, 0, 0)


def D(i, r):
    return [(i, a, r * a % 5) for a in range(1, 5)]


def catalog():
    # Each entry is (label, k, lines to SUBTRACT from kH, lines to ADD).
    A = D(0, 3)
    return [
        ("aux-", None, [], []),
        ("aux+", None, [], []),
        ("cub8", 2, A, [L(0), L(2)]),
        ("pair", 2, [L(1), L(2)], []),
        ("conic", 1, [], [L(0), L(1), L(2)]),
        ("aux9", None, [], []),
        ("cub9", 2, A, [L(0), L(1), L(2)]),
        ("line", 2, [L(1)], []),
        ("empty4", 4, A + D(0, 4) + [L(2)] * 2, []),
        ("empty3", 3, A + [L(1)], []),
        ("free", 3, D(2, 3) + [L(2)], []),
        ("II", 4, [L(0), L(2)] + D(1, 1) + D(1, 4), []),
        ("I", 4, [L(0)] * 2 + D(1, 1) + D(2, 1), []),
        ("quadric", 2, [], []),
        ("empty5", 5, [L(0)] * 2 + D(1, 1) + D(2, 1) + D(2, 3), []),
        ("net4", 4, A + D(0, 4) + [L(2)], []),
        ("net3", 3, A, []),
    ]


def lattice():
    rows = candidates()
    cat = catalog()
    assert len(rows) == len(cat)
    for (d, g, x), (label, k, rem, add) in zip(rows, cat):
        if k is None:
            i = 1 if d == 9 else 0
            pair = sum(x[6 * j] for j in range(3) if j != i)
            conic = d - sum(x[::6])
            h = (
                4 * d - 2 * conic - 4 * (x[6 * i + 3] + x[6 * i + 4])
                if label == "aux-"
                else 4 * d - 2 * pair - 4 * (x[6 * i + 2] + x[6 * i + 5])
            )
            assert h < 0
        else:
            assert all(
                x[entry(*v)]
                == k - sum(meet(u, v) for u in rem) + sum(meet(u, v) for u in add)
                for v in lines
            )
        print(d, g, label, *x)
    return rows


if __name__ == "__main__":
    lattice()
