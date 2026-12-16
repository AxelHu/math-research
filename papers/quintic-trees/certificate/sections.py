"""Section tests over Q and evaluation modulo 11."""

from collections import Counter
from itertools import product

import sympy as S

from lattice import catalog, D, L, families

X = S.symbols("x y z w")
x, y, z, w = X
phi = lambda u, v: u**4 - u**3 * v + u**2 * v**2 - u * v**3 + v**4
A = x**2 * z + y**2 * w
B = x * w**2 + y * z**2
NET3 = [
    B,
    -(w**2) * y - w * x * z + w * y * z + x * z**2 - y * z**2,
    w * x**2 - w * x * y + w * y**2 + x * y * z - y**2 * z,
    A,
]
NET4 = [
    phi(z, w) - w**2 * x**2 + w * x**2 * z - w * x * y * z + w * y**2 * z - y**2 * z**2,
    phi(x, y) - phi(z, w),
]


def net(kind):
    a, b, c, d = (x, y, z, w) if kind == "I" else (x, z, y, w)
    u, v, p, q = a + b, c + d, a * b, c * d
    R = p * v * v - q * u * u
    F = lambda p, u: 5 * p * p - 5 * p * u * u + u**4
    if kind == "I":
        return [phi(u, v), R, p * (u * u - u * v) + q * (u * u - u * v + v * v)]
    return [
        R,
        S.cancel((5 * q * R + (u * u - v * v) * F(q, v)) / v**2),
        F(p, u) - F(q, v),
    ]


def monomials(k):
    # For k=5 discard x^5 using the equation of the surface.
    return [v for v in product(range(k + 1), repeat=4) if sum(v) == k and v[0] < 5]


def vanishing(k, base, conic=False):
    E = monomials(k)
    R = []
    for (j, a, b), m in Counter(base).items():
        assert m == 1 or (m == 2 and a == b == 0)
        (i, h), (l, n) = families[j]
        rows = {}
        for col, ex in enumerate(E):
            u, v, r = ex[i], ex[l], ex[l] + ex[n]
            c = (-1) ** (u + v)
            t = (a * u + b * v) % 5
            # coefficients on 1,zeta,zeta^2,zeta^3
            for a0 in range(4):
                rows.setdefault((r, a0), [0] * len(E))[col] = c * ((a0 == t) - (t == 4))
            if m == 2:
                # Negative of the derivative along T^4 d_i - d_l
                rows.setdefault((r + 4, 4), [0] * len(E))[col] += c * u
                rows.setdefault((r - 1, 4), [0] * len(E))[col] -= c * v
        R.extend(rows.values())
    if conic:
        T = S.groebner([sum(X), sum(x * x for x in X)], *X, domain=S.QQ)
        rem = [S.Poly(T.reduce(S.prod(x**n for x, n in zip(X, v)))[1], *X) for v in E]
        R.extend([[p.coeff_monomial(b) for p in rem] for b in E])
    return S.Matrix(R)


def vec(forms, k):
    return S.Matrix(
        [[S.Poly(F, *X).coeff_monomial(e) for e in monomials(k)] for F in forms]
    )


def check():
    bases = {
        "empty4": [],
        "empty3": [],
        "empty5": [],
        "free": [
            A.subs(dict(zip(X, (x, w, y, z))), simultaneous=True),
            B.subs(dict(zip(X, (x, w, y, z))), simultaneous=True),
        ],
        "I": net("I"),
        "II": net("II"),
        "net3": NET3,
        "net4": NET4,
    }
    for name, k, rem, _ in catalog():
        if name not in bases:
            continue
        M = vanishing(k, rem)
        assert M.cols - M.rank() == len(bases[name]), name
        if bases[name]:
            C = vec(bases[name], k)
            assert (M * C.T).is_zero_matrix and C.rank() == C.rows, name
            # Null-space basis independent even mod 11.
            assert C.to_DM().convert_to(S.GF(11)).rank() == C.rows
        print(name, M.cols, M.rank())
    M = vanishing(3, D(0, 3), conic=True)
    assert M.cols - M.rank() == 1 and (M * vec([B - A], 3).T).is_zero_matrix
    assert (vanishing(3, [L(0)]) * vec([B - A], 3).T).is_zero_matrix
    # The extra line alone does not use up the residual octic: it is
    # different from the compensating line in the cub8 test.
    print("with conic", M.cols, M.rank())


if __name__ == "__main__":
    check()
