"""Two low-rank nets.  No irreducibility of the large factors is needed."""

import sympy as S

s, t, z = S.symbols("s t z")
a, b = s * z + t, z
g = lambda v: 5 * v * v - 4
A, B = g(a), g(b)
Z = S.expand((a - 1) * B**2 + (a - b) * A * (A + B))
X = S.expand((b - 1) * A**2 + (b - a) * B * (A + B))
H = s**4 - s**3 + s**2 - s + 1
common = (4 * (s + 1) ** 2 - 5 * t**2) ** 2 * (4 * (s - 1) ** 2 - 5 * t**2) ** 3


def nodir(F, v, p):
    f = S.Poly(F, v, domain=S.ZZ).primitive()[1]
    h = S.Poly(f, v, modulus=p)
    assert not h.is_zero and h.degree() == f.degree()
    assert all(h.eval(i) != 0 for i in range(p))


def disc(F):
    return (
        S.Poly(S.discriminant(F, z), s, t, domain=S.ZZ)
        .exquo(S.Poly(common, s, t, domain=S.ZZ))
        .as_expr()
    )


if __name__ == "__main__":
    D = disc(Z)
    assert S.Poly(Z, z).LC() == S.expand(25 * s * H)
    for e in (1, -1):
        M = e * (X + A**2) - A**2
        assert S.Poly(M, z).LC() == S.expand(e * 25 * H)
        E = disc(M)
        R = S.Poly(S.resultant(E, D, t), s, domain=S.ZZ)
        V = R.exquo(S.Poly((s + e) ** 10 * H ** (5 + 3 * e), s, domain=S.ZZ))
        assert R.degree() == 100 and V.degree() == 70 - 12 * e
        nodir(V.as_expr(), s, 17 if e == 1 else 3)
        nodir(E.subs(s, -e), t, 3)
        nodir(E.subs(s, 0), t, 7)
        print("net", e, "remaining degree", V.degree())
