"""Residuals on the exceptional quadrics; all Gröbner tests are over F_11."""

from itertools import combinations, combinations_with_replacement, product

import numpy as np
import sympy as S

from incidence import (
    X,
    p,
    components,
    equations,
    families,
    form,
    same_quadric,
    lin,
    mul,
    rows,
    T,
    profile,
)

x, y, z, w = X
F = sum(a**5 for a in X)


def red(f, vars=X):
    return S.Poly(f, *vars, modulus=p)


def ideal(eq, vars):
    return S.groebner(eq, *vars, modulus=p, order="lex")


def empty(eq):
    for i, u in enumerate(X):
        sub = {v: 0 for v in X[:i]}
        sub[u] = 1
        h = [f.subs(sub) for f in eq]
        if i < 3:
            assert list(ideal(h, X[i + 1 :])) == [1]
        else:
            assert any(int(v) % p for v in h)


def singular(Q, R):
    e = [Q, R] + [
        Q.diff(i) * R.diff(j) - Q.diff(j) * R.diff(i) for i, j in combinations(X, 2)
    ]
    empty(e + [x])
    f = [h.subs(x, 1) for h in e]
    vars = (y, z, w)
    # Radical: square-free univariate eliminants for each coordinate.
    for a in vars:
        J = ideal(f, tuple(b for b in vars if a != b) + (a,))
        if list(J) == [1]:
            return 0, e
        h = J.polys[-1].as_expr()
        assert not (h.free_symbols - {a})
        h = red(h, (a,))
        assert h.gcd(h.diff()).degree() == 0
    # Count standard monomials in the last order.
    lead = [g.monoms()[0] for g in J.polys]
    bounds = [min(m[i] for m in lead if m[i] == sum(m)) for i in range(3)]
    count = sum(
        not any(all(a <= b for a, b in zip(m, t)) for m in lead)
        for t in product(*(range(b) for b in bounds))
    )
    return count, e


def quarter(i):
    Q = red(form(i)).as_expr()
    # Known components are conic plane sections or pairs of meeting lines.
    cs = components(Q)
    assert len(cs) + sum(len(c) == 4 for c in cs) == 6
    G = S.prod(equations(c)[0] for c in cs if len(c) == 4)
    lines = [c for c in cs if len(c) == 3]
    while lines:
        a = lines.pop()
        b = next(t for t in lines if rows(t) & rows(a))
        lines.remove(b)
        A, B = equations(a)
        planes = [B] + [A + c * B for c in range(11)]
        (g,) = [
            h
            for h in planes
            if all(int(h.subs(dict(zip(X, v)))) % p == 0 for v in rows(b) if max(v) < p)
        ]
        G *= g
    # F = G*R mod Q. The remainder can be divided by G modulo Q
    # by solving linear equations over F_11.
    assert S.Poly(G, *X).total_degree() == 3
    m = lambda d: [S.prod(v) for v in combinations_with_replacement(X, d)]
    B = m(2)
    forms = [red(G * f) for f in B] + [red(Q * f) for f in m(3)] + [red(F)]
    M = S.Matrix([[f.coeff_monomial(t) for f in forms] for t in m(5)])
    P, J = M.to_DM().convert_to(S.GF(11)).rref()
    P = P.to_Matrix()
    assert len(forms) - 1 not in J
    R = red(sum(P[r, -1] * B[j] for r, j in enumerate(J) if j < len(B))).as_expr()
    assert red(F - G * R).rem(red(Q)).is_zero
    n, e = singular(Q, R)
    assert n == (1 if i in (24, 33) else 0)
    if n:
        assert not profile(cs)
        for c in cs:
            empty(e + equations(c))
            H = S.Matrix([Q, R, *equations(c)]).jacobian(X)
            minors = [
                H.extract(u, v).det()
                for u in combinations(range(4), 3)
                for v in combinations(range(4), 3)
            ]
            empty([Q, R, *equations(c), *minors])
        for c, d in combinations(cs, 2):
            if rows(c) & rows(d):
                empty([Q, R, *equations(c), *equations(d)])
    print(i, "intersection of two quadrics; nodes:", n)


def octic():
    Q = 2 * sum(X) * (x + 2 * y + 2 * z + w) + 18 * sum(a * a for a in X)
    same_quadric(11, Q)
    R = (
        red(F - 5 * pow(108, -1, p) * Q * sum(a**3 for a in X))
        .exquo(red(sum(X)))
        .as_expr()
    )
    n, _ = singular(Q, R)
    assert n == 9
    points = [
        (0,) * i + (1,) + v for i in range(4) for v in product(range(11), repeat=3 - i)
    ]
    vals = [S.lambdify(X, h, "numpy")(*np.asarray(points).T) % p for h in (Q, R)]
    count = int(((vals[0] + vals[1]) == 0).sum())
    assert count == 25
    print(11, "residual octic", n, "nodes;", count, "rational points")


def sextic():
    Q = form(2)
    cs = components(Q)
    assert len(cs) == 4

    def line(c):
        j, a, b = c
        (k, l), (m, n) = families[j]
        h = S.zeros(4, 2)
        h[k, 0] = a
        h[l, 0] = 1
        h[m, 1] = b
        h[n, 1] = 1
        return h

    H = S.hessian(Q, X)
    L, M = map(line, cs[:2])
    assert (H.det() * L.row_join(M).det()) % p
    a, b, t, u = V = S.symbols("a b t u")
    U = S.Matrix([a, b])
    g, h = M.T * H * L * U
    P = [red(f, V).as_expr() for f in t * L * U + u * M * S.Matrix([h, -g])]
    sub = dict(zip(X, P))
    assert red(Q.subs(sub), V).is_zero
    R = red(F.subs(sub), V)
    factors = []
    for c in cs:
        e, f = [red(z.subs(sub), V) for z in equations(c)]
        d = e.gcd(f)
        assert d.total_degree() == 1 and d.as_expr().free_symbols <= {t, u}
        factors.append(d)
        R = R.exquo(d)
    R = R.as_expr()
    J = [S.expand(R).coeff(r, 5) for r in (a, b)]
    assert red(R - a**5 * J[0] - b**5 * J[1], V).is_zero
    JJ = S.Matrix(J + [r.as_expr() for r in factors]).jacobian((t, u))
    assert all(
        int(JJ.extract(pair, (0, 1)).det()) % p for pair in combinations(range(6), 2)
    )
    print(2, "smooth graph, four transverse slices")


def planes():
    # (x-z-w)^2 + y*(x-z-w) + y^2 and the two conjugate planes
    assert red(form(14) - (x - z - w) ** 2 - y * (x - z - w) - y * y).is_zero

    def power(a, n):
        r = 1
        for j in range(n):
            r = mul(r, a)
        return r

    roots = T[power(T, 4) == 10]
    assert len(roots) == 4
    for omega in T[(power(T, 3) == 1) & (T != 1)]:
        n = 0
        for a, b in product(roots, repeat=2):
            c = lin(np.array([1, a, b]), np.array([1, -1, -1]))
            n += int(power(c, 4) == mul(10, power(omega, 2)))
        assert n == 2
    print(14, "two nodes on each plane section")


if __name__ == "__main__":
    planes()
    sextic()
    for i in (13, 24, 32, 33):
        quarter(i)
    octic()
