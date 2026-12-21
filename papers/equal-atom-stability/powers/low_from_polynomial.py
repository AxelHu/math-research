"""Independent exact check of the low coefficients for the power test of #221.

Use the P(v) mass recursion from Section 2 of the published paper.
No shape transport system or cubic forcing formula is used.
Run with python3 -B low_from_polynomial.py and SymPy.
"""

from math import comb

import sympy as sp
from sympy import QQ

if not __debug__:
    raise RuntimeError("Enable assertions.")


def product_coefficient(rows, order, ring):
    """Extract one coefficient of a product of series over a polynomial ring."""
    result = [ring.one] + [ring.zero] * order
    for row in rows:
        result = [
            sum((result[n - j] * row[j] for j in range(n + 1)), ring.zero)
            for n in range(order + 1)
        ]
    return result[order]


def substitute_coefficient(form, rows, order):
    ring = rows[0][0].ring
    result = ring.zero
    for powers, scalar in form.terms():
        factors = [row for row, e in zip(rows, powers) for _ in range(e)]
        result += scalar * product_coefficient(factors, order, ring)
    return result


def mass_polynomials():
    # Shape degree four needs P only through v^5.
    polys, *p = sp.ring("p0,p1,p2,p3,p4,p5", QQ)
    jets = [
        sum((comb(i, j) * entry for i, entry in enumerate(p)), polys.zero)
        for j in range(7)
    ]
    p_at_one, s = jets[:2]
    # log(1+W) where W = lambda P(1+z/lambda) - 1 on P(1)=1.
    w = [polys.zero, polys.zero]
    for k in range(2, 7):
        w.append(
            sum(comb(k - 2, i - 2) * jets[i] * s ** (k - i) for i in range(2, k + 1))
        )

    # Two roots alpha,beta.  Use A_j = alpha^j + beta^j, alpha beta=v.
    v, h = sp.symbols("v h")
    total = 1 + v + h * (1 - v)
    a = [2, total]
    for j in range(2, len(p)):
        a.append(sp.expand(total * a[-1] - v * a[-2]))
    # Coefficients of h^n v^k in P(alpha)P(beta) with n>=2.
    pair = [[polys.zero] * len(p) for _ in p]
    for i in range(len(p)):
        for j in range(i):
            for (k, n), scalar in sp.Poly(v**j * a[i - j], v, h).terms():
                if n >= 2:
                    pair[k][n] += int(scalar) * p[i] * p[j]
    # Coefficients of v^k in lambda P_updated via the exact two-root formula.
    rows = []
    for k, initial in enumerate(p):
        row = [initial, -k * initial]
        for n in range(2, 6):
            row.append(
                sum(
                    comb(n - 2, j - 2) * s ** (n - j) * pair[k][j]
                    for j in range(2, n + 1)
                )
            )
        rows.append(row)

    c = {}
    for j in range(1, 6):
        # Homogenize each log term to degree j using powers of P(1).
        force = polys.zero
        for r in range(1, (j + 1) // 2 + 1):
            force += (
                QQ((-1) ** (r + 1), r)
                * p_at_one ** (r - 1)
                * product_coefficient([w] * r, j + 1, polys)
            )
        for i in range(1, j):
            force += substitute_coefficient(c[i], rows, j + 1 - i)
        # A product with more than one changed factor can have lower degree.
        # Restore homogeneity also for these terms before applying the integral.
        groups = {degree: {} for degree in range(j + 1)}
        for powers, scalar in force.terms():
            groups[sum(powers)][powers] = scalar
        force = sum(
            polys.from_dict(part) * p_at_one ** (j - degree)
            for degree, part in groups.items()
        )
        # P(v)^j F_j(T_v x) replaces p_i by v^i p_i. Integrate dv/v.
        terms = {}
        for powers, scalar in force.terms():
            assert sum(powers) == j
            total_degree = sum(i * e for i, e in enumerate(powers))
            assert total_degree > 0
            terms[powers] = scalar / QQ(total_degree)
        c[j] = polys.from_dict(terms)
    return c


def normalized_rows(c):
    # In these coordinates q includes diffuse mass.  z_i = q * (l,t,f) for i=2,3,4.
    shapes, u, q, ell, t, f = sp.ring("u,q,l,t,f", QQ)
    z = [0, q, q * ell, q * t, q * f]
    e = [shapes.one]
    for n in range(1, 5):
        e.append(
            QQ(1, n) * sum((-1) ** (i + 1) * e[n - i] * z[i] for i in range(1, n + 1))
        )
    # (v+w*u*(1-v))*sum_n e_n (v-1)^n w^n
    p = [[shapes.zero] * 5 for _ in range(6)]
    for n, elem in enumerate(e):
        for i in range(n + 1):
            term = (-1) ** (n - i) * comb(n, i) * elem
            p[i + 1][n] += term
            if n < 4:
                p[i][n + 1] += u * term
                p[i + 1][n + 1] -= u * term
    mass_scale = [2 * shapes.one, q - u] + [shapes.zero] * 3
    c1 = [substitute_coefficient(c[1], p, n) for n in range(5)]
    assert c1[0] == 0 and 2 * c1[1] == q
    answer = []
    for j, depth in ((3, 3), (4, 2), (5, 1)):
        assert substitute_coefficient(c[j], p, 0) == 0
        denom = [
            product_coefficient([mass_scale] * (j - 1) + [c1], n, shapes)
            for n in range(depth + 2)
        ]
        series = []
        for n in range(depth + 1):
            top = substitute_coefficient(c[j], p, n + 1)
            for i in range(n):
                top -= series[i] * denom[n + 1 - i]
            series.append(top.exquo(denom[1]))
        answer.append([coeff.as_expr() for coeff in series])
    return answer


def verify_midpoint(a, b, c):
    u, q, ell, t, f, d, y = sp.symbols("u q l t f d y")
    assert a[0] - sp.Rational(11, 54) == sp.Rational(1, 216)
    assert b[0] == sp.Rational(37, 240) and c[0] == sp.Rational(343, 2880)
    assert sp.diff(a[3], f) == 0
    assert sp.diff(a[2], t) == sp.Rational(5, 72)
    first_rows = sp.Matrix([a[1], b[1], c[1]]).jacobian((u, q, ell))
    (kernel,) = first_rows[:2, :].nullspace()
    assert kernel == sp.Matrix([87, 110, 123]) / 123
    assert first_rows.det() == sp.Rational(91, 1382400)
    print("first determinant", first_rows.det(), "c1 along v", (first_rows * kernel)[2])

    # Compute exact central differences first, without replacing them by derivatives.
    def central(poly):
        plus = {x: x + d * h for x, h in zip((u, q, ell, t), [*kernel, y])}
        right = sp.expand(poly.xreplace(plus))
        return sp.cancel((right - right.subs(d, -d)) / (2 * d))

    (slope,) = sp.solve(central(a[2]), y)
    assert not slope.has(t, d)
    i = sp.cancel(central(b[2]).subs(y, slope))
    shift = sp.cancel(central(a[3]).subs(y, slope))
    j = shift.subs(d, 0)
    assert sp.expand(i * 2952000 + 63825 * ell - 63526 * q - 183745 * u) == 0
    assert (
        sp.expand(
            j * 30996000
            - (
                2840500 * t
                - 2432250 * ell**2
                + 517500 * ell * q
                - 1086750 * ell * u
                - 1687786 * q**2
                + 872205 * q * u
                + 3026625 * u**2
            )
        )
        == 0
    )
    print("slope", sp.factor(slope), "I", sp.factor(i), "J", sp.factor(j))
    print("exact d^2 correction", shift.coeff(d, 2))
    shifted_envelope = shift.subs(t, q * ell + kernel[1] * d**2)
    correction = sp.cancel((shifted_envelope - j.subs(t, q * ell)) / d**2)
    assert correction == -sp.Rational(6372827, 535929696)
    print("after imposing t <= q*l + v_q*d^2", correction)
    # On I=0 write u=A*X and q=X+Y with X,Y>=0, A=299/183745.
    # Then l=X+(63526/63825)Y. Check the coefficients of the entire quadratic.
    x, z = sp.symbols("X Y")
    face = {
        u: sp.Rational(299, 183745) * x,
        q: x + z,
        ell: x + sp.Rational(63526, 63825) * z,
    }
    assert sp.expand(i.xreplace(face)) == 0
    residual = sp.Poly((j.subs(t, q * ell) + q**2 / 60).xreplace(face), x, z)
    assert len(residual.terms()) == 3 and all(r < 0 for r in residual.coeffs())
    print("J(q*l)+q^2/60 on I=0", residual.as_expr())
    determinant = sp.Matrix([a[1], b[1], a[2], a[3]]).jacobian((u, q, ell, t)).det()
    assert sp.expand(determinant + sp.Rational(41, 6400) * sp.Rational(5, 72) * j) == 0
    print("Jacobian ratio to J", sp.cancel(determinant / j))
    # At u=2q the entire positive tail cone gives J>0, for any tail length.
    base = sp.expand(30996000 * j.subs(u, 2 * q))
    lower = 8074874 * q**2
    assert (
        sp.expand(
            base
            - lower
            - 2840500 * t
            - 2432250 * (q**2 - ell**2)
            - 1656000 * q * (q - ell)
        )
        == 0
    )
    print("30996000 J at u=2q", base, "lower bound", lower)
    # A scalar bound sufficient for the midpoint sign, independent of the above face check.
    envelope = (
        -1687786
        - 2432250 * sp.Rational(63526, 63825) ** 2
        + 3358000
        + sp.Rational(872205, 500)
        + sp.Rational(3026625, 500**2)
    )
    assert envelope < -sp.Rational(30996000, 60)


if __name__ == "__main__":
    aa, bb, cc = normalized_rows(mass_polynomials())
    for tag, row in zip("abc", (aa, bb, cc)):
        for i, poly in enumerate(row[1:], 1):
            print(f"{tag}{i}", sp.factor(poly))
    verify_midpoint(aa, bb, cc)
    print("PASS")
