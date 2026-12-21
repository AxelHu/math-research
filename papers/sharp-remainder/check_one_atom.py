"""Exact algebra for the one-atom expansion and its conditional range."""
import sympy as sp


def equal(left, right):
    residue = sp.cancel(left - right)
    if residue:
        raise AssertionError(sp.factor(residue))


def check_expansion():
    r, y, p, q, z, x = sp.symbols("r y p q z x")
    c = 1 - r
    f = sp.factor
    C = f(1 / (1 - c**2))
    Cp = C.diff(r)
    D = f((1 + c*C - 2*r*c**2*Cp) / (1 - c**3))
    E = f((1 - 3*c*C) / (1 - c**3))
    F = f((1 + (-2*r*c + 2*c**2)*Cp + 2*r**2*c**2*Cp.diff(r)
           + 2*c**2*D - 2*r*c**3*D.diff(r)) / (1 - c**4))
    G = f((2 - 2*C + 6*r*c*Cp - 3*c**2*D + c**2*E
           - 2*r*c**3*E.diff(r)) / (1 - c**4))
    I = f((-sp.Rational(1, 2) + C - 2*c**2*(Cp+D)) / (1 - c**4))
    J = f((1 + 2*C - 4*c**2*E) / (1 - c**4))
    A = f(2*D - 2*C/r + 1/(3*r))
    B = f(2*E + 2*C/r - 2/(3*r))
    U = f(2*r*F - 2*D)
    V = f(2*r*G + 2*D - 2*E)
    W = f(2*r*J - 2*C/r + 2/(3*r))
    Z = f(2*r*I - 1/(6*r))
    d, m, n = 2-r, r**2-3*r+3, r**2-2*r+2
    equal(A, r*(r**2-7*r+7)/(3*d**2*m))
    equal(B, 2*(r**2-5*r+9)/(3*d*m))
    polynomials = (
        (W*3*d**2*m*n/2, r**5-9*r**4+35*r**3-70*r**2+56*r-6),
        (Z*6*d**3*m*n, r**6-11*r**5+47*r**4-80*r**3+52*r**2-16*r+12),
    )
    for value, poly in polynomials:
        equal(value, poly)
        transformed = poly.subs(r, (sp.Rational(1, 2)+x)/(1+x))
        coefficients = sp.Poly(sp.cancel(transformed*(1+x)**sp.degree(poly, r)), x)
        assert all(a > 0 for a in coefficients.all_coeffs())
        print("positive coefficients:", coefficients.all_coeffs())
    at_one = [a.subs(r, 1) for a in (A, B, U, V, W, Z)]
    assert at_one == [sp.Rational(v, 6) for v in (2, 20, 0, 0, 28, 5)]
    # Coefficients of D_1 in S/e, 2rA/e and B/(rA).
    s = [C, r*(D+E*p), r**2*(F+G*p+I*z+J*q)]
    a = [1, 1-p, 1-2*p+q]
    w = [sp.Rational(1, 2), (2*p-1)/3, 2*(p**2-q)/3+z/6]
    chi = [1/(4-2*r), A+B*p, U+V*p+B*p**2+W*q+Z*z]
    obs = [r**2*chi[i]+r*w[i]+int(i == 0) for i in range(3)]
    for i in range(3):
        equal(2*r*s[i], sum(obs[l]*a[i-l] for l in range(i+1)))
    print("single-boundary scalar identities verified")


def choose(k, i):
    return sp.ff(k, i) / sp.factorial(i)


def check_triple():
    t, k, p = sp.symbols("t k p")
    y = t/k
    xi = (k+2)/(3*k)
    z = (k+1)*t**2*(1-xi*t)/(2*k*(t-p))
    product = z-t*(1-t)-choose(k, 2)*y**2
    elementary_three = t*product + choose(k, 2)*y**2*(1-t) + choose(k, 3)*y**3
    fourth = choose(k, 2)*y**2*product + choose(k, 3)*y**3*(1-t) + choose(k, 4)*y**4
    equal(elementary_three, p*z)
    equal(z.diff(t)*(t-p), y*(1-t)-y**2-product)
    tangent = (k-1)*y*(p-t/2)
    equal(fourth.diff(t), tangent*z.diff(t))
    scalar = (k**2-1)*t**3*(1-3*xi*t/4)/(6*k**2*z**2)
    equal((fourth/z-tangent)/z, scalar)
    equal(scalar.diff(t)/scalar, 2/(t-p)-1/t+2*xi/(1-xi*t)-3*xi/(4-3*xi*t))
    print("three-size exclusion verified")


def check_branch():
    p, w, k = sp.symbols("p w k")
    x = w/(k+1)
    b = 1-k*x
    z_raw = choose(k, 2)*x**2 + k*b*x
    p_raw = sp.cancel((choose(k, 3)*x**3+choose(k, 2)*x**2*b)/z_raw)
    q_raw = sp.cancel((choose(k, 4)*x**4+choose(k, 3)*x**3*b)/z_raw)
    equal(p_raw, (k-1)*w*(3-2*w)/(3*(k+1)*(2-w)))
    z = w*(2-w)/4 + 3*p*(2-w)**2/(4*(3-2*w))
    q = p*(4-3*w)*(9*p*(2-w)-w*(3-2*w))/(8*(3-2*w)**2)
    equal(z.subs(p, p_raw), z_raw)
    equal(q.subs(p, p_raw), q_raw)
    den = (3-2*w)**2 - 3*p*(2-w)
    equal(z.diff(w), (1-w)*den/(2*(3-2*w)**2))
    ratio = 3*p*((2-w)*(3-2*w)-3*p)/(2*(3-2*w)*den)
    equal(-q.diff(w)/z.diff(w), ratio)
    print("one-large-atom branch verified")


if __name__ == "__main__":
    check_expansion()
    check_triple()
    check_branch()
