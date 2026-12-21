"""Reconstruct the one-atom jet in power sums, independently of the elementary recurrence."""

from math import comb, factorial
import sympy as sp


def equal(left, right):
    difference = sp.cancel(left - right)
    if difference != 0:
        raise ArithmeticError(sp.factor(difference))


def normalized_series():
    b, r, s2, s3, s4 = sp.symbols("b r s2 s3 s4")
    moment = {1: sp.S.One, 2: s2, 3: s3, 4: s4}
    c = 1 - r
    # The diffuse part enters the linear power sum only. The new atomic
    # power sums follow directly from beta -> c beta + beta^2.
    advanced = {}
    for k in range(1, 5):
        advanced[k] = sum(
            comb(k, j) * c ** (k - j) * b ** (k + j) * moment[k + j]
            for j in range(min(k, 4 - k) + 1)
        )
    delta_r = sp.expand((r - b) * (1 - b) + advanced[1] - r)
    # Expand log(1-b) + b/(1-b) and the higher power sums in the log.
    log_coeff = {}
    for n in range(2, 5):
        log_coeff[n] = sp.Rational(n - 1, n) + sum(
            sp.Rational((-1) ** (k + 1) * comb(n - 1, k - 1), k) * moment[k]
            for k in range(2, n + 1)
        )

    # Solve for each homogeneous component in the raw power-sum basis.
    # Every homogeneous term of order n receives c^n of itself next step.
    jets = {}
    for n in range(2, 5):
        rhs = log_coeff[n]
        for degree in range(2, n):
            for (i, j, k), coefficient in jets[degree].terms():
                power = degree - 2 * i - 3 * j - 4 * k
                homogeneous = (advanced[1] ** power * advanced[2] ** i *
                               advanced[3] ** j * advanced[4] ** k)
                for order in range(n - degree + 1):
                    weight = sp.expand(homogeneous * delta_r ** order).coeff(b, n)
                    rhs += sp.diff(coefficient, r, order) * weight / factorial(order)
        jets[n] = sp.Poly(rhs / (1 - c ** n), s2, s3, s4, domain=sp.QQ.frac_field(r))

    p, q, z = sp.symbols("p q z")
    inverse = {
        s2: 1 - 2*z,
        s3: 1 - 3*z + 3*p*z,
        s4: 1 - 4*z + 2*z**2 + 4*p*z - 4*q*z,
    }
    basis = sp.QQ.frac_field(r)
    projected = {}
    for n, jet in jets.items():
        poly = sp.Poly(jet.as_expr().subs(inverse), p, q, z, domain=basis)
        projected[n] = poly.exquo(sp.Poly(z, p, q, z, domain=basis))
    # Return to the seven coefficients after the independent computation.
    C = projected[2].coeff_monomial(1)
    D = projected[3].coeff_monomial(1)
    E = projected[3].coeff_monomial(p)
    F, G, I, J = [projected[4].coeff_monomial(m) for m in (1, p, z, q)]
    equal((1 - c**2)*C, 1)
    equal((1 - c**3)*D, 1 + c*C - 2*r*c**2*C.diff(r))
    equal((1 - c**3)*E, 1 - 3*c*C)
    equal((1 - c**4)*F, 1 + (-2*r*c + 2*c**2)*C.diff(r)
          + 2*r**2*c**2*C.diff(r, 2) + 2*c**2*D - 2*r*c**3*D.diff(r))
    equal((1 - c**4)*G, 2 - 2*C + 6*r*c*C.diff(r) - 3*c**2*D
          + c**2*E - 2*r*c**3*E.diff(r))
    equal((1 - c**4)*I, -sp.Rational(1, 2) + C - 2*c**2*(C.diff(r) + D))
    equal((1 - c**4)*J, 1 + 2*C - 4*c**2*E)
    print("Raw power sums yield all seven elementary coefficient recurrences.")

    # Independent direct division of S - A - B by r^2 A in b = r j.
    elementary = {2: z, 3: p*z, 4: q*z}
    a = {}
    residual = {}
    for n in range(2, 5):
        a[n] = sum(
            (-1)**k * elementary[k] * comb(n - 2, k - 2)
            for k in range(2, n + 1)
        ) / (2*r**(n - 1))
        correction = ((z / 3 if n == 2 else 0) +
                      (2*a.get(n-1, 0) - r*a[n] + (2*a[2]**2 if n == 4 else 0)) / 6)
        rhs = projected[n].as_expr()*z - a[n] - correction
        for lower in range(2, n):
            rhs -= r**2 * residual[lower] * a[n-lower+2]
        residual[n] = sp.cancel(rhs/(r**2*a[2]))
    chi = {n: sp.Poly(r**(n-2)*v, p, q, z, domain=basis) for n, v in residual.items()}
    A0, B0 = [chi[3].coeff_monomial(m) for m in (1, p)]
    U, V, W, Z = [chi[4].coeff_monomial(m) for m in (1, p, q, z)]
    equal(chi[2].as_expr(), 1/(4-2*r))
    equal(chi[3].as_expr(), A0+B0*p)
    equal(chi[4].as_expr(), U+V*p+B0*p**2+W*q+Z*z)
    expected = (2*D - 2*C/r + 1/(3*r), 2*E + 2*C/r - 2/(3*r),
                2*r*F - 2*D, 2*r*G + 2*D - 2*E,
                2*r*J - 2*C/r + 2/(3*r), 2*r*I - 1/(6*r))
    for computed, original in zip((A0, B0, U, V, W, Z), expected):
        equal(computed, original)
    for name, value in zip(("A0", "B0", "U", "V", "W", "Z"), (A0, B0, U, V, W, Z)):
        print(name, sp.factor(value))
    for mass, target in [(sp.Rational(1,2), sp.Rational(205,1068)), (1, sp.Rational(5,28))]:
        value = (Z/W).subs(r, mass)
        equal(value, target)
        print("r =", mass, "Z/W =", value)


def stationarity():
    x, y, a, kappa, p, v = sp.symbols("x y a kappa p v")
    def g(t):
        return t**2*(a-t)
    gx, gy = g(x).diff(x), g(y).diff(y)
    def derivative(expr):
        # Tangent (gy, -gx) to the g-level, normalized by d(x^2+y^2).
        return sp.cancel((gy*expr.diff(x) - gx*expr.diff(y))/(2*x*gy-2*y*gx))
    equal(derivative(x+y), -(2*a-3*(x+y))/(6*x*y))
    equal(derivative(x**4+y**4), 4*a*(x+y)/3 - 2*x*y)
    equal(2*kappa - derivative(derivative(x**4+y**4)),
          2*kappa - 1 + (2*a-3*(x+y))**2/(9*x*y))
    equal((g(v)+g(x+y-v)-g(x)-g(y)).subs(a,3*(1-p)/2),
          3*(x-v)*(y-v)*(1-p-x-y))
    numerator, denominator = 1-3*p+3*v+2*v**2, 1-3*p+(4-3*p)*v+4*v**2
    equal(numerator*denominator.diff(v)-denominator*numerator.diff(v),
          (1-3*p)**2+4*(1-3*p)*v+(4+6*p)*v**2)
    print("Transfer identity, local derivatives and monotonicity certificate verified.")


if __name__ == "__main__":
    normalized_series()
    stationarity()
