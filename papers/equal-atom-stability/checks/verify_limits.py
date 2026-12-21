"""Exact finite checks for the tail-identification and joint-limit sections.

Run with Python 3. Keep check_orders.py in this directory.
Only standard-library modules are used.
"""
from fractions import Fraction as F
from math import comb, factorial
import sys


sys.dont_write_bytecode = True
import check_orders as mass


# The last coordinate records the exponent of the integration variable.
WEIGHTS = (1, 2, 1, 2, 3, 0)
ZERO = (0,) * len(WEIGHTS)


def weight(key):
    return sum(k * w for k, w in zip(key, WEIGHTS))


class Shape:
    """Polynomial in (D,Pi,q,W2,W3,t), truncated after shape weight three."""
    def __init__(self, terms):
        self.terms = {key: F(c) for key, c in terms.items() if c and weight(key) <= 3}

    @staticmethod
    def get(p):
        return p if isinstance(p, Shape) else Shape({ZERO: p})

    @staticmethod
    def variable(j):
        return Shape({tuple(int(k == j) for k in range(len(WEIGHTS))): 1})

    def __add__(self, other):
        out = self.terms.copy()
        for key, c in Shape.get(other).terms.items():
            out[key] = out.get(key, 0) + c
        return Shape(out)

    __radd__ = __add__

    def __neg__(self):
        return Shape({key: -c for key, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out = {}
        for a, v in self.terms.items():
            for b, w in Shape.get(other).terms.items():
                key = tuple(i + j for i, j in zip(a, b))
                out[key] = out.get(key, 0) + v * w
        return Shape(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Shape.get(1)
        for _ in range(n):
            out *= self
        return out

    def __truediv__(self, c):
        return self * F(1, c)

    def binomial_derivative(self, n):
        return Shape({key: comb(key[-1], n) * v for key, v in self.terms.items()})

    def origin(self):
        return Shape({k: v for k, v in self.terms.items() if not k[-1]})

    def integrate(self):
        out = {}
        for key, c in self.terms.items():
            assert key[-1] > 0
            monomial = key[:-1] + (0,)
            out[monomial] = out.get(monomial, 0) + c / key[-1]
        return Shape(out)


def cubic():
    D, pi, q, w2, w3, t = (Shape.variable(j) for j in range(6))
    front = t**2 + t*(1-t)*D + (1-t)**2*pi
    tail = (1 + (t-1)*q + (t-1)**2*(q**2-w2)/2
            + (t-1)**3*(q**3-3*q*w2+2*w3)/6)
    P = front * tail
    h = P.origin()
    p0, p1, p2, p3, p4 = (P.binomial_derivative(j) for j in range(5))
    integrand = (
        p2*(p1**2+p1*p0/3+p0**2/3+p2*p0/2+h*(3*p1-p0)/4+h**2/6)
        + p3*p0*(7*p1/3+p0+h/2) + 5*p4*p0**2/3
    )
    c3 = integrand.integrate()
    first = D/405 + 22*q/81
    second = D**2/810 + 11*pi/360 + 37*D*q/405 - 3*(q**2+w2)/16
    third = (
        2*D**3/3645 + D*pi/216 + 37*D**2*q/1215 - 11*pi*q/540
        - 7309*D*q**2/34020 - 809*D*w2/3780
        + 931*q**3/5832 + 2*q*w2/9 + 7*w3/216
    )
    denominator = (3-D+q)**2*(1-D+q+h)/2
    assert not (c3-denominator*(F(11, 54)+first+second+third)).terms
    print("Third forcing integrated through weight 3, with all nine cubic monomials")


def compare_mass_coefficients():
    mass.MASS_ORDER = 4
    system = mass.homogeneous_system(4)

    def coefficient(k, a, b, t):
        ratios = [mass.add(mass.ONE, mass.scale(mass.R, -i)) for i in (a, b)]
        ratios += [mass.scale(mass.R, i) for i in t]
        p = mass.pgf(ratios)
        num = system[k].evaluate(p)
        factor = mass.add(mass.scale(mass.ONE, 3), mass.scale(mass.R, sum(t)-a-b))
        den = mass.product(system[1].evaluate(p), *([factor]*(k-1)))
        out = []
        for i in range(3):
            terms = sum(x * den[i-j] for j, x in enumerate(out))
            out.append((num[i]-terms)/den[0])
        return out

    rows = []
    zero = (0, 0)
    for k in (3, 4):
        d = coefficient(k, 1, 0, zero)[1]
        q = coefficient(k, 0, 0, (1, 0))[1]
        pi = coefficient(k, 1, 1, zero)[2] - coefficient(k, 2, 0, zero)[2]
        w2 = (coefficient(k, 0, 0, (2, 0))[2] - coefficient(k, 0, 0, (1, 1))[2])/2
        rows.append((d, q, pi, w2))
    assert rows[0] == (F(1, 405), F(22, 81), F(11, 360), F(-3, 16))
    assert rows[1] == (F(1, 810), F(17, 54), F(35, 1296), F(-1159, 4320))
    d, q, pi, w2 = rows[0]
    dd, dq, dpi, dw2 = rows[1]
    det = d*dq - q*dd, pi*dw2 - w2*dpi
    assert det == (F(29, 65610), F(-2437, 777600))
    print("Triple determinants", *det)


def falling(n, k):
    out = F(1)
    for j in range(k):
        out *= F(n-j, j+1)
    return out


def numerator(m, l):
    m = F(m)
    a, b, c = (falling(m, k) for k in (2, 3, 4))
    # Gradient at the reference generating function, holding H fixed.
    grad = (
        a*(m/3+F(2, 3)+a/2) + b*(7*m/3+2) + 10*c/3,
        a*(2*m+F(1, 3))+7*b/3,
        m**2+m/3+F(1, 3)+a,
        7*m/3+1,
        F(5, 3),
    )
    return sum(x*falling(l, i) for i, x in enumerate(grad))


def check_division():
    # Polynomial identity of degree at most four in either variable.
    for m in range(5):
        remainder = F(-3*m*m*(m-1)*(3*m+1), 8)
        assert numerator(m, -2*m) == remainder

        def reduced(l):
            known = F(5*l**3, 72) + F((m-1)*l*l, 4)
            return (numerator(m, l)-remainder)/(2*m+l)-known

        slope = reduced(2) - reduced(1)
        for l in range(1, 6):
            assert reduced(l) == reduced(1)+(l-1)*slope
    print("Cubic variation kernel division checked on a polynomial identity grid")


def check_differences():
    for m in range(2, 18):
        for n in range(2, 25):
            delta = -sum((-1)**i*comb(n, i)*numerator(m, m+i)/(3*m+i)
                         for i in range(n+1))/n
            observed = F(2, (m+1)**2*(m-1))*delta
            beta = F(3*m*m*(3*m+1)*factorial(n-1)*factorial(3*m-1),
                     4*(m+1)**2*factorial(3*m+n))
            if n == 2:
                expected = F(-(15*m*m+11*m-1), 6*(m+1)**2*(m-1)*(3*m+2))
            elif n == 3:
                expected = beta + F(5, 18*(m+1)**2*(m-1))
            else:
                expected = beta
            assert observed == expected, (m, n, observed, expected)
            if n < m:
                gap = (-1)**(n+1)*sum((-1)**i*comb(n, i)*numerator(m, m-n+i)/(3*m-n+i)
                                       for i in range(n+1))/n
                main = F((-1)**n * 3*m*m*(m-1)*(3*m+1)*factorial(n-1)*factorial(3*m-n-1),
                         8*factorial(3*m))
                extra = {2: F(-11*(m-1), 24), 3: F(-5, 36)}.get(n, F(0))
                assert gap == main + extra and gap != 0
    print("Tail and gap finite differences checked for 2 <= m <= 17, 2 <= n <= 24")


def check_recursion_and_moments():
    for j in range(2, 30):
        for h in (F(0), F(1, 3), F(4, 5), F(1), F(17, 2)):
            weights = sum(F(j, i)*comb(i, j-i)*(1-h)**(2*i-j)*h**(j-i)
                          for i in range((j+1)//2, j+1))
            assert weights == 1+(-h)**j
    for k in range(1, 100):
        for t in (F(0), F(1, 3), F(1, 2), F(1)):
            x = (1+t/k)/(k+1)
            y = 1-k*x
            s = k*x*x+y*y
            assert F(1, k+1) <= s <= F(1, k)
            assert (k+1)*s-1 == t*t/k
            # ((k+1)*s-1)**(3/2)/sqrt(k) is t**3/k**2.
            f = (3*s/(k+1) - F(2, (k+1)**2)
                 - F(k-1, (k+1)**2) * t**3/k**2)
            assert f == k*x**3+y**3 and f*f <= s**3
    print("Reference multipliers and cubic moment boundary checks passed")


if __name__ == "__main__":
    cubic()
    compare_mass_coefficients()
    check_division()
    check_differences()
    check_recursion_and_moments()
    print("PASS")
