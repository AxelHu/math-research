"""Fraction checks for the polynomial recursion and two-atom expansions."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb


MASS_ORDER = 6
CUT = MASS_ORDER + 1


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def scale(x, c):
    return tuple(c * a for a in x)


def mul(x, y):
    result = [F(0)] * (CUT + 1)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y[: CUT + 1 - i]):
                if b:
                    result[i + j] += a * b
    return tuple(result)


def product(*inputs):
    out = ONE
    for item in inputs:
        out = mul(out, item)
    return out


def total(*inputs):
    out = ZERO
    for item in inputs:
        out = add(out, item)
    return out


def monomial(k, c):
    return tuple(F(c) if i == k else F(0) for i in range(CUT + 1))


ZERO = monomial(0, 0)
ONE = monomial(0, 1)
R = monomial(1, 1)
T = add(R, monomial(2, F(-1, 2)))


def compose(poly, arg):
    out = ZERO
    for c in reversed(poly):
        out = add(mul(out, arg), scale(ONE, c))
    return out


def solve(source, multiplier):
    """Solve y = source + multiplier * y(r-r**2/2) through degree CUT-1."""
    assert multiplier[0] == 1 and multiplier[1] < 0
    out = ZERO
    for n in range(CUT):
        rhs = add(source, mul(multiplier, compose(out, T)))
        diagonal = F(n, 2) - multiplier[1]
        out = add(out, monomial(n, rhs[n + 1] / diagonal))
    assert out == add(source, mul(multiplier, compose(out, T)))
    return out


def double_expansions():
    v = scale(R, F(1, 2))
    inv = tuple(F(1, 2**j) for j in range(CUT + 1))
    eps = add(ONE, scale(R, -1))
    mass = solve(mul(R, inv), eps)
    mass_next = compose(mass, T)
    dmass = tuple((i + 1) * mass[i + 1] for i in range(CUT)) + (F(0),)
    f = solve(
        product(v, eps, inv, add(inv, scale(mass_next, -1))),
        mul(eps, inv),
    )
    g = solve(
        add(product(v, v, add(scale(ONE, 2), scale(v, -1)), inv, inv),
            scale(product(v, v, eps, compose(dmass, T)), -2)),
        product(eps, eps, inv),
    )
    j = solve(
        mul(v, add(mass_next, scale(mul(inv, inv), -1))),
        product(eps, eps, inv),
    )
    for name, values in (("M", mass), ("f", f), ("g", g), ("j", j)):
        print(name, " ".join(str(c) for c in values[:MASS_ORDER]))
    return mass, f, g, j

# A monomial in p_0,...,p_l is encoded by its sorted list of indices.
# The sparse dictionary below stores rational coefficients.
class Polynomial:
    def __init__(self, terms):
        self.terms = {key: F(c) for key, c in terms.items() if c}

    @staticmethod
    def variable(index):
        return Polynomial({(index,): 1})

    @staticmethod
    def get(p):
        return p if isinstance(p, Polynomial) else Polynomial({(): p})

    def __add__(self, other):
        terms = self.terms.copy()
        for key, c in Polynomial.get(other).terms.items():
            terms[key] = terms.get(key, 0) + c
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -c for key, c in self.terms.items()})

    def __mul__(self, other):
        terms = {}
        for u, a in self.terms.items():
            for v, b in Polynomial.get(other).terms.items():
                k = tuple(sorted(u + v))
                terms[k] = terms.get(k, 0) + a * b
        return Polynomial(terms)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Polynomial.get(1)
        for _ in range(n):
            out *= self
        return out

    def evaluate(self, series):
        return total(*(scale(product(*(series[k] for k in key)), c)
                       for key, c in self.terms.items()))


def root_sums(degree):
    """Coefficients (i,j) -> [h^i u^j](alpha^n+beta^n)."""
    out = [{(0, 0): 2}, {(0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): -1}]
    for n in range(2, degree + 1):
        poly = {}
        for (k, l), a in out[1].items():
            for (i, j), b in out[n - 1].items():
                key = (i + k, j + l)
                poly[key] = poly.get(key, 0) + a * b
        for (i, j), b in out[n - 2].items():
            key = (i, j + 1)
            poly[key] = poly.get(key, 0) - b
        out.append({key: c for key, c in poly.items() if c})
    return out


def homogeneous_system(degree):
    p = [Polynomial.variable(i) for i in range(degree + 1)]
    unit = sum(p)
    s = sum(i * a for i, a in enumerate(p))
    powers = [s**i for i in range(CUT)]
    padding = [unit**i for i in range(CUT)]
    roots = root_sums(degree)
    # Rows of Lambda are coefficients in u. Columns are coefficients in z.
    lam = [[a, -i * a] + [Polynomial.get(0)] * (CUT - 1)
           for i, a in enumerate(p)]
    for i in range(1, degree + 1):
        for j in range(i):
            for (k, l), c in roots[i - j].items():
                if k < 2:
                    continue
                for b in range(k, CUT + 1):
                    term = c * comb(b - 2, k - 2) * p[i] * p[j] * powers[b - k]
                    lam[l + j][b] += term

    @lru_cache(None)
    def image(key, n):
        if not key:
            return Polynomial.get(int(n == 0))
        return sum(lam[key[0]][k] * image(key[1:], n - k) for k in range(n + 1))

    # Logarithm from derivatives of P at one, using the derivative of log.
    moments = [sum(comb(i, k) * a for i, a in enumerate(p)) for k in range(CUT + 1)]
    inc = [Polynomial.get(0), Polynomial.get(0)]
    logarithm = inc.copy()
    for n in range(2, CUT + 1):
        inc.append(sum(comb(n - 2, k - 2) * moments[k] * powers[n - k]
                       for k in range(2, n + 1)))
        logarithm.append(inc[n] + sum(F(-k, n) * logarithm[k] * inc[n - k]
                                        for k in range(2, n - 1)))
    values = [Polynomial.get(0)]
    for n in range(1, MASS_ORDER + 1):
        raw = logarithm[n + 1]
        for i in range(1, n):
            raw += sum(c * image(key, n + 1 - i) for key, c in values[i].terms.items())
        assert all(len(key) <= n for key in raw.terms)
        homogeneous = Polynomial.get(0)
        for length in range(n + 1):
            group = Polynomial({k: c for k, c in raw.terms.items() if len(k) == length})
            homogeneous += group * padding[n - length]
        assert all(len(k) == n and sum(k) > 0 for k in homogeneous.terms)
        values.append(Polynomial({k: c / sum(k) for k, c in homogeneous.terms.items()}))
    return values


def pgf(ratios):
    out = [ONE]
    for t in ratios:
        new = [ZERO] * (len(out) + 1)
        for j, x in enumerate(out):
            change = mul(t, x)
            new[j] = total(new[j], x, scale(change, -1))
            new[j + 1] = add(new[j + 1], change)
        out = new
    return out


def direct_step(ratios, values):
    """Compute the one-step deficit without the two-root representation."""
    s = sum(ratios)
    z_next = add(R, monomial(2, -s))
    h = (F(0),) + tuple(s**i for i in range(CUT))
    old = pgf([scale(ONE, t) for t in ratios])
    new = pgf([add(scale(ONE, t), scale(h, t * (t - 1))) for t in ratios])
    diff = tuple(-s**i / i if i else F(0) for i in range(CUT + 1))
    log1p = (F(0),) + tuple(F((-1)**(i+1), i) for i in range(1, CUT + 1))
    for t in ratios:
        diff = add(diff, compose(log1p, scale(h, t)))
    for k in range(1, MASS_ORDER + 1):
        before = monomial(k, values[k].evaluate(old)[0])
        after = product(*([z_next] * k), values[k].evaluate(new))
        diff = total(diff, after, scale(before, -1))
        assert not any(diff[:k + 2]), (ratios, k, diff)


def double_test(values, coeffs, weights):
    """Second order in the shape divided by the removable tail factor."""
    mass, f, g, j = coeffs
    mu = sum(t * t for t in weights)
    for gap in (F(0), F(1), F(5, 3)):
        ratios = [add(ONE, scale(R, -gap))] + [scale(R, t) for t in weights]
        p = pgf(ratios)
        for k in range(1, MASS_ORDER + 1):
            value = values[k].evaluate(p)
            constant = 2 * value[1] / (2**(k - 1))
            slope = (2 * value[2] / (2**(k - 1))
                     + constant * (gap - (k - 1) * (1 - gap) / 2))
            assert not value[0] and constant == mass[k - 1]
            prediction = f[k - 1] * gap + g[k - 1] + j[k - 1] * mu
            assert slope == prediction, (k, gap, mu, slope, prediction)
            assert j[k - 1] == -F(k - 1, 2) * mass[k - 1]


def triple_test(values):
    """Recover the three-atom constants independently from the mass recursion."""
    for a, b, c in ((0, 0, 0), (1, 0, 0), (0, 0, 1), (2, 1, 3), (1, 1, 1)):
        d = a + b
        p = pgf([add(ONE, scale(R, -a)), add(ONE, scale(R, -b)), scale(R, c)])
        norm = values[1].evaluate(p)
        factor = add(scale(ONE, 3), scale(R, c - d))
        for k in range(3, 6):
            value = values[k].evaluate(p)
            denominator = product(norm, *([factor] * (k - 1)))
            if k == 3:
                y = (F(11, 54), F(d, 405) + F(22 * c, 81),
                     F(d*d, 810) + F(11*a*b, 360) + F(37*d*c, 405) - F(3*c*c, 8))
            elif k == 4:
                y = (F(17, 108), F(d, 810) + F(17*c, 54))
            else:
                y = (F(2, 15),)
            expected = product(denominator, y + ZERO[len(y):])
            assert value[:len(y)] == expected[:len(y)]


def sign_check():
    """Rational endpoint tests for the derivative comparison."""
    def C(r):
        return 1 / (8 * (1 - r / 2)) + (25 - 5 * r) / 96

    def dC(r):
        return 1 / (16 * (1 - r / 2)**2) - F(5, 96)

    def mult(r):
        return (1 + (1 - r) * (1 - r / 2)) * (3 - r) / 2

    mid, quarter = F(1, 2), F(1, 4)
    assert C(F(0)) == F(37, 96) and dC(F(0)) > 0
    assert 4*C(mid) + mid*dC(mid) < F(5, 3)
    assert mult(mid) == F(55, 32) > F(5, 3)
    assert mult(quarter) > F(20, 9)
    assert max(F(21, 8), F(81, 32)) < F(37, 12)
    inv = tuple(F(1, 2**i) for i in range(CUT + 1))
    P = total(ONE, scale(R, F(1, 3)), monomial(2, F(5, 24)))
    epsilon = add(ONE, scale(R, -1))
    forcing = total(mul(R, inv), mul(epsilon, compose(P, T)), scale(P, -1))
    Cpoly = total(scale(inv, F(1, 8)), scale(ONE, F(25, 96)), scale(R, F(-5, 96)))
    assert forcing == mul(monomial(4, 1), Cpoly)


def equal_law_signs():
    """First sign changes in the mass expansion at m+1 equal atoms, m >= 2."""
    rows = []
    for n in range(11):
        row = []
        for h in range(n + 1):
            val = F(2, n + 2) * sum(F(comb(i, h), 2**i) for i in range(h, n + 1))
            for i in range(h, n):
                k = n + 1 - i
                val += (-1)**k * comb(i+1, k) * rows[i][h]
            row.append(val / (n + 1))
        rows.append(row)
    assert all(c > 0 for row in rows[:9] for c in row)
    for n, split in ((9, 2), (10, 3)):
        assert all(c < 0 for c in rows[n][:split])
        assert all(c > 0 for c in rows[n][split:])

    def value(n, x):
        return sum(c * x**k for k, c in enumerate(rows[n]))

    assert value(9, F(3, 4)) < 0 < value(9, F(7, 9))
    assert value(10, F(1)) < 0
    print("equal-law signs", value(9, F(3, 4)), value(9, F(7, 9)), value(10, F(1)))


if __name__ == "__main__":
    coefficients = double_expansions()
    for length in (1, 2, 3):
        system = homogeneous_system(length)
        print("degree", length, "nonzero terms", [len(x.terms) for x in system[1:]])
        for ratios in ((F(1),) * length, (F(0),) * length,
                       tuple(F(i+1, length+2) for i in range(length)),
                       tuple(F(1, i+1) for i in range(length))):
            direct_step(ratios, system)
        if length == 2:
            double_test(system, coefficients, (F(1),))
        if length == 3:
            double_test(system, coefficients, (F(1, 2), F(1, 2)))
            double_test(system, coefficients, (F(1, 4), F(3, 4)))
            triple_test(system)
    sign_check()
    equal_law_signs()
    print("PASS: polynomial degrees, independent updates, double and triple jets, signs")
