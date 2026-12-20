"""High-precision numerical challenges for the third-order stability estimates.

The full-mass check encloses the uncomputed orbit tails by the *older*
second-order bound, without using the estimates under test. The decimal
arithmetic itself is not interval arithmetic. Only the standard library
is required.
"""
from dataclasses import dataclass
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import comb


getcontext().prec = 146
ONE = D(1)
K = D(11) / 54


def decimal(value):
    return D(value.numerator) / value.denominator


def logistic_polynomial(order):
    def coefficient(j):
        return F(2 * j + 2, j + 2) + (F(2, 3) if j == 2 else 0)

    def previous(j):
        return sum(p * (-1)**(j - i) * comb(i + 1, j + 1 - i)
                   for i, p in coefficients.items() if i < j)

    coefficients = {}
    for j in range(2, order + 1):
        coefficients[j] = (coefficient(j) - previous(j)) / (j + 1)
    # Bound |P(x)-(1-x)P(x(1-x))-x J_2(x)|/x on [0,1/64].
    remainder = sum(abs(previous(j) - coefficient(j)) / 64**j
                    for j in range(order + 1, 2 * order + 2))
    remainder += F(2, 63 * 64**(2 * order + 1))
    print("logistic truncation bound", f"{decimal(remainder):.6E}")
    assert remainder < F(1, 10**46)
    return [decimal(c) for c in reversed(list(coefficients.values()))]


COEFFICIENTS = logistic_polynomial(44)


def C(x):
    if x == 0:
        return D(0)
    z, total = x, D(0)
    while z > ONE / 64:
        total += 2 * (z / (1 - z) + (1 - z).ln())
        total -= z**2 * (1 + 4 * z / 3 - 2 * z**2 / 3)
        z *= 1 - z
    polynomial = D(0)
    for coefficient in COEFFICIENTS:
        polynomial = polynomial * z + coefficient
    return (total + z**3 * polynomial) / x


@dataclass
class State:
    leader: D
    diffuse: D
    atoms: tuple

    def __post_init__(self):
        a = self.leader
        self.b = self.diffuse + sum(n * x for x, n in self.atoms)
        self.r = a + self.b
        self.lam = 1 - self.b
        self.e = (self.b**2 - sum(n * x**2 for x, n in self.atoms)) / 2
        H = (-self.diffuse / a).exp()
        for x, n in self.atoms:
            H *= (1 - x / a)**n
        self.A = (self.b - a + a * H) / 2
        self.B = self.e / 3 + self.A * (self.b - a + 2 * self.A) / 6

    def step(self):
        a, r, lam = self.leader, self.r, self.lam
        L = lam.ln() + self.diffuse / lam
        L += sum(n * (1 + x / lam).ln() for x, n in self.atoms)
        next_atoms = tuple((x * (1 - r + x), n) for x, n in self.atoms)
        return L, State(a * lam, self.diffuse * (1 - r), next_atoms)

    def shape(self):
        a = self.leader
        M = (self.diffuse + sum(n * x * (1 - x / a)
                                for x, n in self.atoms)) / a
        return min(ONE, abs(self.b / a - 2) + M)


def check_local():
    samples = [
        ("1e-4", []), ("0", ["1", "1"]), ("0", ["1", "1e-7"]),
        ("1", []), ("1.4", [".8", ".3", ".1"]), ("0", ["1"] * 12),
        ("5e6", []), ("1e-8", [".99999", ".9999", ".0001"]),
        ("0", ["0.5", "0.25", "0.125", "0.0625"]),
    ]
    low, high = D("Infinity"), D(0)
    count = 0
    for rr in ("0.001", "0.08", "0.35", "0.63", "0.9", "0.9999"):
        r = D(rr)
        for diffuse, ratios in samples:
            a = r / (1 + D(diffuse) + sum(map(D, ratios)))
            state = State(a, a * D(diffuse), tuple((a * D(t), 1) for t in ratios))
            L, nxt = state.step()
            A, Ap = state.A, nxt.A
            R = L - A - state.B + Ap + nxt.B
            Z = (A * C(r) - Ap * C(nxt.r) - R) / state.e
            relative = Z * (1 - r) * state.lam / (a * r)
            low, high = min(low, relative), max(high, relative)
            assert ONE / 12 <= relative <= 14
            D2 = r**2 * A - nxt.r**2 * Ap
            D3 = r**3 * A - nxt.r**3 * Ap
            V = r**2 * A * state.shape() - nxt.r**2 * Ap * nxt.shape()
            assert R - K * D2 >= D3 / 280 + V / 2916
            if r <= ONE / 4:
                assert R - K * D2 <= 8 * V + 18 * D3
            count += 1
    print("one-step tests", count, "Z / T_* range", f"{low:.8f}", f"{high:.8f}")


def ratio_law(a, b, law):
    masses = []
    for ratio, weight in law:
        x = a * decimal(ratio)
        multiplicity = int((decimal(weight) * b) / x)
        if multiplicity:
            masses.append((x, multiplicity))
    diffuse = b - sum(n * x for x, n in masses)
    assert diffuse >= 0
    return State(a, diffuse, tuple(masses))


def check_upper_limits():
    laws = [
        [], [(F(1), F(1))], [(F(1, 3), F(1))],
        [(F(1, 2), F(1, 4)), (F(1), F(1, 2))],
        [(F(1, 7), F(1, 3)), (F(2, 3), F(1, 3)), (F(1), F(1, 3))],
    ]
    count = 0
    maxima = [D(0), D(0)]
    for exponent in (4, 8, 16, 24):
        lam = D(10) ** (-exponent)
        for h in (lam, D("0.2"), D("0.5"), D("0.9"), 1 - lam):
            a, b = h * lam, 1 - lam
            r, delta = a + b, lam - a
            for law in laws:
                state = ratio_law(a, b, law)
                L, nxt = state.step()
                mu = sum(n * x**2 for x, n in state.atoms) / (a * b)
                f = sum(n * x * (1 - (1 + x / lam).ln() / (x / lam))
                        for x, n in state.atoms) / (b * h)
                # 0 <= C(t) <= 13 t^2 / (6 (1-t)).
                t = r * delta
                Gmin = 2 * (r / delta + delta.ln()) / r + delta * (1 + 2 * t / 3)
                Gmax = Gmin + 13 * delta * t**2 / (6 * (1 - t))
                # The original inequality S-A-B <= 6 r^2 S and S <= 2 A / lambda.
                Smin = L + nxt.A + nxt.B
                Smax = Smin + 12 * nxt.r**2 * nxt.A / nxt.lam
                lower = Gmin - Smax / state.A + state.B / state.A - 2 * r / 3
                upper = Gmax - Smin / state.A + state.B / state.A - 2 * r / 3
                assert 0 < lower <= upper
                base = 2 + 2 * (1 - h) * f
                first = base + 2 * delta * (1 - h).ln() / h
                target = base - 2 * delta * (1 - h * f) / (b - a)
                target += 2 * delta * (1 - h).ln() / (r * h)
                target -= 4 * delta * lam * lam.ln() / (r * (b - a))
                for endpoint in (lower, upper):
                    scaled = delta * lam * endpoint / a
                    err1 = abs(scaled - first) / delta
                    err2 = abs((target - scaled) / (delta * lam) - (2 + 4 * mu) / 3) / lam
                    maxima[0] = max(maxima[0], err1)
                    maxima[1] = max(maxima[1], err2)
                    assert err1 < 10 and err2 < 30, (exponent, law, err1, err2)
                count += 1
    print("full-mass tests", count, "maximum scaled discrepancies",
          *(f"{x:.8f}" for x in maxima))


def check_triangle():
    count = 0
    worst = D(0)
    for rr in (D("0.01"), D("0.08"), D("0.16")):
        for m in (D("0.02"), D("0.06"), D("0.1")):
            for fraction in (D(0), D("0.5"), ONE):
                Dgap = fraction * m
                q = m - Dgap
                a = rr / (3 - Dgap + q)
                for split in (D(0), D("0.5")):
                    u, v = split * Dgap, (1 - split) * Dgap
                    for atom in (D(0), q):
                        state = State(a, a * (q - atom), (
                            (a * (1 - u), 1), (a * (1 - v), 1), (a * atom, 1)))
                        L, nxt = state.step()
                        R = L - state.A - state.B + nxt.A + nxt.B
                        Y = R - K * (rr**2 * state.A - nxt.r**2 * nxt.A)
                        estimate = (
                            17 * a + Dgap / 18 + 77 * q / 9 + 3 * a**2
                            - 344 * a * Dgap / 9 + 589 * a * q / 9
                            - 2 * Dgap**2 / 27 + 19 * u * v / 36
                            - 239 * Dgap * q / 18 + 1427 * q**2 / 108
                            - 287 * atom**2 / 36
                        )
                        error = abs(Y / a**4 - estimate) / (a + m)**3
                        worst = max(worst, error)
                        assert error < 300
                        count += 1
    print("near three equal atoms", count, "maximum scaled local error", f"{worst:.8f}")


if __name__ == "__main__":
    check_local()
    check_upper_limits()
    check_triangle()
    print("PASS")
