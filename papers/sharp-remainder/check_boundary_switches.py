"""Certify the two-atom conditional range in the supplement to Preprint 215.

Python 3.10 or later, standard library. All bounds use exact fractions.
The first computation fits the mass polynomial by truncated substitution.
The second checks the residual after clearing denominators, with no mass
truncation. Finally rational intervals verify the switch inequalities.
"""

from fractions import Fraction as Q
from math import comb

ORDER = 21


def check(test, detail):
    if not test:
        raise ArithmeticError(detail)


def weight(j):
    return j[1] + j[2] + 2 * j[3] + 3 * j[4]


class Jet(dict):
    """Polynomial in (r, u, q, z2, z3) with shape weights (0, 1, 1, 2, 3)."""

    def __init__(self, d=0):
        if not isinstance(d, dict):
            d = {(0,) * 5: Q(d)}
        super().__init__((j, Q(c)) for j, c in d.items() if c)

    def __add__(self, other):
        out = self.copy()
        for idx, c in Jet(other).items():
            out[idx] = out.get(idx, 0) + c
        return Jet(out)

    __radd__ = __add__

    def __neg__(self):
        return Jet({j: -c for j, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        for j, c in Jet(other).items():
            w = weight(j)
            for i, b in self.items():
                if weight(i) + w <= 3:
                    k = tuple(x + y for x, y in zip(i, j))
                    out[k] = out.get(k, 0) + b * c
        return Jet(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        res = Jet(1)
        for k in range(n):
            res = res * self
        return res

    def __truediv__(self, c):
        return self * Q(1, c)

    def part(self, k):
        return Jet({(0,) + j[1:]: b for j, b in self.items() if j[0] == k})

    def fit_terms(self):
        return Jet({i: v for i, v in self.items() if i[0] <= ORDER + 1})


r, u, q, z, y = [Jet({tuple(int(i == j) for j in range(5)): 1}) for i in range(5)]
names = ["q", "uq", "qq", "z", "uuq", "uqq", "uz", "qqq", "qz", "y"]
mon = [q, u * q, q * q, z, u * u * q, u * q * q, u * z, q**3, q * z, y]
idx = [next(iter(p)) for p in mon]


def solve():
    """Compute 2Y/(a r^2) in the ten shape monomials to mass order 18."""
    x = sum(((u - q) / 2) ** i for i in range(4)) / 2
    a = r * x
    h = sum(r**k * x * (1 - x) ** (k - 1) for k in range(1, ORDER + 2))
    source = q * (h - a) - q * q * a * a / 2 - q**3 * a**3 / 3 - z * h * h / 2 + y * h**3 / 3
    ratio = 1 - r * (1 - x * x * (1 + (1 - u) ** 2 + z))
    ug = u * (1 + h - h * u)
    qg = q + h * (z - q)
    zg = (1 - h) ** 2 * z + 2 * h * (1 - h) * y
    yg = (1 - h) ** 3 * y
    images = [
        m.fit_terms()
        for m in [
            qg,
            ug * qg,
            qg * qg,
            zg,
            ug * ug * qg,
            ug * qg * qg,
            ug * zg,
            qg**3,
            qg * zg,
            yg,
        ]
    ]
    # A/r and B/r^2 fix the first two coefficients of S.
    A = x * ((1 - u) * q + u * (q * q - z) / 2) / 2
    B = x * x * ((1 - u) * q + (q * q - z) / 2) / 3 + A * (1 - 2 * x + 2 * A) / 6
    accum = source.fit_terms()
    rows = []
    for k in range(1, ORDER + 1):
        images = [(f * ratio).fit_terms() for f in images]
        block = accum.part(k + 1)
        response = [f.part(1) for f in images]
        row = Jet()
        for j, p, img in zip(idx, mon, response):
            den = -img[j] if j in img else 0
            check(den == Q(k + weight(j) - 2 * j[1], 2), ("mass diagonal", j, k))
            if k < 3:
                c = (A if k == 1 else B).get(j, 0)
            else:
                c = block.get(j, 0) / den
            if c:
                block += c * img
                row += c * p
        check(not block, ("coefficient", k, block))
        accum += (
            r**k * sum(row.get(j, 0) * (f - p) for j, p, f in zip(idx, mon, images))
        ).fit_terms()
        check(not accum.part(k + 1), ("substitution", k))
        if k >= 3:
            numer = row * (2 * (2 - u + q))
            rows.append([numer.get(j, 0) for j in idx])
    return list(zip(*rows))


RIGHT = Q(13, 25)
LEFT = Q(7, 20)
POWER = 20


def pick(f, j):
    return Jet({(i[0], 0, 0, 0, 0): c for i, c in f.items() if i[1:] == j[1:]})


def der(f):
    return Jet({(i[0] - 1,) + i[1:]: i[0] * c for i, c in f.items() if i[0]})


def bernstein(f, n):
    """Coefficients after multiplying f(RIGHT*t/(1+t)) by (1+t)^n."""
    out = [Q(0)] * (n + 1)
    for j, c in f.items():
        k = j[0]
        check(weight(j) == 0 and k <= n, ("polynomial", j, n))
        b = c * RIGHT**k
        for i in range(k, n + 1):
            out[i] += comb(n - k, i - k) * b
    return out


def enclosure(parts, den):
    n = max(j[0] for s in parts + [den] for j in s)
    aa = bernstein(den, n)
    bb = [sum(b) for b in zip(*[list(map(abs, bernstein(f, n))) for f in parts])]
    check(all(a > 0 or a == b == 0 for a, b in zip(aa, bb)), ("ratio", aa, bb))
    v = max(b / a for a, b in zip(aa, bb) if a)
    return Q(-(-v * 10**10 // 1), 10**10)


def responses():
    """Clear all shape denominators with (2-r)^5."""
    x = sum(((u - q) / 2) ** i for i in range(4)) / 2
    a = r * x
    c = 1 - r
    base = 2 - r
    change = c * (q - u)
    den = base + change
    # (2-r)^5/den^3 through weight two, sufficient since every term
    # already contains at least one tail variable.
    lift = base**2 - 3 * base * change + 6 * change**2
    source = lift * (
        den**3 * (-q * a - q * q * a * a / 2 - q**3 * a**3 / 3)
        + q * r * den**2
        - z * r**2 * den / 2
        + y * r**3 / 3
    )
    dr = r**2 * (x * x * (1 + (1 - u) ** 2 + z) - Q(1, 2))
    ug = u * (den + r - r * u)
    qg = q * (den - r) + r * z
    zg = (den - r) ** 2 * z + 2 * r * (den - r) * y
    yg = (den - r) ** 3 * y
    ims = [qg, ug * qg, qg * qg, zg, ug * ug * qg, ug * qg * qg, ug * zg, qg**3, qg * zg, yg]
    matrix = {}
    # A column represents the source monomial after an update. Its
    # n-th derivative at T carries (r'-T)^n/n!, with 0 <= n <= 2.
    for k, j in enumerate(idx):
        row = lift * ims[k] * den ** (3 - weight(j))
        for n in range(4 - weight(j)):
            f = row * dr**n / (2 if n == 2 else 1)
            for i in idx:
                b = pick(f, i)
                if b:
                    matrix[i, j, n] = b
    return matrix, source


def prove(table):
    """Prove |(S - S_fit)_i^(d)| <= errors[i,d] r^(20-d)."""
    c = 1 - r
    ell = 1 - r / 2
    base = 2 - r
    T = r * ell
    x = sum(((u - q) / 2) ** i for i in range(4)) / 2
    A = x * ((1 - u) * q + u * (q * q - z) / 2) / 2
    B = x * x * ((1 - u) * q + (q * q - z) / 2) / 3 + A * (1 - 2 * x + 2 * A) / 6
    h = [Jet({(i + 3, 0, 0, 0, 0): c for i, c in enumerate(line)}) for line in table]
    sn = x * sum(p * b for p, b in zip(mon, h)) / 2 + r * A + r * r * B
    matrix, source = responses()
    errors = {}
    for k, i in enumerate(idx):
        w = weight(i)
        tj = w - i[1]
        res = pick(source - sn * base**5, i)
        for (dest, src, d), m in matrix.items():
            if dest != i:
                continue
            s = pick(sn, src)
            for _ in range(d):
                s = der(s)
            sub = sum(a * T ** j[0] for j, a in s.items())
            res += m * sub
        check(min(j[0] for j in res) >= ORDER + 2, ("residual order", names[k]))
        row = {(j, n): b for (dest, j, n), b in matrix.items() if dest == i}
        for d in range(5 - w):
            check(
                row[i, d] == 2**w * base ** (5 + d - w) * c ** (tj + d),
                ("functional diagonal", names[k], d),
            )
            denominator = (
                (1 - ell ** (POWER - w - d) * c ** (tj + d))
                * r ** (POWER - d)
                * base ** (5 + d)
            )
            parts = [res]
            for (p, h), coef in row.items():
                if (p, h) == (i, d):
                    continue
                parts.append(coef * T ** (POWER - h) * errors[p, h])
            errors[i, d] = enclosure(parts, denominator)
            if d == 4 - w:
                continue
            more = {}

            def update(key, b):
                more[key] = more.get(key, 0) + b

            for (p, h), coef in row.items():
                update((p, h), der(coef) * base + (5 + d) * coef)
                update((p, h + 1), coef * base * c)
            row = {key: v for key, v in more.items() if v}
            res = der(res) * base + (5 + d) * res
    print("Checked", len(idx), "full residuals and", len(errors), "derivative bounds.")
    return errors


class Interval:
    def __init__(self, left, right=None):
        self.lo = Q(left)
        self.hi = self.lo if right is None else Q(right)
        check(self.lo <= self.hi, ("empty interval", left, right))

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        ends = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def inverse(self):
        check(self.lo > 0, ("reciprocal", self.lo))
        return Interval(1 / self.hi, 1 / self.lo)

    def padded(self, e):
        return Interval(self.lo - e, self.hi + e)

    def simplify(self):
        scale = 10**12
        return Interval(Q(self.lo * scale // 1, scale), Q(-(-self.hi * scale // 1), scale))


def polynomial(row, x):
    v = Interval(0)
    for a in reversed(row):
        v = x * v + a
    return v


# Absolute entries for multiplication by 2(2-u+q).
nums = {}
for j in idx:
    nums[j] = []
    for i, m in zip(idx, mon):
        entry = abs((m * (2 * (2 - u + q))).get(j, 0))
        if entry:
            nums[j].append((i, entry))


def bounds_for(table, errors, x):
    """Divide by r^3 after transforming S-A-B to the normalized numerator."""
    vals = []
    derivatives = []
    for row, monomial in zip(table, mon):
        j = next(iter(monomial))

        def bound(d):
            return sum(c * errors[i, d] for i, c in nums[j])

        v = polynomial(row, x).padded(bound(0) * x.hi ** (POWER - 3))
        dp = polynomial([k * a for k, a in enumerate(row)][1:], x)
        dp = dp.padded((bound(1) + 3 * bound(0)) * x.hi ** (POWER - 4))
        vals.append(v.simplify())
        derivatives.append(dp.simplify())

    def convert(z):
        f, i, j, g, x, b, e, t, k, m = z
        # alpha, beta, gamma, P, Q, R, J, K_2, M''/6 (or their derivatives)
        return i + f, j, g, x + i + f, b + j - f * Q(1, 2), e + g + f * Q(1, 2), t, k, m

    return convert(vals), convert(derivatives)


def conditions(table, errors, x):
    vals, dvals = bounds_for(table, errors, x)
    alpha, beta, gamma, P0, Q0, R, J, K, M = vals
    da, db, dg, dP, dQ, dR, dJ, dK, dM = dvals
    half = Q(1, 2)
    third = Q(1, 3)
    p = ((beta - alpha) * (-gamma).inverse()).simplify()
    dp = ((db - da + p * dg) * (-gamma).inverse()).simplify()
    Z = P0 - Q0 + J + p * (K - R)
    dZ = dP - dQ + dJ + dp * (K - R) + p * (dK - dR)
    H0 = alpha - 2 * P0 + Q0 + p * R
    dH0 = da - 2 * dP + dQ + dp * R + p * dR
    H1 = K - R + gamma
    dH1 = dK - dR + dg
    d = -Z - M * p * p
    k = H1 + 2 * M * p

    def h(a):
        return H0 + k * (a - p)

    A = h(half) - 2 * d + M * (p - half) * half
    B = h(half) - d * (2 - half * p.inverse())
    C = H0 - d + M * (p - half) * (1 - p)
    E = H0
    psi = H0 + (H1 + Q(3, 2) * M) * (1 - p) + 2 * Z + M * (3 * p - 1)
    dpsi = (
        dH0
        + (dH1 + Q(3, 2) * dM) * (1 - p)
        - (H1 + Q(3, 2) * M) * dp
        + 2 * dZ
        + dM * (3 * p - 1)
        + 3 * M * dp
    )
    return {
        "beta+gamma": beta + gamma,
        "alpha-beta-gamma": alpha - beta - gamma,
        "beta-alpha": beta - alpha,
        "M2": 6 * M,
        "p": p,
        "dp": dp,
        "1-p": 1 - p,
        "d": d,
        "h-slope": k,
        "knot": 2 * d - h(third) - M * (p - third) * third,
        "strict": d - M * (p - half) * (1 - p),
        "curvature": Z * Z - M * M * p * p * p,
        "-A": -A,
        "-B": -B,
        "early": -B - M * p * Q(1, 8),
        "C": C,
        "E": E,
        "det": E * A - C * B,
        "-dpsi": -dpsi,
        "psi": psi,
    }


def cells(n):
    table = solve()
    errors = prove(table)
    limits = {
        "beta+gamma": Q(3, 1000),
        "alpha-beta-gamma": Q(1, 50),
        "beta-alpha": Q(1, 4),
        "M2": 1,
        "p": Q(87, 100),
        "1-p": Q(1, 20),
        "dp": Q(2, 5),
        "d": Q(1, 50),
        "h-slope": Q(1, 20),
        "knot": Q(1, 100),
        "strict": Q(1, 100),
        "curvature": Q(3, 1000),
        "-A": Q(1, 500),
        "-B": Q(1, 50),
        "early": Q(1, 500),
        "C": Q(1, 100),
        "E": Q(1, 40),
        "det": Q(1, 25000),
        "-dpsi": Q(1, 10),
    }
    low = {}
    for i in range(n):
        x = Interval(LEFT + (RIGHT - LEFT) * i / n, LEFT + (RIGHT - LEFT) * (i + 1) / n)
        out = conditions(table, errors, x)
        for name, target in limits.items():
            value = out[name].lo
            check(value > target, (name, i, value, target))
            low[name] = min(low.get(name, value), value)
    print("Cells:", n, "on", LEFT, "to", RIGHT)
    for name, threshold in limits.items():
        print(
            name, ">", threshold, "  lower bound x 10^8, rounded down:", low[name] * 10**8 // 1
        )
    left = Q(36186, 100000)
    right = Q(36189, 100000)
    lval = conditions(table, errors, Interval(left))["psi"]
    rval = conditions(table, errors, Interval(right))["psi"]
    check(lval.lo > Q(3, 10**7) and rval.hi < -Q(1, 10**6), ("transition", lval.lo, rval.hi))
    print("Psi(0.36186) > 3/10^7, Psi(0.36189) < -1/10^6.")


if __name__ == "__main__":
    cells(2048)
