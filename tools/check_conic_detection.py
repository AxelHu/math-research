"""Exact certificates for 'Four-copy phase detection on a conic'.

Python 3.9+ standard library. None denotes infinity. Points passed to
classify() must be distinct representatives in {None, 0, ..., p-1}.
No downloaded tables, random samples, or floating point calculations.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, prod

PERMS = tuple(permutations(range(4)))
LAYOUTS = {
    "H": (0, 1, 6, 7, 16, 17, 22, 23),
    "N": (0, 1, 6, 9, 16, 17, 18, 22),
    "I": (0, 1, 8, 9, 16, 17, 18, 19),
    "J": (0, 1, 8, 11, 13, 16, 18, 23),
    "K": (0, 3, 7, 11, 12, 16, 20, 23),
}
SIZES = dict(H=9, N=72, I=72, J=96, K=6)
PREFIX = (None, 0, 1)


def verify_orbits():
    # Every orbit meets the slice containing the identity permutation.
    candidates = set()
    for tail in combinations(range(1, 24), 7):
        layout = (0,) + tail
        if all(sorted(PERMS[q][i] for q in layout) == [0, 0, 1, 1, 2, 2, 3, 3]
               for i in range(4)):
            candidates.add(layout)
    compose = [[PERMS.index(tuple(a[i] for i in b)) for b in PERMS] for a in PERMS]
    inverse = [row.index(0) for row in compose]
    seen = set()
    singles = {"I": {7: 2}, "J": {3: 6, 6: 4, 7: 4}, "K": {7: 24}}
    pairs = {"I": [(6, 7), (3, 6)], "J": [(6, 7), (5, 7)], "K": [(3, 6)]}
    for name, layout in LAYOUTS.items():
        orbit, motions = set(), set()
        for order in (layout, tuple(inverse[i] for i in layout)):
            for u, v in product(range(24), repeat=2):
                moved = tuple(compose[u][compose[i][v]] for i in order)
                orbit.add(tuple(sorted(moved)))
                if set(moved) == set(layout):
                    motions.add(tuple(layout.index(x) for x in moved))
        assert len(orbit) == SIZES[name] and seen.isdisjoint(orbit)
        seen.update(orbit)
        if name not in singles:
            continue
        assert len(motions) * len(orbit) == 1152
        covered = set()
        for j, size in singles[name].items():
            images = {h[j] for h in motions}
            assert covered.isdisjoint(images)
            covered.update(images)
            assert sum(h[j] == j for h in motions) == size
        assert len(covered) == 8
        admissible = set()
        for i, j in combinations(range(8), 2):
            rel = compose[inverse[layout[i]]][layout[j]]
            if compose[rel][rel] == 0:
                admissible.add((i, j))
        covered = set()
        for i, j in pairs[name]:
            images = {tuple(sorted((h[i], h[j]))) for h in motions}
            assert covered.isdisjoint(images)
            covered.update(images)
        assert covered == admissible
        if name == "I":
            fused = {h[:6] for h in motions if set(h[6:]) == {6, 7}}
            assert len(fused) == 4
    assert len(candidates) == 85 and len(seen) == 255
    assert {s for s in seen if 0 in s} == candidates
    print("Layouts and stabilizers verified", SIZES)


def charts(a, b, c, d, e, p):
    if (d+c-2*a) % p == ((2*b-1)*e-b) % p == 0:
        yield "H"
    if (a-b*c) % p == (a-d*e) % p == (d*(c+(c-2)*e)-c*c+e) % p == 0:
        yield "I"
    if ((a-b*d) % p == (c*(b*d-2*d+1)-d*(b-d)) % p ==
            (e*(b*d-2*b+1)-b*(d-b)) % p == 0):
        yield "J"
    if (a*c-c-c*e+e) % p == (b*e-e-c*e+c) % p == (d-c-e+c*e) % p == 0:
        yield "K"


def coordinates(order):
    """Unreduced ratios after sending the first three entries to infinity, 0, 1."""
    def det(x, y):
        if x is None:
            return 1
        if y is None:
            return -1
        return x-y

    s, t, u = order[:3]
    for x in order[3:]:
        yield det(x, t)*det(u, s), det(x, s)*det(u, t)


def normalize(order, p):
    return tuple(n * pow(d, -1, p) % p for n, d in coordinates(order))


def harmonic_counts(points, p):
    return sum(normalize(q, p)[0] in (p-1, 2, (p+1)//2)
               for q in combinations(points, 4))


def candidates(a, b, c, d, p):
    # For each missing label, reconstruct its coordinate.
    yield "I", (a, b, c, d, a*pow(d, -1, p) % p)
    yield "K", (a, b, c, d, c*(a-1)*pow(c-1, -1, p) % p)
    yield "Ja", (a*c % p, a, b, c, d)
    yield "Jd", (a, b, c, a*pow(b, -1, p) % p, d)
    den = (b*d-2*b+1) % p
    if den:
        yield "Je", (a, b, c, d, b*(d-b)*pow(den, -1, p) % p)


def classify(points, p):
    """Eight sites: chart order counts. Seven: extensions and double-root tests.

    On seven sites H counts harmonic subsets. Other keys count orders in
    each missing-label test, plus I67 and J67 for the two double-root cases.
    """
    assert len(set(points)) == len(points) in (7, 8)
    counts = Counter()
    if len(points) == 8:
        for order in permutations(points):
            counts.update(charts(*normalize(order, p), p))
        return counts
    h = harmonic_counts(points, p)
    if h:
        counts["H"] = h
    for order in permutations(points):
        for name, v in candidates(*normalize(order, p), p):
            if name[0] not in charts(*v, p):
                continue
            if len(set(PREFIX + v)) == 8:
                counts[name] += 1
            elif name in ("I", "Je") and v[-1] == v[-2]:
                counts[name[0]+"67"] += 1
    return counts


def difference(x, y):
    return tuple(a-b for a, b in zip(x, y))


def phase(X, Y):
    return sum(x[1]**2 - y[1]**2 for x, y in zip(X, Y))


def evaluate(row, t):
    return row[2] if t is None else row[0] + row[1]*t + row[2]*t*t


def check_three():
    def triple(a, b, c, d):
        return (a, b), (c, d), (-a-c, -b-d)

    def det(x, y, _):
        return x[0]*y[1] - x[1]*y[0]

    def mul(x, y):
        return (x[0]*y[0], x[0]*y[1]+x[1]*y[0], x[1]*y[1])

    # Degrees at most two in each of eight independent coefficients.
    for coeff in product(range(3), repeat=8):
        L, R = triple(*coeff[:4]), triple(*coeff[4:])
        X = [mul(L[i], R[i]) for i in range(3)]
        Y = [difference(X[0], mul(L[-j], R[j])) for j in range(3)]
        for i, j in product(range(3), repeat=2):
            assert difference(X[i], Y[j]) == mul(L[i-j], R[(i+j) % 3])
        assert phase(X, Y) == 2*det(*L)*det(*R)

    # The five finite sites of the p=5 example, with X sent to Y.
    X = [(2, 0, 1), (1, 2, 2), (1, 3, 2)]
    Y = [(2, 0, 4), (1, 1, 3), (1, 4, 3)]
    assert phase(X, Y) % 5 == 1
    for t in range(5):
        assert sorted(evaluate(x, t) % 5 for x in X) == sorted(evaluate(y, t) % 5 for y in Y)
    print("Three-row identities and five-site example verified")


def chart_family(name, u, v, w=0):
    """Rational parameters, coefficients (s,h1,h2,h3), and claimed phase."""
    if name == "H":
        a, b, c = u, v, w
        d, e = 2*a-c, Fraction(b, 2*b-1)
        h = (2*(a-c)*(b-1), 2*b, 1, 2*b-1)
        delta = 8*b*(a-c)*(b-1)
    elif name == "I":
        c, e = u, v
        L = c+(c-2)*e
        d = Fraction(c*c-e, L)
        a, b = d*e, d*e/c
        h = (e*(c-1)**3*(c-e), (c*c-e)*L, c*L*(c-e), L*(c-e))
        delta = 2*a*L*L*(c-e)**2*(c-1)**2
    elif name == "J":
        b, d = u, v
        R, T = b*d-2*d+1, b*d-2*b+1
        a, c, e = b*d, Fraction(d*(b-d), R), Fraction(b*(d-b), T)
        h = (d*(b-1)**3*(d-1), (b-d)*(b*d-1), b*R*(d-1), -T*(d-1))
        delta = 2*b*d*(b-1)**2*(d-1)**2*(b-d)*(b*d-1)
    else:
        assert name == "K"
        c, e = u, v
        a, b, d = 1+e-Fraction(e, c), 1+c-Fraction(c, e), c+e-c*e
        h = ((c-1)*(e-1)*(c-e), -c*e, -e, -c)
        delta = -4*c*e*h[0]
    return PREFIX + (a, b, c, d, e), h, delta


def witness(layout, points, h):
    def roots(i, j):
        x, y = (points[q] for q, index in enumerate(layout) if PERMS[index][i] == j)
        return (0, 1, 0) if x is None else (x*y, -x-y, 1)

    X = [tuple(h[i]*z for z in roots(i, 0)) for i in range(4)]
    Y = [(0, 0, 0)]
    for j in range(1, 4):
        Y.append(tuple(b+h[j]*z for b, z in zip(X[0], roots(0, j))))
    return X, Y


def check_identities():
    # D^2 times each residual has degree <=22, or <=8 for H.
    # D is nonzero on the entire grid. Repeated coordinates are fine.
    for name in "HIJK":
        grid = product(range(2, 11), repeat=3) if name == "H" else product(range(2, 25), repeat=2)
        for params in grid:
            points, h, delta = chart_family(name, *params)
            X, Y = witness(LAYOUTS[name], points, h)
            for t, index in zip(points, LAYOUTS[name]):
                for i, j in enumerate(PERMS[index]):
                    assert evaluate(X[i], t) == evaluate(Y[j], t)
            assert phase(X, Y) == delta
    print("All four rational identities verified by exact grid interpolation")


def necessary(a, b, c, d, z=1):
    """Two homogeneous necessary equations for each missing label.

    The four arguments divided by z are the four remaining affine
    coordinates in order. Keep solutions even if the new site collides.
    """
    yield "I", a*z-b*c, d*d*c + a*d*(c-2*z) - d*c*c + a*z*z
    yield "K", (a-z)*(b-z-c)+z*(c-z), z*(d-c)+c*(a-z)
    yield "Je", a*z-b*d, c*(b*d-2*d*z+z*z)-z*d*(b-d)
    yield "Ja", b*(a*c-2*c*z+z*z)-z*c*(a-c), d*(a*c-2*a*z+z*z)-z*a*(c-a)
    yield "Jd", c*((a+z)*b*b-2*z*a*b)-z*a*(b*b-z*a), d*(a-2*b+z)-z*a+b*b


def raw_hits(points, p):
    out = Counter()
    assert not harmonic_counts(points, p)
    for order in permutations(points):
        a, b, c, d = normalize(order, p)
        for name, f, g in necessary(a, b, c, d):
            if f % p == g % p == 0:
                out[name] += 1
    return out


def check_specializations():
    examples = {
        "H": ((12, 57, 76, 49, 30), 128, 1),
        "I": ((95, 4, 49, 66, 55), 16, 2),
        "J": ((72, 92, 33, 93, 11), 12, 1),
        "K": ((55, 70, 76, 12, 83), 192, 4),
    }
    for name, (values, expected, automorphisms) in examples.items():
        points = PREFIX + values
        assert classify(points, 101) == {name: expected}
        count = 0
        for triple in permutations(points, 3):
            order = triple + tuple(v for v in points if v not in triple)
            count += set(normalize(order, 101)) == set(values)
        assert count == automorphisms
    base = (1, 2, 3, 4, 6, 8, 24)
    assert classify(base + (12,), 31) == {"H": 128, "I": 16}
    assert not classify(base + (16,), 31)
    print("Eight-site order counts and automorphism groups verified")

    p = 10007
    assert all(p % k for k in range(2, 101))
    samples = {
        "I": (4356, 7320, 17, 9122, 29),
        "J": (2173, 41, 8555, 53, 8687),
        "K": (8858, 7954, 17, 9560, 29),
    }
    for name, count in {"I": 2, "Ja": 6, "Jd": 4, "Je": 4, "K": 24}.items():
        values = samples[name[0]]
        assert name[0] in charts(*values, p)
        points = PREFIX + values
        assert len(set(points)) == 8
        missing = {"Ja": 3, "Jd": 6}.get(name, 7)
        remaining = points[:missing]+points[missing+1:]
        assert raw_hits(remaining, p) == {name: count}
        assert classify(remaining, p) == {name: count}
    tangent = PREFIX + (24, 76, 96, 78)
    assert raw_hits(tangent, 101) == {"I": 4}
    assert classify(tangent, 101) == {"I67": 4}
    assert set(classify(PREFIX + (95, 82, 14, 96), 101)) == {"J67"}
    print("Five deletions and both double-root examples verified")

    first = (1, 36, 84, 87, 7, 59)
    assert "H" in classify(first + (3,), 101)
    assert not classify(first + (83,), 101)
    subgroup = {h for h in range(101) if pow(h, 5, 101) == 1}
    assert set(first+(3, 83)) <= subgroup | {3*h % 101 for h in subgroup}
    X = [(3*pow(h, -1, 101), 0, h) for h in subgroup]
    Y = [(0, h+3*pow(h, -1, 101), 0) for h in subgroup]
    assert phase(X, Y) % 101 == (-30) % 101
    for t in first+(3, 83):
        assert sorted(evaluate(x, t) % 101 for x in X) == sorted(evaluate(y, t) % 101 for y in Y)
    print("The four-versus-five example verified")


class Cyclo(tuple):
    """Integral basis 1, w, w^2, w^3 for the fifth cyclotomic ring."""
    def __new__(cls, value):
        if isinstance(value, int):
            value = (value, 0, 0, 0)
        return super().__new__(cls, value)

    def __add__(self, other):
        return Cyclo(x+y for x, y in zip(self, Cyclo(other)))

    __radd__ = __add__

    def __sub__(self, other):
        return Cyclo(x-y for x, y in zip(self, Cyclo(other)))

    @lru_cache(maxsize=50000)
    def __mul__(self, other):
        tmp = [0]*5
        for i, x in enumerate(self):
            for j, y in enumerate(Cyclo(other)):
                tmp[(i+j) % 5] += x*y
        return Cyclo(x-tmp[4] for x in tmp[:4])

    __rmul__ = __mul__

    @lru_cache(maxsize=30000)
    def norm(self):
        result = Cyclo(1)
        for k in range(1, 5):
            result *= sum(c*ROOTS[k*i % 5] for i, c in enumerate(self))
        assert result[1:] == (0, 0, 0) and result[0] >= 0
        return result[0]


ROOTS = tuple(Cyclo(int(i == j) for i in range(4)) for j in range(4)) + (Cyclo((-1,)*4),)


@lru_cache(maxsize=None)
def prime_factors(n):
    assert n > 0
    result = set()
    for p in (2, 5, 11, 31):
        if n % p == 0:
            result.add(p)
            while n % p == 0:
                n //= p
    assert n == 1
    return result


def check_pentagon():
    points = (None, Cyclo(0), *ROOTS)
    possible = defaultdict(set)
    forced = Counter()
    for q in combinations(points, 4):
        (n, z), = coordinates(q)
        for expression in (n+z, n-2*z, 2*n-z):
            possible["H"] |= prime_factors(expression.norm())

    for order in permutations(points):
        numerators, den = zip(*coordinates(order))
        z = prod(den)
        assert prime_factors(z.norm()) <= {5}
        a, b, c, d = (n*prod(den[:i]+den[i+1:]) for i, n in enumerate(numerators))
        for key, f, g in necessary(a, b, c, d, z):
            h = gcd(f.norm(), g.norm())
            if h:
                possible[key] |= prime_factors(h)
            else:
                assert key in ("Je", "Jd")
                if key == "Je":
                    assert b*(d-b)*z == d*(b*d-2*b*z+z*z)
                else:
                    assert a*z == b*d
                forced[key] += 1
    assert forced == {"Je": 40, "Jd": 40}
    assert possible == {
        "H": {5, 11, 31}, "I": {5, 11}, "K": {5, 11},
        "Ja": {5, 11}, "Jd": {2, 5, 11}, "Je": {5, 11},
    }
    print("Cyclotomic identities", dict(forced))
    for key, values in sorted(possible.items()):
        print("Prime divisors", key, sorted(values))
    for p in (11, 31):
        roots = tuple(i for i in range(1, p) if pow(i, 5, p) == 1)
        sample = (None, 1, 3, 5) if p == 11 else (None, 0, 1, 2)
        assert set(sample) <= {None, 0, *roots} and harmonic_counts(sample, p)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    verify_orbits()
    check_three()
    check_identities()
    check_specializations()
    check_pentagon()
    print("All certificates passed.")
