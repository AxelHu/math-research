"""Finite checks for preprint 246, four-disk graphs and short guards.

Run with Python 3.10 or later. All probability masses and Mobius matrices
are rational. Entropy comparisons use outward-rounded dyadic intervals.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def partial_injections(n):
    for k in range(n + 1):
        for domain in combinations(range(n), k):
            for image in permutations(range(n), k):
                yield tuple(zip(domain, image))


def prune(n, edges, d):
    """Test the strict density invariant for theta = 1/d."""
    vertices = set(range(n))
    while True:
        check(vertices and d * len(edges) > (d + 1) * len(vertices),
              "strict excess lost")
        degrees = Counter(v for edge in edges for v in edge)
        low = {v for v in vertices if degrees[v] < 2}
        if low:
            delete = {min(low)}
        else:
            twos = {v for v in vertices if degrees[v] == 2}
            delete = set()
            while twos:
                component = {twos.pop()}
                while True:
                    extra = {v for edge in edges if component.intersection(edge)
                             for v in edge if v in twos}
                    if not extra:
                        break
                    component.update(extra)
                    twos.difference_update(extra)
                joins_rest = any((x in component) != (y in component)
                                 for x, y in edges)
                if not joins_rest or len(component) >= d:
                    delete = component
                    break
        if not delete:
            break
        vertices.difference_update(delete)
        edges = tuple(e for e in edges if delete.isdisjoint(e))

    # Orient each occurrence separately, including both ends of a loop.
    outgoing = defaultdict(list)
    for index, (v, w) in enumerate(edges):
        outgoing[v].append((2 * index, w))
        outgoing[w].append((2 * index + 1, v))
    check(all(len(outgoing[v]) >= 2 for v in vertices), "isolated leaf")
    # A run of d degree-two departures would allow d-1 transitions.
    states = [(v, -1) for v in vertices if len(outgoing[v]) == 2]
    for _ in range(d - 1):
        states = [(w, h ^ 1) for v, forbidden in states
                  for h, w in outgoing[v]
                  if h != forbidden and len(outgoing[w]) == 2]
    check(not states, "long run of degree-two vertices")


def graphs():
    pairs = tests = 0
    for n in range(1, 5):
        functions = list(partial_injections(n))
        for first, second in product(functions, repeat=2):
            pairs += 1
            edges = first + second
            for d in (2, 3, 4, 5):
                if d * len(edges) > (d + 1) * n:
                    prune(n, edges, d)
                    tests += 1
    print("ordered graph presentations", pairs, "strict excess tests", tests)


def compose(a, b):
    return tuple(sum(a[2 * i + k] * b[2 * k + j] for k in range(2))
                 for i, j in product(range(2), repeat=2))


def loops():
    checks = 0
    for r, e, t in product((1, 3), (F(1, 101), F(1, 1000)),
                           (F(1, 10000), F(-1, 100000))):
        coefficient = r * r - e
        forward = (r, coefficient, 1, r)
        reverse = (-r, coefficient, 1, -r)
        perturbation = (1, t * coefficient, t, 1)
        check(compose(forward, reverse) == (-e, 0, 0, -e), "inverse branch")
        for action in (forward, reverse):
            check(compose(action, perturbation) == compose(perturbation, action),
                  "commuting perturbation")
            check(6 * abs(t) < 1 and t * coefficient != 0, "nonzero motion")
            checks += 1
        nearest = F(19, 10)
        check(e / nearest < F(1, 10) and e / nearest**2 < 1, "disk constants")
    print("exact matrix commutations", checks)


# An enclosure for log_2(1/p), in units of 2^-52.
UNIT = 2**52


def log_bounds(x):
    """Natural log for 1 <= x <= 2 by the odd power series."""
    check(1 <= x <= 2, "log reduction")
    z = (x - 1) / (x + 1)
    terms = 21
    lower = 2 * sum(z**(2 * j + 1) / (2 * j + 1) for j in range(terms))
    return lower, lower + 2 * z**(2 * terms + 1) / ((2 * terms + 1) * (1 - z*z))


LN2 = log_bounds(F(2))


@lru_cache(maxsize=None)
def information(p):
    check(0 < p <= 1, "probability outside the unit interval")
    x = 1 / p
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    lo, hi = log_bounds(x / 2**k)
    return int((k + lo / LN2[1]) * UNIT), int((k + hi / LN2[0]) * UNIT) + 1


def conditional_entropy(rows, value, given):
    total, joint = Counter(), Counter()
    for row, mass in rows.items():
        key = given(row)
        total[key] += mass
        joint[key, value(row)] += mass
    check(sum(total.values()) == 1, "unnormalized table")
    low = high = F(0)
    for (key, _), mass in joint.items():
        left, right = information(mass / total[key])
        low += mass * left / UNIT
        high += mass * right / UNIT
    return low, high


def labels(x):
    return tuple(min(i, 2) for i in x)


def coarse(x):
    return tuple(v // 2 for v in labels(x))


def report(x, g):
    return tuple(v if bit else -1 for v, bit in zip(labels(x), g))


def posterior_test(weights, length, base, independent):
    # The guard is compressed to the indicator of at least one success.
    # A coordinate is erased with probability base^(-length).
    erase = F(1, base**length)
    fillings = {g: erase**g.count(0) * (1 - erase)**g.count(1)
                for g in product(range(2), repeat=2)}
    prior = {x: F(w, sum(weights.values())) for x, w in weights.items()}
    for x, y in product(prior, repeat=2):
        if coarse(x) == coarse(y):
            d = sum(a != b for a, b in zip(labels(x), labels(y)))
            collision = sum(p for g, p in fillings.items()
                            if report(x, g) == report(y, g))
            check(collision == erase**d, "fixed-pair event")

    cells = defaultdict(list)
    for x in prior:
        for g in fillings:
            cells[coarse(x), g, report(x, g)].append(x)
    rows = {}
    mismatch = F(0)
    for (q, g, z), cell in cells.items():
        normalizer = sum(prior[x] for x in cell)
        for x, y in product(cell, repeat=2):
            mass = fillings[g] * prior[x] * prior[y] / normalizer
            rows[q, g, z, x, y] = mass
            mismatch += mass * sum(a != b for a, b in zip(labels(x), labels(y)))

    h_g = conditional_entropy(rows, lambda r: r[1], lambda r: r[0])
    h_pair = conditional_entropy(rows, lambda r: r[1], lambda r: (r[0], r[3:]))
    h_z = conditional_entropy(rows, lambda r: r[2], lambda r: r[:2])
    h_v = conditional_entropy(rows, lambda r: labels(r[3]), lambda r: r[:2])
    check(h_g[0] - h_pair[1] >= length * mismatch, "posterior lower bound")
    check(h_g[1] - h_pair[0] <= h_z[0], "posterior upper bound")

    # n=2, M=2. Determine the number of genuine splits on the marginal laws.
    splits = sum(any(len({labels(x)[i] for x in prior if coarse(x)[i] == q}) > 1
                     for q in range(2)) for i in range(2))
    a, n = 3, 2
    error = F(information(F(2**(a*n), 2**(a*n) + 1))[0], UNIT)
    check(h_v[1] <= (1 + F((a + 1) * n, length)) * h_z[0] + splits * error,
          "bound without a lower mass assumption")
    if independent:
        b0 = 3
        for i in range(2):
            marginal = Counter()
            for x, p in prior.items():
                marginal[x[i]] += p
            check(min(marginal.values()) >= F(1, 2**(b0*n)), "atom bound")
        factor = 1 + F((b0 + 2 + 1) * n, length)
        check(h_z[0] * factor >= (1 - F(1, 2**n)) * h_v[1], "relative estimate")
    return len(rows)


def probabilities():
    tables, samples = 0, 0
    independent = {(i, j): (i + 1) * (5 - j) for i, j in product(range(4), repeat=2)}
    correlated = {(i, j): 1 + (3 * i + j) % 7
                  for i, j in product(range(4), repeat=2) if (i + j) % 3 != 0}
    single_split = {(0, 2): 1, (1, 2): 10**5, (2, 2): 7, (3, 3): 3}
    for length, base in product((1, 2, 3, 8), (2, 3)):
        for law in (independent, correlated, single_split):
            samples += posterior_test(law, length, base, law is independent)
            tables += 1
    print("posterior tables", tables, "positive joint atoms", samples)


if __name__ == "__main__":
    graphs()
    loops()
    probabilities()
