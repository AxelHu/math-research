"""Odd K groups of split crossed products, and finite inversion.

Run python3 tools/odd_layers.py (Python 3.10+). The input consists of
compressed invariant factors and an optional rank bound. The forward calculation
uses ordered commuting pairs on the defect group and exact cyclic
character arithmetic. No character table,
polynomial interpolation library or floating point arithmetic is needed.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd

from witt_layers import ray_layers


def exact(n, d):
    q, r = divmod(n, d)
    assert not r
    return q


def valuation(n, p):
    assert n > 0
    i = 0
    while n % p == 0:
        i += 1
        n //= p
    return i


def field(q):
    p = next(i for i in range(2, q + 1) if q % i == 0)
    f = valuation(q, p)
    assert p**f == q
    return p, f


def expanded_invariant_counts(free, simples, p, widths):
    """Invariant factors, starting with the largest, in runs (order, repeat)."""
    assert all(a >= b for a, b in zip(widths, widths[1:]))
    split = sorted({0, simples, *widths})
    runs = []
    for i, j in zip(split, split[1:]):
        modulus = (free if i < simples else 1) * p ** sum(i < w for w in widths)
        if modulus != 1:
            runs.append((modulus, j - i))
    return tuple(runs)


@cache
def average_roots(m):
    # The normalized field trace of each root of unity; use Ramanujan sums.
    primitive = [a for a in range(m) if gcd(a, m) == 1]
    table = []
    for b in range(m):
        # In the orbit sum each primitive root of order m/gcd(m,b) occurs equally.
        d = m // gcd(m, b)
        # Evaluate the Möbius function by the multiplicative rule.
        mu = 1
        t = d
        for ell in range(2, d + 1):
            if t % ell == 0:
                t //= ell
                mu *= -1
                if t % ell == 0:
                    mu = 0
                    break
        phi = sum(gcd(a, d) == 1 for a in range(d))
        table.append(mu * exact(len(primitive), phi))
    return len(primitive), table


@cache
def coefficients(m, spectrum, phase, size):
    """Normalized traces of the Molien terms, times phi(m).
    The input lists root exponents on the space after removing a fixed line.
    """
    _, trace = average_roots(m)
    exterior = [Counter({phase: 1})]
    for eigen in spectrum:
        exterior.append(Counter())
        for i in reversed(range(len(exterior) - 1)):
            for a, b in exterior[i].items():
                exterior[i + 1][(a + eigen) % m] += b
    terms = exterior[::2]
    assert len(terms) <= size
    terms.extend(Counter() for _ in range(size - len(terms)))
    for eigen in (0, 0, *spectrum):
        for i in range(1, size):
            for a, b in terms[i - 1].items():
                terms[i][(a + eigen) % m] += b
    return tuple(sum(c * trace[a] for a, c in term.items()) for term in terms)


def forward(p, f, E, m, inventory, size):
    """inventory entries give multiplicity, commutator phase exponent,
    and simultaneous eigenlines (cyclic height, first and second exponents).
    One line is supplied for each Frobenius conjugate.
    """
    q = p**f
    assert (q - 1) % m == 0
    den, trace = average_roots(m)
    simples = exact(sum(c * trace[z] for c, z, _ in inventory), den * E)
    a = max((e for _, _, items in inventory for e, _, _ in items), default=0)
    rows = []
    for h in range(1, a + 1):
        data = Counter()
        for count, phase, items in inventory:
            common = [e - h + 1 for e, x, y in items if x == y == 0 and e >= h]
            if not common:
                continue
            coefficient = p ** sum(common) - p ** (sum(common) - len(common))
            eigen = sorted(y for e, x, y in items if x == 0 and e >= h)
            eigen.remove(0)
            data[tuple(eigen), phase] += count * coefficient
        row = [0] * size
        for (spectrum, phase), weight in data.items():
            terms = coefficients(m, spectrum, phase, size)
            for j, t in enumerate(terms):
                row[j] += weight * t
        row = [exact(t * f, den * E) for t in row]
        assert row[0] > 0 and all(v >= (j + 1) * row[0] for j, v in enumerate(row))
        rows.append(row)
    groups = []
    for j in range(size):
        groups.append(
            expanded_invariant_counts(q ** (j + 1) - 1, simples, p, [r[j] for r in rows])
        )
    return groups, simples


def expt(group):
    return group[0][0] if group else 1


def count_width(group, ph):
    return sum(b for v, b in group if v % ph == 0)


def window(m, bound):
    return max(2, m * max(bound - 1, 0) + 1)


def certify(groups, h=1):
    """Four normalized widths give an upper bound without any rank information."""
    q = exact(expt(groups[1]), expt(groups[0])) - 1
    p, f = field(q)
    m = q - 1
    if expt(groups[0]) % p**h:
        return 0
    assert len(groups) >= q

    def delta(j):
        current = count_width(groups[j], p**h)
        previous = count_width(groups[j - 1], p**h) if j else 0
        return exact(current - previous, f)

    estimate = 1 + delta(m) - delta(m // 2)
    assert estimate > 0
    return estimate


def numerator(samples, m, bound):
    """First remove the two fixed factors. All degrees above m(R-1) vanish."""
    assert bound >= 1
    size = (bound - 1) * m + 1
    assert len(samples) >= size
    values = [0, 0, *samples]
    b = [c - 2 * y + x for x, y, c in zip(values, values[1:], values[2:])]
    assert min(b) >= 0
    num = [0] * len(samples)
    for i in range(bound):
        scale = (-1) ** i * comb(bound - 1, i)
        for j in range(i * m, len(samples)):
            num[j] += scale * b[j - i * m]
    assert not any(num[size:])
    return num[:size]


def pole(samples, m, bound):
    num = numerator(samples, m, bound)
    for i in range(bound):
        c = sum(jc * comb(j, i) for j, jc in enumerate(num) if j >= i)
        if c:
            return bound - i, Fraction((-1) ** i * c, m ** (bound - 1))
    raise ValueError("empty or inconsistent layer")


def reconstruct(groups, bound=None):
    q = exact(expt(groups[1]), expt(groups[0])) - 1
    p, f = field(q)
    simples = sum(b for v, b in groups[1] if v % (q * q - 1) == 0)
    assert simples > 0
    a = valuation(expt(groups[0]), p)
    if bound is None:
        bound = certify(groups)
    assert len(groups) >= window(q - 1, bound)
    ranks = []
    leading = []
    for h in range(1, a + 1):
        samples = [count_width(g, p**h) for g in groups]
        r, c = pole(samples, q - 1, bound)
        assert r >= 1 and c > 0
        ranks.append(r)
        leading.append(c)
    heights = tuple(sum(r >= i for r in ranks) for i in range(1, 1 + max(ranks, default=0)))
    ratios = []
    for j, (d, c) in enumerate(zip(ranks, leading)):
        order = p ** sum(ranks[j:])
        ratios.append(c / (f * 2 ** max(0, d - 2) * (order - order // p**d)))
    E = 1 / ratios[0] if heights else Fraction(1)
    assert E.denominator == 1
    return q, simples, heights, int(E), tuple(ratios)


def diagonal(p, ell, lines, twist):
    """C_ell^2 on a list of (height, character) pairs, Frobenius closed."""
    elements = tuple(product(range(ell), repeat=2))

    def at(line, x):
        return (x[0] * line[0] + x[1] * line[1]) % ell

    assert Counter((d, (p * a % ell, p * b % ell)) for d, (a, b) in lines) == Counter(lines)
    for x in elements[1:]:
        assert any(at(line, x) for _, line in lines)
    for x, y in product(elements, repeat=2):
        phase = twist * (x[0] * y[1] - x[1] * y[0]) % ell
        yield 1, phase, tuple((d, at(v, x), at(v, y)) for d, v in lines)


def binary():
    """Both order-9408 examples. Exponents are measured in twenty-first roots."""
    lines = [(1, (i, 0)) for i in (1, 2, 4)] + [(1, (0, i)) for i in (1, 2, 4)]
    for c, z, items in diagonal(2, 7, lines, 0):
        yield c, z, tuple((d, 3 * x, 3 * y) for d, x, y in items)
    for x, y in product(range(3), repeat=2):
        if (x, y) != (0, 0):
            yield 49, 0, tuple((1, (7 * i * x) % 21, (7 * i * y) % 21) for i in (0, 1, 2) * 2)


def symmetric():
    """The six permutations of three equal cyclic factors, exponent 6."""
    yield 1, 0, ((2, 0, 0),) * 3
    for n, weights, count in [(2, (0, 0, 3), 3), (3, (0, 2, 4), 1)]:
        for x, y in product(range(n), repeat=2):
            if (x, y) != (0, 0):
                yield count, 0, tuple((2, (x * a) % 6, (y * a) % 6) for a in weights)


def independent_checks():
    # Compare the identity action to the direct ray enumeration for truncated rings.
    count = 0
    for p in (2, 3, 5):
        for heights in [(1,), (2,), (3,), (1, 1), (2, 1), (1, 1, 1)]:
            groups, _ = forward(p, 1, 1, 1, [(1, 0, tuple((h, 0, 0) for h in heights))], 4)
            original = ray_layers(tuple(p**h for h in heights), p, 7)
            for j, g in enumerate(groups):
                for h in range(1, max(heights) + 2):
                    assert sum(r for k, r in g if k % p**h == 0) == original[h - 1, 2 * j + 1]
                    count += 1
    print(count, "widths checked from the truncated-ring weights")


def run():
    independent_checks()
    cases = []

    def check(name, p, f, e, m, heights, inv, show=False):
        inv = list(inv)
        R = max(1, len(heights) + 1)
        size = max(2, (R + 1) * (p**f - 1))
        groups, simples = forward(p, f, e, m, list(inv), size)
        m0 = p**f - 1
        cut = window(m0, R)
        recovered = reconstruct(groups[:cut], R)
        assert reconstruct(groups, R) == recovered
        cert = certify(groups)
        assert cert >= len(heights)
        if p**f <= 3:
            a = exact(count_width(groups[0], p), f)
            small = f * ((1 + a).bit_length() - 1)
            assert small >= len(heights)
            short = window(m0, small)
            data = forward(p, f, e, m, inv, short)[0] if short > size else groups[:short]
            assert reconstruct(data, small) == recovered
            print(name, "small field window", short, "bound", small)
        for h in range(1, max(heights, default=0) + 2):
            r = sum(d >= h for d in heights)
            assert certify(groups, h) >= r
            if r:
                assert pole([count_width(g, p**h) for g in groups], m0, r)[0] == r
        # Use only the automatically determined window in the small cases.
        auto = max(2, p**f if heights else 2, window(m0, cert))
        if auto <= 180:
            more = forward(p, f, e, m, list(inv), auto)[0] if auto > size else groups[:auto]
            assert reconstruct(more) == recovered
        assert recovered[:4] == (p**f, simples, tuple(sorted(heights, reverse=True)), e)
        print(
            name,
            "window",
            cut,
            "rank bound",
            R,
            "certificate",
            cert,
            "automatic",
            auto if auto <= 180 else "bound only",
            "recovered",
            recovered,
        )
        if show:
            print("First six odd groups", *groups[:6])
        cases.append(name)
        return groups

    check("zero", 2, 1, 1, 1, [], [(1, 0, ())])
    check("cyclic", 3, 1, 1, 1, [3], [(1, 0, ((3, 0, 0),))])
    check("2-group", 2, 1, 1, 1, [4, 3, 2, 1], [(1, 0, tuple((d, 0, 0) for d in range(1, 5)))])
    for p, f in [(2, 2), (5, 2), (7, 1)]:
        for d in [1, 2, 3]:
            weights = [(d, (1, 0)), (1, (0, 1)), (d, (1, 1))]
            if p % 3 == 2:
                weights += [(h, (2 * x, 2 * y)) for h, (x, y) in weights]
            results = []
            for t in range(3):
                results.append(
                    check(
                        f"ternary-{p}-{d}-{t}",
                        p,
                        f,
                        9,
                        3,
                        [h for h, _ in weights],
                        diagonal(p, 3, weights, t),
                    )
                )
            assert results[1] == results[2] and results[0] != results[1]
    for t in [0, 1]:
        current = check(
            "inversion" + str(t),
            3,
            1 + t,
            4,
            2,
            [2, 1],
            diagonal(3, 2, [(2, (1, 0)), (1, (0, 1))], t),
            True,
        )
        if t == 0:
            for power in (3, 9):
                widths = [count_width(g, power) for g in current]
                print("inversion widths", widths, "numerator", numerator(widths, 2, 3))
    check("S3", 7, 1, 6, 6, [2, 2, 2], symmetric())
    check("orders-9408", 2, 6, 147, 21, [1] * 6, binary(), True)
    print(len(cases), "finite reconstructions")


if __name__ == "__main__":
    run()
