"""Finite certificates for site symmetries of permutation tests.

Requires Python 3.9+ with assertions and a C++20 compiler. No Python
package outside the standard library is required.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import permutations, product
from math import comb
from pathlib import Path
import os
import subprocess
import tempfile

SEED = "0123 0231 0312 1302 3012 1230 3021 2013 2301 1230 2103 3120"
SEED = tuple(tuple(map(int, s)) for s in SEED.split())


def compile_catalogs(target):
    base = Path(__file__).resolve().parent
    tasks = [
        ("twelve_sites", None),
        ("twenty_sites", None),
        ("quintic_census", 59),
        ("quintic_census", 139),
    ]
    for source, prime in tasks:
        name = source if prime is None else f"{source}_{prime}"
        flags = [] if prime is None else [f"-DPRIME={prime}"]
        binary = target / name
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-std=c++20",
                "-O3",
                *flags,
                str(base / ("high_degree_" + source + ".cpp")),
                "-o",
                str(binary),
            ],
            check=True,
        )
        with (target / (name + ".dat")).open("wb") as stream:
            subprocess.run([binary], check=True, stdout=stream)


def full_column_rank(rows, p, width):
    pivots = {}
    for row in rows:
        for j in range(width):
            value = row[j] % p
            if not value:
                continue
            if j not in pivots:
                scale = pow(value, -1, p)
                pivots[j] = [scale * x % p for x in row]
                if len(pivots) == width:
                    return True
                break
            row = [(x - value * y) % p for x, y in zip(row, pivots[j])]
    return False


def layout(pattern):
    """Recover the output-to-input permutations from a square of masks."""
    for k in range(12):
        pi = tuple(
            next(i for i in range(4) if (pattern[4 * i + j] >> k) & 1) for j in range(4)
        )
        assert sorted(pi) == list(range(4))
        yield pi


def points12(p):
    """Use w=(h+i)/2 with h^2=3, i^2=-1 and w=(t+i)/(t-i)."""
    h = next(t for t in range(p) if (t * t - 3) % p == 0)
    a, b = h * pow(2, -1, p) % p, pow(2, -1, p)
    u, v = 1, 0
    sites = []
    for _ in range(12):
        sites.append(p if u == 1 else v * pow(1 - u, -1, p) % p)
        u, v = (u * a - v * b) % p, (v * a + u * b) % p
    assert (u, v) == (1, 0) and len(set(sites)) == 12
    return sites


def cubic_equations(pattern, p):
    # Input 0 fixed at zero. Unknowns are three inputs and all four outputs.
    for pi, t in zip(layout(pattern), points12(p)):
        x = [1, t, t * t % p, t**3 % p] if t != p else [0, 0, 0, 1]
        for j, r in enumerate(pi):
            row = [0] * 28
            if r:
                row[(r - 1) * 4 : r * 4] = x
            row[(j + 3) * 4 : (j + 4) * 4] = [-a for a in x]
            yield row


def stabilizer():
    def inv(f):
        return tuple(f.index(i) for i in range(4))

    def compose(f, g):
        return tuple(f[i] for i in g)

    result = []
    for direction, shift, swap in product((1, -1), range(12), (False, True)):
        targets = [SEED[(direction * j + shift) % 12] for j in range(12)]
        if swap:
            targets = [inv(x) for x in targets]
        for left in permutations(range(4)):
            right = compose(compose(inv(SEED[0]), inv(left)), targets[0])
            if [compose(compose(left, x), right) for x in SEED] == targets:
                result.append((direction, shift, swap, left, right))
    assert len(result) == 2 and result[1][:3] == (-1, 2, True)
    return result


def check_cubics(path):
    catalogs = defaultdict(set)
    for line in path.read_text().splitlines():
        p, *blocks = map(int, line.split())
        assert len(blocks) == 16
        for k in range(4):
            for masks in (blocks[4 * k : 4 * k + 4], blocks[k::4]):
                assert all(bin(m).count("1") == 3 for m in masks)
                assert sum(masks) == 4095
        catalogs[p].add(tuple(blocks))
    generic = catalogs.pop(0)
    assert len(generic) == 7 and len(catalogs) == 19
    genuine = [tuple(layout(t)) for t in generic if max(Counter(layout(t)).values()) < 3]
    assert genuine == [SEED]
    print("Universal coplanarity classes", len(generic), "seed stabilizer", stabilizer())
    extras = {}
    for p, patterns in sorted(catalogs.items()):
        assert generic <= patterns
        for t in patterns - generic:
            assert full_column_rank(cubic_equations(t, p), p, 28)
        if len(patterns) > 7:
            extras[p] = len(patterns) - 7
    assert extras == {59: 4, 83: 24, 107: 12, 131: 28, 179: 4, 227: 8, 251: 8, 443: 4}
    print("Full-rank extra cubic systems", sum(extras.values()), extras)


def evaluate(row, t, p):
    return row[-1] if t == p else sum(x * pow(t, i, p) for i, x in enumerate(row)) % p


def read_pair(line):
    assert line[:2] == "M "
    coefficients = list(map(int, line[2:].rstrip(",").split(",")))
    assert len(coefficients) == 48
    rows = [coefficients[i : i + 6] for i in range(0, 48, 6)]
    seq = []
    for t in range(20):
        values = [evaluate(f, t, 19) for f in rows]
        assert len(set(values[:4])) == 4 and sorted(values[:4]) == sorted(values[4:])
        seq.append(tuple(values[:4].index(x) for x in values[4:]))
    return rows, seq


def orderings():
    # i^2=-1 over F_19. Start from any primitive twentieth root u+i v.
    def cycle(a, b):
        u, v = 1, 0
        out = []
        while not out or (u, v) != (1, 0):
            out.append(19 if u == 1 else v * pow(1 - u, -1, 19) % 19)
            u, v = (u * a - v * b) % 19, (u * b + v * a) % 19
        return out

    seq = next(
        c
        for a, b in product(range(19), repeat=2)
        if (a * a + b * b) % 19 == 1 and len(c := cycle(a, b)) == 20
    )
    # A rotation moves the pole of any projectivity to the first position.
    # The residual inversion swaps the two adjacent positions.
    for a in range(1, 19):
        for b in range(19):
            sites = [19] + [(a * t + b) % 19 for t in seq[1:]]
            if sites[1] < sites[-1]:
                yield sites


def lagrange(xs, t, p):
    for i, u in enumerate(xs):
        value = 1
        for j, v in enumerate(xs):
            if i != j:
                value = value * (t - v) * pow(u - v, -1, p) % p
        yield value


def quintic_equations(seq, xs, weights):
    # The image of input zero specifies five distinct roots for each output.
    # Use one unknown leading coefficient per output. The other inputs are
    # fixed by interpolation at the first six sites.
    p = 41
    inverse = [[pi.index(i) for i in range(4)] for pi in seq]
    values = []
    for j in range(4):
        roots = [x for x, pi in zip(xs, seq) if pi[j] == 0]
        assert len(roots) == 5
        col = []
        for t in xs:
            v = 1
            for s in roots:
                v = v * (t - s) % p
            col.append(v)
        values.append(col)
    for t in range(6, 20):
        for i in range(1, 4):
            row = [0] * 4
            j = inverse[t][i]
            row[j] = values[j][t]
            for k, v in enumerate(weights[t - 6]):
                j = inverse[k][i]
                row[j] -= v * values[j][k]
            yield row


def check_quintics(path):
    p = 41
    z = next(
        t
        for t in range(1, p)
        if pow(t, 20, p) == 1 and pow(t, 10, p) != 1 and pow(t, 4, p) != 1
    )
    xs = [pow(z, k, p) for k in range(20)]
    weights = [list(lagrange(xs[:6], t, p)) for t in xs[6:]]
    orders = list(orderings())
    assert len(orders) == 171
    count, repeated, tested = 0, 0, 0
    for line in path.read_text().splitlines():
        rows, seq = read_pair(line)
        count += 1
        if max(Counter(seq).values()) == 5:
            repeated += 1
            continue
        for a in orders:
            candidate = [seq[t] for t in a]
            assert full_column_rank(quintic_equations(candidate, xs, weights), p, 4)
            tested += 1
    assert (count, repeated, tested) == (146, 6, 23940)
    print(
        "Quintic pairs",
        count,
        "discarded for repetition",
        repeated,
        "systems of full rank over F_41",
        tested,
    )


def check_small_prime(path, p):
    """Independently check the sites, every completed pair and the repetition barrier."""
    lines = path.read_text().splitlines()
    sites = list(map(int, lines[0].split()[1:]))
    assert sites[0] == p and len(set(sites)) == len(sites) == 20

    # The Cayley value (t+i)/(t-i) is (t^2-1 + 2ti)/(t^2+1).
    def cayley(t):
        if t == p:
            return (1, 0)
        k = pow(t * t + 1, -1, p)
        return ((t * t - 1) * k % p, 2 * t * k % p)

    a, b = cayley(sites[1])
    u, v = 1, 0
    for t in sites:
        assert cayley(t) == (u, v)
        u, v = (u * a - v * b) % p, (u * b + v * a) % p
    assert (u, v) == (1, 0)
    expected = {59: (67357552, 1808602, 1072, 168), 139: (160384144, 3706, 1242, 408)}
    counts = tuple(map(int, lines[-1].split()[1:]))
    assert counts == expected[p]
    assert len(set(lines[1:-1])) == len(lines) - 2 == counts[-1]
    for line in lines[1:-1]:
        data = list(map(int, line[2:].rstrip(",").split(",")))
        assert len(data) == 48
        rows = [data[i : i + 6] for i in range(0, 48, 6)]
        seq = []
        for t in sites:
            values = [evaluate(row, t, p) for row in rows]
            assert len(set(values[:4])) == 4
            assert sorted(values[:4]) == sorted(values[4:])
            seq.append(tuple(values[:4].index(x) for x in values[4:]))
        assert max(Counter(seq).values()) == 5
    print("Direct quintic census at", p, counts, "all completed pairs excluded by repetition")


def check_norm_bound():
    """Eight times the mean squared absolute value of each quintic coefficient."""
    from itertools import combinations
    from math import gcd

    trace = {1: 0, 2: 2, 4: -2, 5: 0, 10: -8, 20: 8}
    maxima = [0, 0, 0]
    for roots in combinations(range(20), 5):
        for degree in range(3):
            terms = [sum(c) for c in combinations(roots, degree)]
            squared = sum(trace[gcd(u - v, 20)] for u in terms for v in terms)
            maxima[degree] = max(maxima[degree], squared)
    assert maxima == [8, 48, 160]
    print("Quintic coefficient bounds", maxima)


def check_coefficients():
    # Independent comparison of the coefficient sum and recurrence.
    from fractions import Fraction

    def choose(n, k):
        return comb(n, k) if 0 <= k <= n else 0

    for d in range(1, 36):
        eta = Fraction(1)
        for index in range(1, d + 1):
            i = index - 1
            eta *= Fraction(-(2 * i + 1) * (2 * d - i), (2 * d - 2 * i - 1) * (3 * d - i))
            direct = sum(
                (-1) ** j
                * comb(2 * index, j)
                * choose(3 * d - 2 * index, d - j)
                * choose(3 * d - 2 * index, d - 2 * index + j)
                for j in range(2 * index + 1)
            )
            assert eta == Fraction(
                direct * comb(3 * d, 2 * index), comb(3 * d, d) ** 2 * comb(2 * d, 2 * index)
            )
    for d, expected in [(1, []), (5, []), (7, [6]), (9, []), (11, [])]:
        p = 12 * d - 1
        eta = 1
        misses = []
        for i in range(d):
            eta = (
                -(2 * i + 1)
                * (2 * d - i)
                * eta
                * pow((2 * d - 2 * i - 1) * (3 * d - i), -1, p)
                % p
            )
            if eta == 1:
                misses.append(i + 1)
        assert misses == expected
        rank = sum(6 * d - 4 * index + 1 for index in range(1, d + 1) if index not in misses)
        print(
            "p",
            p,
            "d",
            d,
            "missed index among 1..d",
            misses,
            "rank",
            rank,
            "quotient",
            comb(3 * d, 2),
        )


def check_seed():
    """Reconstruct all rows over Z[w] in the basis 1,w,w^2,w^3."""
    zero = (0, 0, 0, 0)
    one = (1, 0, 0, 0)
    w = (0, 1, 0, 0)

    def plus(*args):
        return tuple(map(sum, zip(*args)))

    def scale(n, x):
        return tuple(n * a for a in x)

    def times(x, y):
        z = [0] * 7
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i + j] += a * b
        for j in range(6, 3, -1):
            z[j - 2] += z[j]
            z[j - 4] -= z[j]
        return tuple(z[:4])

    powers = [one]
    for _ in range(12):
        powers.append(times(powers[-1], w))
    assert powers[12] == one and len(set(powers[:12])) == 12

    def cubic(i, j):
        coeff = [one]
        for pi, r in zip(SEED, powers):
            if pi[j] == i:
                coeff = [
                    plus(a, scale(-1, times(b, r)))
                    for a, b in zip([zero] + coeff, coeff + [zero])
                ]
        assert len(coeff) == 4
        return coeff

    gamma = [(3, 0, 0, 0), (-2, -3, 1, 3), (-2, 0, 4, 3), (3, 3, 3, 0)]
    rho = [(-3, 0, 0, 0), (-6, -3, 3, 3), (1, 3, 1, 0), (-2, 0, 4, 3)]
    Y = [[times(gamma[j], v) for v in cubic(0, j)] for j in range(4)]
    X = [[plus(x, times(rho[i], v)) for x, v in zip(Y[0], cubic(i, 0))] for i in range(4)]
    for i, j in product(range(4), repeat=2):
        weight = plus(gamma[0], rho[i], scale(-1, gamma[j]))
        assert [plus(x, scale(-1, y)) for x, y in zip(X[i], Y[j])] == [
            times(weight, v) for v in cubic(i, j)
        ]
    a = scale(18, times(plus(one, w), plus(one, w)))
    b = times(a, powers[4])
    expected = [
        [zero, zero, a, zero],
        [zero, scale(-2, a), zero, b],
        [a, zero, scale(-2, b), zero],
        [zero, b, zero, zero],
    ]
    for i, j in product(range(4), repeat=2):
        diff = plus(
            *(times(row[i], row[j]) for row in X),
            *(scale(-1, times(row[i], row[j])) for row in Y),
        )
        assert diff == expected[i][j]
    print("Cyclotomic coefficient identities verified")


def check_examples():
    pairs = {
        19: (
            [
                [0, 0, 0, 0, 0, 0],
                [1, 2, 0, 0, 0, 1],
                [3, 14, 10, 10, 12, 6],
                [7, 6, 5, 16, 1, 14],
            ],
            [
                [0, 1, 3, 13, 15, 6],
                [7, 13, 11, 12, 17, 14],
                [1, 5, 9, 9, 5, 1],
                [3, 3, 11, 11, 14, 0],
            ],
            [14, 15],
        ),
        29: (
            [
                [0, 0, 0, 0],
                [4, 1, 0, 1],
                [1, 1, 27, 24],
                [6, 24, 13, 13],
                [8, 4, 21, 18],
                [14, 12, 11, 22],
                [16, 28, 18, 21],
                [18, 13, 7, 6],
                [21, 19, 28, 7],
                [22, 17, 20, 4],
            ],
            [
                [0, 16, 1, 0],
                [22, 1, 17, 18],
                [6, 1, 13, 7],
                [21, 10, 27, 6],
                [8, 7, 15, 24],
                [14, 9, 15, 13],
                [16, 22, 4, 21],
                [4, 3, 15, 22],
                [1, 10, 15, 4],
                [18, 11, 23, 1],
            ],
            [2],
        ),
    }
    for p, (X, Y, expected) in pairs.items():
        e = len(X[0]) - 1
        assert e * len(X) == p + 1 and len(X) == len(Y)
        for t in range(p + 1):
            left = sorted(evaluate(row, t, p) for row in X)
            right = sorted(evaluate(row, t, p) for row in Y)
            assert left == right and len(set(left)) == len(X)
        gaps = []
        for j in range(2, e + 1, 2):
            gaps.append(
                sum(
                    (-1) ** i
                    * comb(j, i)
                    * (x[i] * x[j - i] - y[i] * y[j - i])
                    * pow(comb(e, i) * comb(e, j - i), -1, p)
                    for i in range(j + 1)
                    for x, y in zip(X, Y)
                )
                % p
            )
        assert gaps == expected
        print("Example", p, "gaps", gaps)


def main():
    parser = ArgumentParser()
    parser.add_argument("--data", type=Path, help="use existing C++ outputs")
    options = parser.parse_args()
    if not __debug__:
        raise RuntimeError("checks require Python assertions")
    check_seed()
    check_examples()
    check_coefficients()
    check_norm_bound()
    with tempfile.TemporaryDirectory() as tmp:
        root = options.data
        if root is None:
            root = Path(tmp)
            compile_catalogs(root)
        check_cubics(root / "twelve_sites.dat")
        check_quintics(root / "twenty_sites.dat")
        for prime in (59, 139):
            check_small_prime(root / f"quintic_census_{prime}.dat", prime)


if __name__ == "__main__":
    main()
