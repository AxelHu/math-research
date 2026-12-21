"""Rational certificates for the cubic example. Run without -O."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod

POINTS = ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (1, -2), (-2, 1))
FLIP = (1, 0, 2, 4, 3, 6, 5)
SITES = range(7)
LO = Q("4.669147726367")
HI = Q("4.669147726369")


def det(i, j):
    a, b = POINTS[i]
    c, d = POINTS[j]
    return a * d - b * c


def weight(i, j, basis):
    return prod(Q(det(j, r), det(i, r)) for r in basis if r != i)


def norm(p, x):
    """Index 0 denotes the ordinary absolute value."""
    if p == 0 or x == 0:
        return abs(x)

    def part(n):
        value = 1
        while n % p == 0:
            n //= p
            value *= p
        return value

    return Q(part(x.denominator), part(x.numerator))


WEIGHTS = {
    0: [Q(2, 3), Q(2, 3), 1, 5, 5, 10, 10],
    2: [Q(1, 2), Q(1, 2), 1, Q(1, 4), Q(1, 4), Q(1, 4), Q(1, 4)],
    3: [3, 3, 1, 2, 2, 1, 1],
    5: [1, 1, 1, Q(2, 5), Q(2, 5), Q(2, 5), Q(2, 5)],
}


def check_transfers():
    for i in SITES:
        assert prod(w[i] for w in WEIGHTS.values()) == 1
        assert POINTS[FLIP[i]] == POINTS[i][::-1]
    histogram = Counter()
    for roots in combinations(SITES, 3):
        f = [Q(prod(det(i, r) for r in roots)) for i in SITES]
        factor = prod(max(norm(p, f[j]) / w[j] for j in SITES) for p, w in WEIGHTS.items())
        histogram[factor] += 1
    assert sorted(histogram.items()) == [
        (Q(3, 2), 1),
        (2, 4),
        (Q(5, 2), 2),
        (3, 2),
        (4, 10),
        (Q(9, 2), 2),
        (5, 2),
        (6, 2),
        (Q(15, 2), 4),
        (8, 6),
    ]
    a = weight(3, 4, (1, 2, 3, 6))
    b = weight(3, 0, (1, 2, 3, 6))
    c = weight(4, 3, (0, 2, 4, 5))
    d = weight(3, 6, (1, 2, 3, 4))
    assert a == c == Q(-8, 5) and b == Q(-1, 5)
    assert a * c * d == Q(-512, 25)
    u = weight(6, 3, (0, 2, 5, 6))
    v = weight(0, 3, (0, 2, 5, 6))
    result = u * a * c * d + v * b
    assert result == Q(4546, 225) and result.numerator > 8**4
    print("35 transfer bounds and four-row multiplier verified")


def check_basis_bounds():
    simple_bound = 1
    for basis in combinations(SITES, 4):
        out = [j for j in SITES if j not in basis]
        c = [[weight(i, j, basis) for i in basis] for j in out]
        factors = {}
        for p, w in WEIGHTS.items():
            combine = max if p else sum
            factor = max(
                combine(norm(p, a) * w[i] / w[j] for a, i in zip(row, basis))
                for j, row in zip(out, c)
            )
            factors[p] = max(1, factor)
        simple_bound = max(simple_bound, prod(factors.values()))
        if basis not in [(1, 2, 4, 6), (0, 1, 4, 6)]:
            continue
        m = 8 if basis[0] else 4
        assert (factors[2], factors[3], factors[5]) == (m, 1, 1)
        assert out[1:] == [3, 5]
        w = WEIGHTS[2]
        for r, i in enumerate(basis):
            assert norm(2, c[0][r]) * w[i] <= (m // 2) * w[out[0]]
            assert norm(2, c[1][r] - c[2][r]) * w[i] <= (m // 2) * w[3]
        for j, row in zip(out, c):
            assert norm(2, row[2] + row[3]) * w[4] <= (m // 2) * w[j]
        print("Basis", basis, "times 24:", [[int(24 * a) for a in row] for row in c])
    assert simple_bound == 25
    print("Independent one-step bound =", simple_bound)


# Input lag 0 means a zero input, rather than the value in this row.
BLOCK = [
    ("1246", (5, 1, 5, 1)),
    ("0235", (3, 0, 1, 5)),
    ("0146", (2, 1, 3, 1)),
]
STATE = ((0, -2), (1, -5), (2, -1), (3, -2), (4, -5), (4, -1), (5, -4), (6, -1))
N = len(STATE)
I = [[Q(i == j) for j in range(N)] for i in range(N)]


def transition(block=BLOCK, state=STATE):
    assert all(POINTS[FLIP[i]] == POINTS[i][::-1] for i in SITES)
    dim = len(state)
    history = {slot: [Q(i == j) for j in range(dim)] for i, slot in enumerate(state)}
    for t, (basis, lag) in enumerate(block):
        basis = tuple(map(int, basis))
        for j in SITES:
            if j in basis:
                continue
            row = [Q(0)] * dim
            for i, d in zip(basis, lag):
                if not d:
                    continue
                c = weight(i, j, basis)
                row = [x + c * y for x, y in zip(row, history[i, t - d])]
            history[j, t] = row
    return [history[FLIP[i], len(block) + t] for i, t in state]


def multiply(A, B):
    columns = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in A]


def determinant(A):
    if not A:
        return Q(1)
    return sum(
        (-1) ** j * a * determinant([r[:j] + r[j + 1 :] for r in A[1:]])
        for j, a in enumerate(A[0])
        if a
    )


def characteristic(A):
    for d in range(len(A) + 1):
        yield (-1) ** d * sum(
            determinant([[A[i][j] for j in subset] for i in subset])
            for subset in combinations(range(len(A)), d)
        )


def check_variants():
    # A four-row example for the trace criterion and a shorter memory variant.
    block4 = [
        ("0145", (1, 2, 0, 1)),
        ("1246", (3, 1, 2, 3)),
        ("1236", (0, 6, 1, 2)),
        ("0245", (0, 3, 1, 7)),
    ]
    state4 = [(0, -1), (1, -2), (2, -4), (4, -1), (5, -4), (5, -1), (6, -2)]
    block3 = [("1246", (3, 4, 1, 0)), ("0235", (0, 2, 1, 3)), ("0146", (2, 1, 0, 1))]
    state3 = [(1, -3), (2, -4), (2, -1), (4, -1), (5, -2)]

    for block, state, coeff, left, right, target in [
        (
            block4,
            state4,
            [1000, 9107, -11037, -8859, 7562, 742, 0, 0],
            Q("10.10519794"),
            Q("10.10519795"),
            Q("10.02619636"),
        ),
        (
            block3,
            state3,
            [256, 1085, -572, -270, 210, 0],
            Q("4.66100888999"),
            Q("4.66100889001"),
            Q("10.6065293694"),
        ),
    ]:
        actual = characteristic(transition(block, state))
        assert [coeff[0] * x for x in actual] == coeff

        def evaluate(x, coeff):
            return sum(c * (-x) ** j for j, c in enumerate(reversed(coeff)))

        assert evaluate(left, coeff) * evaluate(right, coeff) < 0
        assert target ** len(block) < coeff[0] * left
    print("Two characteristic polynomials and negative real roots verified")


def positive_root():
    # P(x) = 0 for any nonzero eigenvalue of the transfer matrix.
    coefficients = [256, -1085, -852, 1500, 396, -285, 200, -130]

    def polynomial(x):
        return sum(c * x ** (7 - i) for i, c in enumerate(coefficients))

    lo, hi = LO, HI
    assert polynomial(lo) < 0 < polynomial(hi)
    # The ratio for the next term uses only the previous six ratios.
    min_sum = max_sum = 0
    lipschitz = 0
    for i, c in enumerate(coefficients[1:]):
        min_sum += min(-c / lo**i, -c / hi**i)
        max_sum += max(-c / lo**i, -c / hi**i)
        lipschitz += abs(c) * i / lo ** (i + 1)
    assert 256 * lo < min_sum and max_sum < 256 * hi
    assert 2 * lipschitz < 256
    return coefficients, lo, hi


def delay_determinant(u, amplitude):
    """Determinant of I-U for the local extremizer, restoring its one zero input.

    At phase 1 the input at site 2 reads phase 2 with a formal amplitude
    in place of its block-shift monomial. Fixing the amplitude at zero
    recovers the original determinant.
    """
    phases = []
    for t, (physical, delays) in enumerate(BLOCK):
        basis = tuple(FLIP[i] if t % 2 else i for i in map(int, physical))
        outputs = [j for j in SITES if j not in basis]
        phases.append((basis, outputs, delays))

    matrix = [[Q(i == j) for j in range(9)] for i in range(9)]
    for t, (basis, outputs, delays) in enumerate(phases):
        for i, d in zip(basis, delays):
            if d:
                phase = (t - d) % 3
                site = FLIP[i] if d % 2 else i
                exponent = (phase + d - t) // 3
                assert 0 <= exponent <= 2
                factor = u**exponent
            else:
                assert (t, i) == (1, 2)
                phase, site, factor = 2, 2, amplitude
            source = 3 * phase + phases[phase][1].index(site)
            for r, j in enumerate(outputs):
                matrix[3 * t + r][source] -= weight(i, j, basis) * factor
    return determinant(matrix)


def missing_column():
    """Influence on the eight next slots of a unit in the lone zero slot."""
    phase1 = (0, 2, 3, 5)
    phase2 = (0, 1, 4, 6)
    b1, b4, b6 = (weight(2, i, phase1) for i in (1, 4, 6))
    c2, c3, c5 = (b1 * weight(1, i, phase2) + b6 * weight(6, i, phase2) for i in (2, 3, 5))
    result = (b1, 0, c2, b4, 0, c3, 0, c5)
    assert result == (Q(-1, 3), 0, Q(-7, 8), 5, 0, Q(-25, 4), 0, Q(-15, 4))
    return result


def check_near_optimizers():
    # Degree at most 18 in u and affine in the missing input amplitude.
    # Evaluations on this grid determine the polynomial identically.
    coeff = [256, -1085, -852, 1500, 396, -285, 200, -130]
    corr = [224, 365, 312, -150, -756, -255, 220, 40]
    num = [256, -529, -231, 999, -315, -420, 290, -50]
    transfer = transition()
    column = missing_column()
    for u in range(-9, 10):
        base = sum(c * u**k for k, c in enumerate(coeff))
        change = sum(c * u**k for k, c in enumerate(corr))
        assert change == (u - 1) * (u + 1) ** 2 * (
            40 * u**4 + 180 * u**3 - 395 * u**2 - 141 * u - 224
        )
        assert 256 * delay_determinant(u, 0) == base
        assert 256 * delay_determinant(u, 1) == base + change

        # The same determinant with the eight slots. The principal cofactor
        # at the anchor is independent of the additional input amplitude.
        mat = [[Q(i == j) - u * c for j, c in enumerate(row)] for i, row in enumerate(transfer)]
        assert 256 * determinant(mat) == base
        for i, value in enumerate(column):
            mat[i][2] -= value
        assert 256 * determinant(mat) == base + change
        cofactor = [row[:2] + row[3:] for i, row in enumerate(mat) if i != 2]
        numerator = sum(c * u**k for k, c in enumerate(num))
        assert 256 * determinant(cofactor) == numerator

    # Strict half-plane bound on the circle of radius 1/3 for all j >= 1.
    r = Q(1, 3)
    upper = 256 - 1085 * r - 852 * r**2
    upper += sum(abs(coeff[k]) * r**k for k in range(3, 8))
    upper += sum(abs(c) * r ** (k + 1) for k, c in enumerate(corr))
    assert upper * 3**8 == -40580
    assert LO > 3 and 40 * r**4 + 180 * r**3 < 224
    assert 256 + sum(min(c, 0) * r**k for k, c in enumerate(num)) > 0
    assert corr[0] % 8 == 0 and coeff[1] % 8 == 3 and num[1] % 8 == 7
    # Bracket (256 / alpha_j)^(1/3) by consecutive multiples of 10^(-8).
    for j, lower in [
        (1, 945042090),
        (2, 1039891466),
        (3, 1057002374),
        (4, 1060376770),
        (5, 1061079932),
        (8, 1061268070),
        (12, 1061269928),
    ]:
        for digit, sign in [(lower, -1), (lower + 1, 1)]:
            u = 256 / Q(digit, 10**8) ** 3
            assert 1 / LO < u < r
            value = sum((p + u**j * f) * u**k for k, (p, f) in enumerate(zip(coeff, corr)))
            assert sign * value > 0
    print("One-parameter determinant, strict circle bound and delay rates verified")


def check_best():
    T = transition()
    print("The eight-slot transfer matrix times 1536:")
    for row in T:
        assert all((1536 * c).denominator == 1 for c in row)
        print(*(1536 * c for c in row))
    coefficients, lo, hi = positive_root()
    assert [256 * c for c in characteristic(T)] == coefficients + [0]
    assert STATE[2] == (2, -1) and FLIP[2] == 2
    M = I
    terms = []
    for n in range(24):
        b = M[2][2]
        terms.append(b)
        M = multiply(M, T)
        if n >= 8:
            assert 256 * b == -sum(coefficients[k] * terms[n - k] for k in range(1, 8))
        if n:
            a = 256**n * b
            # The scaled recurrence then propagates this congruence.
            assert a.denominator == 1 and a % 8 == 4
    for n in range(18, 24):
        assert lo < terms[n] / terms[n - 1] < hi
    floor = Q("10.6126993219")
    assert floor**3 < 256 * lo
    assert (Q("10.6126993220")) ** 3 > 256 * hi
    assert 13**3 < 512 * lo and Q("10.607") ** 3 < 256 * lo
    assert Q("10.7") / floor < Q("1.0083")
    assert floor**4 > Q("12685.37879")
    print("Certified lower bound greater than 10.6126993219")
    print("Fourth power exceeds 12685.37879")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    check_transfers()
    check_basis_bounds()
    check_variants()
    check_best()
    check_near_optimizers()
