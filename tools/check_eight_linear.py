"""Rational constants and independent linear checks for the eight-table theorem.

The only dependency beyond Python's standard library is the companion
check_active_constants.py. Its Decimal guesses propose intervals for the
turning ratios. The acceptance tests for those intervals are all rational.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys


def scalar(x):
    x = Q(x)
    return x, x


def add(*args):
    return tuple(sum(v[i] for v in args) for i in (0, 1))


def neg(x):
    return -x[1], -x[0]


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    values = [u*v for u in x for v in y]
    return min(values), max(values)


def div(x, y):
    assert y[0] > 0
    return mul(x, (1/y[1], 1/y[0]))


def absolute_bound(x):
    return max(abs(x[0]), abs(x[1]))


def encased(x, lo, hi):
    assert Q(lo) < x[0] <= x[1] < Q(hi)


# Matrix entries rounded to multiples of 10^-7, certified below.
SCALE = 10**7
MATRIX = ((-30339565, SCALE, 0),
          (-6634192, -24338313, SCALE),
          (-7871261, -22447316, -35258716))


def certify_constants(path):
    tools = run_path(str(path))
    root = tools['root']
    extend = tools['extend']
    log_bounds = tools['log_bounds']
    show = tools['decimal_bounds']

    def log(x):
        return log_bounds(x[0])[0], log_bounds(x[1])[1]

    one, zero = scalar(1), scalar(0)
    counts = [one]
    entropy = zero
    rows = []
    for r in (3, 2, 1):
        mass = add(*counts)
        z = root(entropy, r)
        assert z[0] > 1
        rz = mul(scalar(r), z)
        minus_derivative = div(mul(rz, z), add(one, rz))
        slopes = []
        for c in counts:
            d = add(log(div(c, mass)), entropy)
            slopes.append(add(z, mul(minus_derivative, d)))
        rows.append(slopes)
        counts.append(mul(mass, z))
        entropy = extend(entropy, z)

    # Each upper level set must really appear on the upper envelope.
    def data(c):
        mass = add(*c)
        mean = div(add(*(mul(x, log(x)) for x in c)), mass)
        return log(mass), mean

    upper = [data(counts[i:]) for i in range(4)]
    for i, ((l0, m0), (l1, m1)) in enumerate(zip(upper, upper[1:])):
        cross = div(sub(l0, l1), sub(m1, m0))
        encased(cross, *[('0.36', '0.38'), ('0.57', '0.60'), ('1.04', '1.08')][i])
        print('upper crossing q-1', i+1, show(cross, 9))

    (u,), (v, w), last = rows
    a, b, e = [add(one, slope) for slope in last]
    matrix = ((neg(u), one, zero), (neg(v), neg(w), one), (neg(a), neg(b), neg(e)))
    for i, row in enumerate(matrix):
        for j, x in enumerate(row):
            approx = Q(MATRIX[i][j], SCALE)
            assert absolute_bound(sub(x, scalar(approx))) < Q(1, SCALE)
    assert max(sum(abs(x) for x in row) for row in MATRIX) < Q('6.56') * SCALE

    # Solve the triangular first two equations and the last mass equation.
    denominator = add(a, mul(b, u), mul(e, add(v, mul(w, u))))
    inverse_columns = []
    omega = []
    for j in range(3):
        d1, d2, d3 = [scalar(int(i == j)) for i in range(3)]
        x = neg(div(add(d3, mul(add(b, mul(e, w)), d1), mul(e, d2)), denominator))
        y = add(d1, mul(u, x))
        z = add(d2, mul(v, x), mul(w, y))
        inverse_columns.append((x, y, z))
        omega.append(neg(add(x, x, y, z)))
    for i in range(3):
        assert sum(absolute_bound(column[i]) for column in inverse_columns) < Q('0.47')
        encased(omega[i], '0.28', '0.504')
        print('omega', i+1, show(omega[i], 12))
    total = add(*omega)
    encased(total, '1.1490', '1.1491')
    print('omega sum', show(total, 12))
    print('MATRIX_AND_WEIGHTS_PASS')


# A constraint is a pair (row,bound) meaning row * point <= bound.
def dot(row, point):
    return sum(x*y for x, y in zip(row, point))


def unit(n, i, sign=1):
    return tuple(Q(sign if i == k else 0) for k in range(n))


def linear_vertex(equations):
    matrix = [[*map(Q, row), Q(bound)] for row, bound in equations]
    size = len(matrix)
    for k in range(size):
        pivot = next((i for i in range(k, size) if matrix[i][k]), None)
        if pivot is None:
            return None
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        matrix[k] = [x/matrix[k][k] for x in matrix[k]]
        for i in range(size):
            if i != k and matrix[i][k]:
                matrix[i] = [x-matrix[i][k]*y for x, y in zip(matrix[i], matrix[k])]
    return tuple(row[-1] for row in matrix)


def vertices(constraints):
    result = set()
    for equations in combinations(constraints, len(constraints[0][0])):
        p = linear_vertex(equations)
        if p is not None and all(dot(row, p) <= bound for row, bound in constraints):
            result.add(p)
    assert result
    return result


MAT = tuple(tuple(Q(a, SCALE) for a in row) for row in MATRIX)
GUARD = Q(999, 1000)
SLOPE = Q(2, 3)
WEIGHT = (2, 1, 1)


def upper_milli(values):
    # Exact outward rounding towards positive infinity.
    return tuple(-((-1000*x)//1) for x in values)


def check_strips():
    cube = [(unit(3, i, -1), 0) for i in range(3)] + [(unit(3, i), 1) for i in range(3)]
    branches = 0

    def segment(m):
        if m == 4:
            return cube
        return cube + [(WEIGHT, m-Q(849, 1000))]

    def choose(constraints, row, threshold, offset, allowance, greater=False):
        nonlocal branches
        if row is None:
            leaf = constraints
        else:
            pos = MAT[row], -threshold
            neg = tuple(-a for a in MAT[row]), threshold
            leaf = constraints + [pos if greater else neg]
            remainder = constraints + [neg if greater else pos]
        n, j = tuple(map(int, offset)), tuple(map(int, allowance))
        pts = vertices(leaf)
        assert dot(WEIGHT, n) + sum(j) <= m
        row_maxima = tuple(max(dot(r, n)-dot(r, p) for p in pts) for r in MAT)
        assert all(mx <= GUARD+SLOPE*k for mx, k in zip(row_maxima, j))
        adjusted = [mx-SLOPE*k for mx, k in zip(row_maxima, j)]
        print('strip', m, offset, allowance, 'adjusted x1000', upper_milli(adjusted))
        branches += 1
        if row is not None:
            return remainder

    m = 1
    choose(segment(m), None, None, '000', '000')
    m = 2
    rest = choose(segment(m), 0, GUARD-1, '010', '001')
    rest = choose(rest, 1, GUARD-1, '001', '100')
    rest = choose(rest, 0, GUARD-1+SLOPE, '010', '100')
    rest = choose(rest, 2, GUARD-MAT[2][0], '100', '000')
    choose(rest, None, None, '000', '002')
    m = 3
    rest = choose(segment(m), 0, GUARD-1-MAT[0][0], '100', '001', greater=True)
    rest = choose(rest, 1, GUARD-1-MAT[1][0], '101', '000')
    rest = choose(rest, 2, GUARD-MAT[2][0]-MAT[2][1], '110', '000')
    rest = choose(rest, 0, GUARD-1+SLOPE, '011', '100')
    choose(rest, None, None, '001', '020')
    m = 4
    rest = choose(segment(m), 0, GUARD-1-MAT[0][0], '101', '010', greater=True)
    rest = choose(rest, 1, GUARD-1-MAT[1][0]-MAT[1][1], '111', '000')
    choose(rest, None, None, '110', '001')
    assert branches == 14
    print('FOURTEEN_BRANCHES_PASS')


def check_shifts():
    mt = tuple(zip(*MAT))
    omega = linear_vertex([(row, -w) for row, w in zip(mt, WEIGHT)])
    assert all(0 < t < Q(3, 2) for t in omega)
    # The seven inequalities bound a polytope: after introducing the
    # three row slacks the cost constraint has six positive coefficients.
    base = [(unit(6, i, -1), 0) for i in range(3, 6)]
    base.append(((*WEIGHT, 1, 1, 1), Q(17, 20)))
    for i, row in enumerate(MAT):
        base.append(((*row, *unit(3, i, -SLOPE)), Q(1001, 1000)))
    pts = vertices(base)
    assert all(x < 1 and y > -1 for x, y, *_ in pts)
    print('universal x and -y upper x1000', upper_milli(
        (max(p[0] for p in pts), max(-p[1] for p in pts))))

    def test(name, axis, sign, shift, allowance):
        region = base + [(unit(6, axis, sign), -1)]
        pts = vertices(region)
        translated = [tuple(p[i]+shift[i] for i in range(3)) for p in pts]
        assert all(abs(y) < 1 for u in translated for y in u)
        assert all(dot(WEIGHT, shift)+sum(allowance) <= sum(p[3:]) for p in pts)
        row_maxima = tuple(max(dot(row, u) for u in translated) for row in MAT)
        assert all(mx <= GUARD+SLOPE*k for mx, k in zip(row_maxima, allowance))
        widths = tuple(max(abs(p[i]) for p in translated) for i in range(3))
        print(name, 'absolute x1000', upper_milli(widths), 'row x1000',
              upper_milli(row_maxima), 'J lower x1000', min(sum(p[3:]) for p in pts)*1000//1)

    test('x<=-1', 0, 1, (1, 0, 0), (0, 0, 0))
    test('y>=1', 1, -1, (0, -1, 1), (0, 0, 0))
    test('z<=-1', 2, 1, (0, -1, 1), (0, 0, 0))
    test('z>=1', 2, -1, (0, 0, -1), (1, 0, 0))
    print('THREE_TRANSLATIONS_PASS')


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required for the certificate')
    here = Path(__file__).resolve().parent
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else here / 'check_active_constants.py'
    certify_constants(source)
    check_strips()
    check_shifts()


if __name__ == '__main__':
    main()
