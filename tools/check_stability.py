"""Independent checks for stability.tex, using the companion root certificate.

Only the interval tests are certified inequalities. The envelope and
threshold computations are numerical diagnostics with Decimal arithmetic.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import sys


def certificate(path):
    root_tools = run_path(str(path))
    root = root_tools['root']
    extend = root_tools['extend']
    log_bounds = root_tools['log_bounds']
    show = root_tools['decimal_bounds']
    # For positive quantities use separate monotone bounds.
    h = (Q(0), Q(0))
    z = {}
    mass = (Q(1), Q(1))
    for r in (3, 2, 1):
        z[r] = root(h, r)
        if r != 1:
            mass = tuple(mass[i] * (1 + z[r][i]) for i in (0, 1))
            h = extend(h, z[r])
    k = tuple((z[1][i] - 1 / mass[i]) / (1 + z[1][i]) for i in (0, 1))
    p = tuple(1 / (mass[1-i] * (1 + z[1][1-i])) for i in (0, 1))
    # phi is the potential, d its negative derivative along the optimal path.
    for i in (0, 1):
        for r in (1, 2, 3):
            x = z[r][i]
            slope = r * x**2 / (1 + r*x)
            if r == 1:
                phi = (1 - k[1-i]) * x - k[1-i]
                d = (1 - k[1-i]) * slope
            else:
                d = slope * phi + (1 + 2*x) / (1 + x) * d
                phi *= 1 + x
            assert phi > 0
        if i == 0:
            left = d - 1
            assert phi <= 1
        else:
            right = d - 1
            assert phi >= 1
    gamma = left, right
    c = tuple(4 * p[i] * log_bounds(Q(5, 4))[i] for i in (0, 1))
    for r, (lo, hi) in enumerate([('1.97', '1.98'), ('1.99', '2'), ('3.03', '3.04')], 1):
        assert Q(lo) < z[r][0] <= z[r][1] < Q(hi)
        print('ratio at r =', r, show(z[r]))
    assert Q('0.0277992464857421') < p[0] <= p[1] < Q('0.0277992464857423')
    assert Q('1.30317854481369') < gamma[0] <= gamma[1] < Q('1.30317854481370')
    assert Q('0.024812890338750') < c[0] <= c[1] < Q('0.024812890338751')
    print('K', show(k))
    print('pi_1', show(p))
    print('gamma', show(gamma))
    print('4 pi_1 log(5/4)', show(c))
    print('RATIONAL_INTERVAL_CHECK_PASS')
    return [D(l.numerator) / l.denominator for l, _ in (k, p, gamma)]


def turning(h, r):
    z = D(2)
    for _ in range(18):
        new = z - (z.ln() + h - 1 - 1 / (r*z)) / (1/z + 1/(r*z*z))
        if new == z:
            break
        z = new
    return z


def real_table(a, m):
    # Recompute the entropy from the actual list, avoiding the update formula.
    counts = [D(1)] * (m - 4) + [a]
    for r in (3, 2, 1):
        mass = sum(counts)
        h = mass.ln() - sum(x*x.ln() for x in counts) / mass
        counts.append(mass * turning(h, r))
    return counts


def prescribed_table(total, m, p):
    # Local inverse of the real total as a function of the first large count.
    a = total * p
    for _ in range(14):
        data = real_table(a, m)
        change = p * (total - sum(data))
        a += change
        if abs(change) < D('1e-18'):
            break
    data = real_table(a, m)
    counts = [int(x) for x in data]
    missing = total - sum(counts)
    assert 0 <= missing <= 4
    by_fraction = sorted(range(m-4, m), key=lambda i: data[i] - counts[i], reverse=True)
    for i in by_fraction[:missing]:
        counts[i] += 1
    assert sum(counts) == total
    return counts


def score_data(counts, cap=None):
    rows = [min(cap, x) for x in counts] if cap is not None else counts
    mass = sum(rows)
    return mass.ln(), sum(x*x.ln() for x in rows) / mass


def switch_count(counts, precision):
    """Count every exposed line from scratch. No profile or cutoff is used."""
    with localcontext() as ctx:
        ctx.prec = precision
        rows = list(map(D, counts))
        hull = []

        def insert(log_mass, slope, label):
            while hull:
                prev_log, prev_slope, start, _ = hull[-1]
                assert slope > prev_slope
                enter = (prev_log - log_mass) / (slope - prev_slope)
                if enter > start:
                    break
                hull.pop()
            else:
                enter = D('-Infinity')
            hull.append((log_mass, slope, enter, label))

        # The variable for the hull is q-1. For positive q no cap below
        # the minimum can beat the minimum. All remaining slopes increase.
        prefix_mass = prefix_moment = D(0)
        i = 0
        for k_int in range(counts[0], counts[-1] + 1):
            while i < len(rows) and rows[i] < k_int:
                x = rows[i]
                prefix_mass += x
                prefix_moment += x*x.ln()
                i += 1
            k = D(k_int)
            tail_mass = (len(rows) - i) * k
            mass = prefix_mass + tail_mass
            insert(mass.ln(), (prefix_moment + tail_mass*k.ln()) / mass, k_int)
        for i in range(1, len(rows)):
            if rows[i-1] < rows[i]:
                insert(*score_data(rows[i:]), -i)
        assert hull[0][-1] == counts[0]
        assert all(row[2] > -1 for row in hull[1:])
        first = next(row[-1] for row in hull if row[-1] > counts[-4])
        return len(hull), first


def zero(function, left, right):
    assert function(left) < 0 < function(right)
    for _ in range(130):
        mid = (left + right) / 2
        if function(mid) <= 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def root_v(log_a, m):
    def residual(v):
        ell = (1+v).ln()
        q = ell / (4+3*v+ell)
        return ((4+3*v)/m).ln() + q * (log_a - 3*(1+v))
    return zero(residual, D(0), D(2))


def first_threshold(table):
    # Compare scores directly using the four large counts and all tail counts.
    counts = list(map(D, table))
    a = counts[-4]
    m = len(counts)

    def difference(k):
        mass, mean = score_data(counts, k)
        f = k.ln() - mean
        return mass - mean / (1 + f) - D(m).ln()
    return zero(difference, a, min(counts[-3], 3*a))


def target(total, m, constants):
    k, p, gamma = constants
    if m == 4:
        return k * total
    return (k * total - p*total*root_v((p*total).ln(), m)
            - (m-4)*gamma*D(total).ln())

def check_envelopes(constants):
    print('T m first_cap_above_a first_minus_threshold N N_minus_prediction')
    for m in (4, 5, 6):
        for total in (8192, 32768, 65536):
            counts = prescribed_table(total, m, constants[1])
            value, first = switch_count(counts, 31)
            if total == 8192:
                assert switch_count(counts, 46) == (value, first)
            threshold = D(counts[-4]) if m == 4 else first_threshold(counts)
            assert abs(first - threshold) <= D('1.001')
            error = value - target(total, m, constants)
            print(total, m, first, f'{first-threshold:.5f}', value, f'{error:.5f}', flush=True)


def check_continuous(constants):
    print('m log10(a) threshold_residual real_span_minus_prediction')
    with localcontext() as ctx:
        ctx.prec = 88
        for m in (5, 6, 8):
            for power in (6, 10, 15):
                a = D(10)**power
                table = real_table(a, m)
                threshold = first_threshold(table)
                correction = (m-4)*a.ln()
                err = threshold - a*(1+root_v(a.ln(), m)) + correction
                prediction = target(sum(table), m, constants)
                print(m, power, f'{err:.4f}', f'{table[-1]-threshold-prediction:.4f}')
    print('NUMERICAL_DIAGNOSTICS_PASS')


def main():
    here = Path(__file__).resolve().parent
    filename = 'check_active_constants.py'
    certificate_path = Path(sys.argv[1]) if len(sys.argv) > 1 else here / filename
    with localcontext() as ctx:
        ctx.prec = 50
        constants = certificate(certificate_path)
        check_envelopes(constants)
        check_continuous(constants)


if __name__ == '__main__':
    main()
