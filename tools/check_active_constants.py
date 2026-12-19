"""Check the numerical inequalities in the active-order count proof.

Standard library only. Decimal proposes endpoints. Every acceptance test
uses rational arithmetic with an explicit Taylor remainder.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache

GRID = 10**32
ROOT_GRID = 10**23
TERMS = 40


def lower(x):
    return Q((x.numerator * GRID) // x.denominator, GRID)


def upper(x):
    return -lower(-x)


@lru_cache(maxsize=None)
def reduced_log(x):
    """Outward-rounded bounds for log x on [1,2]."""
    assert 1 <= x <= 2
    u = (x - 1) / (x + 1)
    u2 = u * u
    term = u
    series = Q(0)
    for j in range(TERMS):
        series += term / (2 * j + 1)
        term *= u2
    tail = term / ((2 * TERMS + 1) * (1 - u2))
    return lower(2 * series), upper(2 * (series + tail))


@lru_cache(maxsize=None)
def log_bounds(x):
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    n = 0
    while x > 2:
        x /= 2
        n += 1
    a, b = reduced_log(x)
    c, d = reduced_log(Q(2))
    return a + n * c, b + n * d


def root_at(h, r):
    """The residual is strictly increasing in z."""
    with localcontext() as ctx:
        ctx.prec = 58
        H = Decimal(h.numerator) / h.denominator
        z = Decimal(2)
        for _ in range(20):
            z -= (z.ln() + H - 1 - 1 / (r * z)) / (1 / z + 1 / (r * z*z))
        j = int(z * ROOT_GRID)
    a, b = Q(j - 1, ROOT_GRID), Q(j + 2, ROOT_GRID)
    assert a > 0
    assert log_bounds(a)[1] + h - 1 - 1 / (r * a) < 0
    assert log_bounds(b)[0] + h - 1 - 1 / (r * b) > 0
    return a, b


def root(h, r):
    lo, hi = h
    assert 0 <= lo <= hi
    return root_at(hi, r)[0], root_at(lo, r)[1]


def extend(h, x):
    """H(h,x) increases with h and decreases with x for x >= 1."""
    a, b = h
    l, u = x
    assert 0 <= a <= b and 1 <= l <= u
    lo = log_bounds(1 + u)[0] + (a - u * log_bounds(u)[1]) / (1 + u)
    hi = log_bounds(1 + l)[1] + (b - l * log_bounds(l)[0]) / (1 + l)
    return lower(lo), upper(hi)


def decimal_bounds(interval, digits=16):
    scale = 10**digits
    a, b = interval
    lo = (a * scale).__floor__()
    hi = (b * scale).__ceil__()
    return f'[{lo // scale}.{lo % scale:0{digits}d},{hi // scale}.{hi % scale:0{digits}d}]'


def saturated(r0):
    h = Q(0), Q(0)
    d = Q(1), Q(1)
    a = Q(1), Q(1)
    p = Q(1), Q(1)
    for r in range(r0, 1, -1):
        x = root(h, r)
        assert x[0] > 1
        if r0 == 3:
            print('four columns, step', r, 'x', decimal_bounds(x),
                  'next size', decimal_bounds((a[0]*x[0], a[1]*x[1])))
        p = x[0]/(1+x[0]), x[1]/(1+x[1])
        a = a[0]*(1+x[0]), a[1]*(1+x[1])
        d = d[0] / (1 + x[1]), d[1] / (1 + x[0])
        h = extend(h, x)
    z = root(h, 1)
    assert z[0] > p[1]
    k = (z[0] - d[1]) / (1 + z[0]), (z[1] - d[0]) / (1 + z[1])
    if r0 == 3:
        print('four columns, step 1 x', decimal_bounds(z),
              'next size', decimal_bounds((a[0]*z[0], a[1]*z[1])))
    print('r', r0, 'h before last step', decimal_bounds(h), 'coefficient', decimal_bounds(k))
    return h, k


def main():
    cases = [saturated(r) for r in range(1, 6)]
    k = cases[2][1]
    assert Q('0.6363437687098862') < k[0] <= k[1] < Q('0.6363437687098864')
    for i in (0, 1, 3, 4):
        assert cases[i][1][1] < k[0]
    assert cases[4][0][0] > Q('1.10')
    assert root_at(Q(0), 2)[1] < Q('3.2')
    assert root_at(Q('1.02'), 2)[1] < Q('1.5')
    assert root_at(Q('1.02'), 1)[1] < Q('1.741')
    assert root_at(Q('1.06'), 1)[1] < Q('1.70')
    assert (1-k[0])*root_at(Q('1.02'), 1)[1] - k[0] < 0
    assert extend((Q('1.02'),)*2, (Q('1.5'),)*2)[0] > Q('1.02')
    assert log_bounds(Q(101))[0] / Q('1.02') > Q('4.5')
    assert log_bounds(Q(2))[0] + Q('0.5') > Q('1.02')
    h = Q(0), Q(0)
    for r in (5, 4, 3, 2):
        z = root(h, r)
        x = tuple(max(Q(1), t) + Q('0.1') for t in z)
        h = extend(h, x)
        print('small extensions, r', r, 'h', decimal_bounds(h))
    assert h[0] > Q('1.06')
    assert k[0] - (1-k[0])*root_at(Q('1.06'), 1)[1] > Q('0.01')
    assert 16 + 1 / (2 * Q('0.0003')) < 1683
    print('RATIONAL_INTERVAL_CHECK_PASS')


if __name__ == '__main__':
    main()
