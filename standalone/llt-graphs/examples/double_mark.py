"""Check the two marked complexes and the outer contractions.

Run python3 tools/double_mark.py in the repository root.
Uses integer arithmetic and the standard library only.
"""

from collections import Counter
from itertools import accumulate, combinations
from functools import cache
from argparse import ArgumentParser

from power_bridge import matched
from wheel_readout import clean, series_terms, numerator, unrestricted, alternant, subtract
from cut_walls import ranks


def add(*polynomials):
    out = Counter()
    for poly in polynomials:
        out.update(poly)
    return clean(out)


def shift(poly, degree=0, plus=(), minus=(), sign=1):
    out = Counter()
    for (weight, k), v in poly.items():
        e = list(weight)
        for i in plus:
            e[i] += 1
        for j in minus:
            e[j] -= 1
        out[tuple(e), k + degree] += sign * v
    return out


def neg(poly):
    return shift(poly, sign=-1)


def ordinary(left, right):
    """Degree numerator of the ordinary matching ring."""
    if any(i > j for i, j in zip(left, right)):
        return Counter()
    terms = Counter({0: 1})
    for j in sorted(set(right) - set(left)):
        m = sum(i <= j for i in left) - sum(b < j for b in right)
        assert m > 0
        for t, v in list(terms.items()):
            terms[t + m] -= v
    return clean(terms)


def projection(r, k, first, second):
    """Use 0 and d+1 as virtual root indices, actual positions start at 0."""
    d = r - 2
    n = 2*r + 2
    terms = Counter()
    for left in combinations(range(1, d + 1 + first), k + first):
        for right in combinations(range(1 - second, d + 1), k + second):
            a = ((0,) if second else ()) + left
            b = right + ((d + 1,) if first else ())
            deg = ordinary(a, b)
            if first and second and left[-1] <= d and right[0] > 0:
                for t, v in ordinary(left, right).items():
                    deg[t + k + 1] -= v
                    deg[t + k + 2] += v
            weight = [0] * n
            for i in left:
                weight[i+1] += 1
            for j in right:
                weight[r+1+j] -= 1
            for t, v in deg.items():
                terms[tuple(weight), t] += v
    return clean(terms)


def central(r):
    """Numerators of B, U, V and Q over the middle polynomial ring."""
    ell, h = r, r+1

    def vertical(poly):
        return add(poly, shift(poly, 1, (ell,), (h,), -1))

    totals = [Counter() for _ in range(4)]
    for k in range(r-1):
        base = projection(r, k, 0, 0)
        left = projection(r, k, 1, 0)
        right = projection(r, k, 0, 1)
        both = projection(r, k, 1, 1)
        extra = add(shift(right, plus=(h,)), shift(left, minus=(ell,)),
                    shift(base, plus=(h,), minus=(ell,)), neg(base))
        terms = (base, add(left, vertical(shift(base, plus=(h,)))),
                 add(right, vertical(shift(base, minus=(ell,)))),
                 add(both, vertical(extra)))
        for j, total, poly in zip((0, 1, 1, 2), totals, terms):
            total.update(shift(poly, k*(r-j) - k*(k-1)//2, sign=(-1)**k))
    return tuple(map(clean, totals))


def interval(r, first, length):
    """Short periodic interval, in weights of the full set of positions."""
    out = Counter()
    for (cuts, degree), v in matched(length-r, r).items():
        weight = subtract(cuts + (0,), (0,) + cuts)
        full = (0,)*first + weight + (0,)*(2*r + 2 - first - length)
        out[full, degree] = v
    return out


def contraction(r):
    """Assemble the full numerator with ordinary degree still present."""
    p = 2*r + 2
    left, right, end = 1, p-2, p-1
    base, u, v, q = central(r)
    assert base == interval(r, 2, 2*r-2)
    a = interval(r, left, 2*r)

    def line(poly, degree, i, j, sign=1):
        return shift(poly, degree, (i,), (j,), sign)

    minors = add(line(q, 2*r-2, left, right),
                 shift(u, 2*r-1, (left,), (right, right), -1),
                 shift(v, 2*r-1, (left, left), (right,), -1),
                 shift(base, 2*r, (left, left), (right, right)))
    divisor = add(a, neg(minors))

    def single(start, i, j):
        middle = interval(r, start+1, 2*r-1)
        outer = interval(r, start if i == 0 else start+1, 2*r)
        return add(middle, line(middle, r+1, i, j, -1), neg(outer))

    e0 = single(0, 0, right)
    f0 = single(1, left, end)
    e = add(e0, line(a, r, 0, right))
    f = add(f0, line(a, r, left, end))
    ep = add(e, line(minors, 1, 0, left, -1), line(e0, r-1, left, right, -1))
    fp = add(f, line(minors, 1, right, end, -1), line(f0, r-1, left, right, -1))
    mixed = add(line(divisor, r+1, 0, end),
                shift(minors, 2, (0, right), (left, end)),
                line(e0, r, left, end), line(f0, r, 0, right),
                shift(a, 2*r, (0, left), (right, end)))
    before = add(a, neg(e), neg(f), line(e0, r, 0, right),
                 line(f0, r, left, end), mixed, line(add(e, f), r+1, 0, end, -1),
                 shift(a, 2*r+2, (0, 0), (end, end)))
    correction = add(divisor, neg(ep), neg(fp), line(divisor, r+1, 0, end))
    return add(before, line(correction, r, 0, end, -1))


@cache
def cuts(r):
    out = Counter()
    for (weights, degree), value in contraction(r).items():
        w = tuple(accumulate(weights))
        assert w[-1] == 0 and min(w) == 0
        out[w[:-1], degree] = value
    return out


def expansion(d, r):
    out = Counter()
    for (exponents, t), value in cuts(r).items():
        tail = subtract(d, exponents)
        if min(tail) < 0:
            continue
        for k, count in unrestricted(tail).items():
            out[k + t] += count * value
    return clean(out)


def sample(r, lam, nu):
    assert len(lam) == len(nu) == 2*r+2 and sum(lam) == sum(nu)
    d = tuple(accumulate(subtract(nu, lam)))[:-1]
    gaps = subtract(nu[:-1], nu[1:])
    predicted = alternant(d, gaps, r, kernel=expansion)
    actual = ranks(d, gaps, r, r)[0]
    assert actual == predicted, (d, gaps, predicted, actual)
    print("r", r, "lambda", lam, "nu", nu, "terms", sorted(actual.items()))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="also check 24180 flows")
    options = parser.parse_args()
    for r in range(2, 7):
        answer = cuts(r)
        assert answer == series_terms(2*r+2, r)
        print("r", r, "terms", len(answer), "last degree", max(k for _, k in answer))
        numerator.cache_clear()
        series_terms.cache_clear()
    sample(3, (5, 5, 5, 5, 5, 4, 3, 2), (6, 6, 6, 5, 5, 3, 2, 1))
    if options.large:
        sample(3, (6, 5, 4, 4, 3, 3, 3, 3), (9, 5, 4, 4, 3, 3, 3, 0))


if __name__ == "__main__":
    main()
