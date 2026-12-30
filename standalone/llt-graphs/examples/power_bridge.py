"""Check the two-interval and corner formulas against independent computations.

Run python3 tools/power_bridge.py, using the standard library only.
"""
from collections import Counter
from functools import cache
from itertools import accumulate, combinations

from cut_walls import minimum_caps, ranks
from wheel_readout import alternant, clean, series_terms, subtract, unrestricted


def matched(d, r):
    """Signed numerator from the common exterior lines, in cut coordinates."""
    p = r+d
    result = Counter()
    for k in range(d+1):
        choices = list(combinations(range(d), k))
        for left in choices:
            for right in choices:
                if any(i > j for i, j in zip(left, right)):
                    continue
                root = [0]*p
                for i, j in zip(left, right):
                    root[i] = 1
                    root[r+j] = -1
                cuts = tuple(accumulate(root))[:-1]
                shifts = Counter({k*r-k*(k-1)//2: (-1)**k})
                for b in sorted(set(right)-set(left)):
                    m = sum(i <= b for i in left) - sum(j < b for j in right)
                    assert m > 0
                    for t, sign in list(shifts.items()):
                        shifts[t+m] -= sign
                for t, sign in shifts.items():
                    result[cuts, t] += sign
    return clean(result)


def extra(r):
    """Glue the two one-ended and the middle series, with the last equation."""
    pair = matched(r, r)
    middle = matched(r-1, r)
    result = Counter()
    for (cuts, t), sign in pair.items():
        result[(0,)+cuts, t] += sign
        result[cuts+(0,), t] += sign
    for (cuts, t), sign in middle.items():
        inner = (0,)+cuts+(0,)
        result[inner, t] -= sign
        result[tuple(a+1 for a in inner), t+r+1] += sign
    for (cuts, t), sign in list(result.items()):
        result[tuple(a+1 for a in cuts), t+r] -= sign
    return clean(result)


@cache
def series(d, r):
    result = Counter()
    for (cuts, t), sign in extra(r).items():
        e = subtract(d, cuts)
        if min(e, default=0) < 0:
            continue
        for j, count in unrestricted(e).items():
            result[t+j] += sign*count
    return clean(result)


def verify_component(h, nu, r):
    d = tuple(accumulate(subtract(nu, h)))[:-1]
    gaps = subtract(nu[:-1], nu[1:])
    assert sum(h) == sum(nu) and len(h) == 2*r+1 and min(d) > 0
    assert all(g >= lo for g, lo in zip(gaps, minimum_caps(d)))
    value = alternant(d, gaps, r, kernel=series)
    actual = ranks(d, gaps, r, r)[0]
    assert value == actual
    print("h", h, "nu", nu, "terms", sorted(actual.items()), "dimension", sum(actual.values()))


def main():
    for r in range(2, 7):
        pieces = 0
        for d in range(1, r+1):
            answer = matched(d, r)
            assert answer == series_terms(d+r, r), (r, d)
            pieces += len(answer)
        bridge = extra(r)
        assert bridge == series_terms(2*r+1, r), r
        print("r", r, "short terms", pieces, "bridge terms", len(bridge))
        series_terms.cache_clear()
    verify_component((6, 5, 4, 4, 3, 3, 3), (9, 5, 4, 4, 3, 3, 0), 3)


if __name__ == "__main__":
    main()
