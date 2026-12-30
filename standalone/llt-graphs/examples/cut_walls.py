"""Exact rational tests of the shear on kernels and successive walls.

Run python3 tools/cut_walls.py.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial

from springer_cuts import Span, derivative, flows, numerator, power, quotient
from unit_cuts import costs


@cache
def marked_flows(d, width):
    out = set()
    for flow in flows(d):
        for m, (_, i, j) in enumerate(flow):
            if j-i >= width:
                out.add(flow[:m]+flow[m+1:]+((1, i, j),))
    return tuple(sorted(out))


@cache
def shear(mon, i, order, width):
    # The mark remains last. Off-ideal entries vanish upon restriction.
    scale = factorial(order)
    return {u: x//scale for u, x in derivative(mon, i, order).items()
            if u[-1][2]-u[-1][1] >= width}


@cache
def ranks(d, caps, r, width, at=-1):
    """Eliminate the tests, substitution and leading coefficient in this order."""
    p = len(d)+1
    ans = numerator(d, caps).copy()
    syz, lifted = Counter(), Counter()
    system = Span()
    for mon in marked_flows(d, width):
        degree = len(mon)-1+r
        row = {(i, t): x for i, g in enumerate(caps) if g < d[i]
               for t, x in shear(mon, i, g+1, width).items()}
        row.update({(p, t): 1 for t in power(mon, r)})
        if at != -1:
            row.update({(p+1, t): x for t, x in shear(mon, at, d[at], width).items()})
        pivot = system.insert(row)
        kind = min(pivot)[0] if pivot else p+2
        if kind == p:
            ans[degree] -= 1
        if kind > p:
            syz[degree] += 1
        if kind == p+1:
            lifted[degree] += 1
    assert min(ans.values(), default=0) >= 0
    return +ans, +syz, +lifted


def weyl(d, caps, r):
    def count(weight):
        return sum(all((j-i) % r for _, i, j in f) for f in flows(weight))
    return sum(sign*count(tuple(x-y for x, y in zip(d, cost)))
               for cost, sign in costs(caps) if all(x >= y for x, y in zip(d, cost)))


def minimum_caps(d):
    padded = (0,)+d+(0,)
    return tuple(max(0, 2*y-x-z) for x, y, z in zip(padded, d, padded[2:]))


def split(d, caps, where):
    d, caps = list(d), list(caps)
    for i in where:
        caps[i-1] += d[i]
        caps[i+1] += d[i]
        d[i] = 0
    return tuple(d), tuple(caps)


def independent(d, caps, cuts, r):
    total = Counter()
    subsets = 0
    for size in range(len(cuts)+1):
        for selected in combinations(cuts, size):
            if any(a+1 == b for a, b in zip(selected, selected[1:])):
                continue
            v, c = split(d, caps, selected)
            term = ranks(v, c, r, r)[0]
            total.update({j: (-1)**size*n for j, n in term.items()})
            subsets += 1
    assert min(total.values(), default=0) >= 0
    return +total, subsets


def wall(d, caps, i, r, full):
    k = d[i]
    assert d[i-1] >= k and d[i+1] >= k and caps[i] == k-1
    assert all(x <= y for x, y in zip(minimum_caps(d), caps))
    raised = caps[:i]+(k,)+caps[i+1:]
    v, c = split(d, caps, (i,))
    original = ranks(d, caps, r, 1)[0]
    larger, _, image = ranks(d, raised, r, 1, i)
    small, kernel, _ = ranks(v, c, r, 1)
    assert image == kernel
    assert original+small == larger
    assert original == ranks(d, caps, r, r)[0]
    assert larger == ranks(d, raised, r, r)[0]
    if full:
        assert quotient(d, caps, r) == original
        assert quotient(d, raised, r) == larger
    assert weyl(d, raised, r) == weyl(d, caps, r)+weyl(v, c, r)
    assert weyl(d, caps, r) == sum(original.values())
    return int(bool(small)), int(bool(kernel)), sum(kernel.values())


def positive(d, cuts, r):
    base = list(minimum_caps(d))
    for i in cuts:
        base[i] = d[i]-1
    y = {}
    for t in range(len(cuts)+1):
        for T in combinations(cuts, t):
            caps = tuple(x+int(i in T) for i, x in enumerate(base))
            actual = ranks(d, caps, r, r)[0]
            if all(j > i+1 for i, j in zip(T, T[1:])):
                y[T] = ranks(*split(d, base, T), r, r)[0]
            pred = sum((term for S, term in y.items() if set(S) <= set(T)), Counter())
            assert actual == pred
            print('mixed', T, sorted(y.get(T, {}).items()))


def main():
    totals = Counter()
    for n in (3, 4, 5):
        bound = {3: 5, 4: 3, 5: 2}[n]
        for d in product(range(1, bound+1), repeat=n):
            if sum(d) > (12 if n == 3 else 9):
                continue
            low = minimum_caps(d)
            for i in range(1, n-1):
                k = d[i]
                if min(d[i-1], d[i+1]) < k:
                    continue
                for t in range(2):
                    caps = tuple((k-1 if j == i else max(low[j], t*d[j])) for j in range(n))
                    if t and all(x == y or j == i for j, (x, y) in enumerate(zip(low, caps))):
                        continue
                    for r in range(2, n+1):
                        full = sum(d) <= 6 and n <= 4
                        ok, nonzero, dim = wall(d, caps, i, r, full)
                        totals['wall'] += 1
                        totals['k'+str(k)] += 1
                        totals['positive_split'] += ok
                        totals['positive_kernel'] += nonzero
                        totals['first_syzygies'] += dim
                        totals['full_mark'] += int(full)
    print('wall tests', sorted(totals.items()), flush=True)
    positive((2,)*5, (1, 2, 3), 3)
    for d, cuts, r in (
        ((1, 1, 1, 1, 1, 1, 1, 1), tuple(range(1, 7)), 3),
        ((2, 1, 2, 1, 2, 1, 2), (1, 3, 5), 3),
        ((1, 1, 1, 2, 1, 1, 1), (1, 2, 4, 5), 3),
        ((2, 2, 2, 2, 2), (1, 2, 3), 3),
        ((3, 2, 3, 2, 3), (1, 3), 4),
        ((3, 3, 3, 3), (1, 2), 3),
    ):
        caps = list(minimum_caps(d))
        for i in cuts:
            caps[i] = d[i]
        pred, terms = independent(d, tuple(caps), cuts, r)
        for i in cuts:
            caps[i] -= 1
        actual = ranks(d, tuple(caps), r, r)[0]
        assert pred == actual
        assert sum(actual.values()) == weyl(d, tuple(caps), r)
        print(d, r, terms, sorted(actual.items()), flush=True)


if __name__ == '__main__':
    main()
