"""Check the stable numerator, Hecke movement and alternating readout.

Run with Python 3.10 or newer in the repository root.
"""
from collections import Counter
from functools import cache
from itertools import accumulate, combinations, product

from cut_walls import costs, flows, minimum_caps, ranks
from springer_cuts import expand, partitions, conjugate, split


def clean(poly):
    return Counter({m: v for m, v in poly.items() if v})


def step(poly, i):
    """T_i on (x-exponents, q-degree), with integer coefficients."""
    out = Counter()
    for (e, d), v in poly.items():
        a, b = e[i:i+2]
        def add(x, y, degree, c):
            out[e[:i]+(x, y)+e[i+2:], degree] += c
        add(b, a, d, v)
        for k in range(min(a, b)+1, max(a, b)+1):
            c = v if a > b else -v
            add(k, a+b-k, d, c)
            add(k, a+b-k, d+1, -c)
    return clean(out)


def seed(p, r):
    labels = [j for c in reversed(range(r)) for j in range(c, p, r)]
    poly = Counter({((0,)*p, 0): 1})
    for i, j in combinations(range(p), 2):
        if (labels[i]-labels[j]) % r:
            continue
        out = Counter()
        for (e, d), v in poly.items():
            for k, extra, sign in ((j, 0, 1), (i, 1, -1)):
                out[e[:k]+(e[k]+1,)+e[k+1:], d+extra] += v*sign
        poly = clean(out)
    return labels, poly


@cache
def numerator(p, r):
    labels, poly = seed(p, r)
    for target in range(p):
        k = labels.index(target)
        for i in reversed(range(target, k)):
            poly = step(poly, i)
            labels[i], labels[i+1] = labels[i+1], labels[i]
    assert labels == list(range(p))
    return poly


def check_wheels(p, r):
    poly = numerator(p, r)
    tested = 0
    for indices in combinations(range(p), r+1):
        out = Counter()
        for (e, d), v in poly.items():
            rest = tuple(e[k] for k in range(p) if k not in indices)
            out[rest, d + sum(j*e[k] for j, k in enumerate(indices))] += v
        assert not clean(out)
        tested += 1
    return tested


@cache
def series_terms(p, r):
    terms = Counter()
    for (e, d), v in numerator(p, r).items():
        cuts = []
        weight = 0
        for i, x in enumerate(e):
            weight += x-i//r
            cuts.append(weight)
        assert not cuts or min(cuts) >= 0 and not cuts[-1]
        terms[tuple(cuts[:-1]), d] += v
    assert terms[(0,)*(p-1), 0] == 1
    return clean(terms)


@cache
def unrestricted(d):
    return Counter(map(len, flows(d)))


def subtract(d, c):
    return tuple(x-y for x, y in zip(d, c))


@cache
def expand_series(d, r):
    ans = Counter()
    for (u, k), v in series_terms(len(d)+1, r).items():
        f = subtract(d, u)
        if min(f, default=0) < 0:
            continue
        for j, b in unrestricted(f).items():
            ans[j+k] += v*b
    return clean(ans)


def alternant(d, caps, r, kernel=expand_series):
    ans = Counter()
    for shift, sign in costs(caps):
        v = subtract(d, shift)
        if min(v, default=0) >= 0:
            ans.update({j: sign*m for j, m in kernel(v, r).items()})
    return clean(ans)


def tableaux(limit=9):
    shapes = components = 0
    for n in range(1, limit+1):
        labels = sorted(partitions(n, n), reverse=True)
        for P in labels:
            h = conjugate(P)
            p = len(h)
            for r in range(1, p+1):
                if p > 6:
                    continue
                ans = expand(split(P, r), labels)
                shapes += 1
                for label in labels:
                    v = conjugate(label)
                    if len(v) > p:
                        assert label not in ans
                        continue
                    nu = v + (0,)*(p-len(v))
                    cuts = tuple(accumulate(subtract(nu, h)))[:-1]
                    caps = subtract(nu[:-1], nu[1:])
                    a = alternant(cuts, caps, r)
                    assert ans.get(label, {}) == a, (P, label, r, ans.get(label), a)
                    components += 1
    print("Tableau tuples and components", shapes, components)


def cross_check():
    total = 0
    for n, bound in [(3, 5), (4, 3), (5, 2), (6, 2)]:
        for r in range(2, n+1):
            count = 0
            for d in product(range(1, bound+1), repeat=n):
                if len(flows(d)) > 2000:
                    continue
                for caps in product(*(range(y, max(x, y)+1)
                                      for x, y in zip(d, minimum_caps(d)))):
                    if d == caps:
                        continue
                    expected = alternant(d, caps, r)
                    assert expected == ranks(d, caps, r, r)[0], (r, d, caps, expected)
                    count += 1
            print("Shear", n, r, count)
            total += count
        ranks.cache_clear()
        flows.cache_clear()
        costs.cache_clear()
    print("Shear total", total)


if __name__ == "__main__":
    n_wheels = count = 0
    for p in range(1, 10):
        for r in range(1, p+1):
            if r == 1 and p > 6 or r == 2 and p > 8:
                continue
            a = series_terms(p, r)
            b = Counter({(d[1:], k): n for (d, k), n in a.items() if not d or not d[0]})
            assert b == series_terms(p-1, r)
            count += 1
            n_wheels += check_wheels(p, r)
    print("Numerators and wheel tests", count, n_wheels)
    tableaux(10)
    cross_check()
