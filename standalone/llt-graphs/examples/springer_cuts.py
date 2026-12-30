"""Marked-matrix and tableau checks over the rationals and integers.

Run python3 tools/springer_cuts.py 10 6 15 from the repository root.
"""
from collections import Counter
from functools import cache
from itertools import accumulate, combinations, product
from sys import argv
from fusion_rules import Span, conjugate, partitions
from truncated_characters import split
from jet_top_check import schur


@cache
def flows(d, start=0):
    """All multiset decompositions of d into forward intervals."""
    if min(d, default=0) < 0:
        return ()
    if not any(d):
        return ((),)
    i = next(a for a, x in enumerate(d) if x)
    out = []
    for j in range(max(i+1, start), len(d)+1):
        rest = d[:i]+tuple(x-1 for x in d[i:j])+d[j:]
        for tail in flows(rest, j if rest[i] else 0):
            out.append(((0, i, j),)+tail)
    return tuple(out)


def marked(d):
    for i, j in product(range(len(d)+1), repeat=2):
        rest = tuple(x-int(i <= a < j)+int(j <= a < i) for a, x in enumerate(d))
        for tail in flows(rest):
            yield tail+((1, i, j),)


@cache
def derivative(mon, i, order):
    if not order:
        return {mon: 1}
    ans = Counter()
    for k, (mark, a, b) in enumerate(mon):
        for valid, sign, x, y in ((a == i, 1, i+1, b), (b == i+1, -1, a, i)):
            if not valid or (not mark and x >= y):
                continue
            new = tuple(sorted(mon[:k]+((mark, x, y),)+mon[k+1:]))
            for term, c in derivative(new, i, order-1).items():
                ans[term] += sign*c
    return {u: v for u, v in ans.items() if v}


def equations(mon, gaps):
    return {(i, term): x for i, cap in enumerate(gaps)
            for term, x in derivative(mon, i, cap+1).items()}


def power(mon, r):
    _, a, b = mon[-1]
    if a < b:
        for inner in combinations(range(a+1, b), r-1):
            path = (a,)+inner+(b,)
            edges = tuple((0, i, j) for i, j in zip(path, path[1:]))
            yield tuple(sorted(mon[:-1]+edges))


@cache
def numerator(d, gaps):
    ans = Counter()
    tests = Span()
    for mon in flows(d):
        if not tests.insert(equations(mon, gaps)):
            ans[len(mon)] += 1
    return ans


@cache
def quotient(d, gaps, r):
    ans = numerator(d, gaps).copy()
    if r > len(d):
        return ans
    joint = Span()
    for mon in marked(d):
        grade = len(mon)-1+r
        if not numerator(d, gaps)[grade]:
            continue
        v = equations(mon, gaps)
        v.update({(len(d), t): 1 for t in power(mon, r)})
        # Pivots after all test rows detect the image on the joint kernel.
        pivot = joint.insert(v)
        if pivot and min(pivot)[0] == len(d):
            ans[grade] -= 1
    assert min(ans.values(), default=0) >= 0
    return +ans


def binary(d, gaps, r):
    assert set(d) <= {0, 1}
    ans = Counter()
    for s in product(*[range(x+1) for x in d]):
        if any(d[i] and not s[i] and (not i or not d[i-1]) for i in range(len(s))):
            continue
        if any(d[i] and d[i+1] and not gaps[i] and s[i] < s[i+1]
               for i in range(len(s)-1)):
            continue
        if '1'*r not in ''.join(map(str, s)):
            ans[sum(s)] += 1
    return ans


def lltdesc(shapes):
    r = len(shapes)

    def key(cell):
        c, i, j = cell
        return (j-i)*r+c, j

    cells = sorted(((c, i, j) for c, shape in enumerate(shapes)
                    for i, a in enumerate(shape) for j in range(a)), key=key)
    bits = {cell: 1 << j for j, cell in enumerate(cells)}
    prev = [bits.get((c, i-1, j), 0) | bits.get((c, i, j-1), 0)
            for c, i, j in cells]
    edges = [sum(bits[y] for y in cells if 0 < key(y)[0]-key(x)[0] < r)
             for x in cells]
    shift = sum(1 for i, x in enumerate(cells) for y in cells
                if edges[i] & bits[y] and x[1] > y[1])
    states = {(0, -1, -shift, 0): 1}
    for step in range(len(cells)):
        target = Counter()
        for (mask, last, d, desc), count in states.items():
            for j, pred in enumerate(prev):
                if mask & (1 << j) or mask & pred != pred:
                    continue
                cost = (mask & edges[j]).bit_count()
                descent = 1 << (step-1) if j < last else 0
                target[mask | (1 << j), j, d+cost, desc | descent] += count
        states = target
    result = Counter()
    for (_, _, degree, desc), count in states.items():
        result[desc, degree] += count
    return result


def expand(shapes, labels):
    """Recover Schur coefficients triangularly, then check all descents."""
    total = lltdesc(shapes)
    degrees = {d for _, d in total}
    assert min(degrees) == 0
    ans = {}
    for lam in labels:
        D = sum(1 << (x-1) for x in accumulate(lam[:-1]))
        coeff = Counter({d: total[D, d] for d in degrees if total[D, d]})
        assert min(coeff.values(), default=0) >= 0
        if not coeff:
            continue
        ans[lam] = coeff
        for descent, a in schur(lam).items():
            for d, b in coeff.items():
                total[descent, d] -= a*b
    assert not any(total.values()), (shapes, total.most_common(3))
    return ans


def examples(max_n, max_width):
    total = Counter()
    for n in range(1, max_n+1):
        labels = sorted(partitions(n, n), reverse=True)
        count = Counter()
        for P in labels:
            h = conjugate(P)
            p = len(h)
            pairs = {}
            for lam in labels:
                nu = conjugate(lam)
                if len(nu) > p:
                    continue
                nu = nu+(0,)*(p-len(nu))
                d = tuple(accumulate(a-b for a, b in zip(nu, h)))[:-1]
                if min(d, default=0) < 0:
                    continue
                gaps = tuple(a-b for a, b in zip(nu, nu[1:]))
                pairs[lam] = d, gaps
            for r in range(1, p+1):
                table = expand(split(P, r), labels)
                assert set(table) <= set(pairs)
                count['tuples'] += 1
                for lam, (d, gaps) in pairs.items():
                    exact = table.get(lam, Counter())
                    if max(d, default=0) <= 1:
                        test = binary(d, gaps, r)
                        assert test == exact, (P, lam, r, test, exact)
                        count['strips'] += 1
                    if p <= max_width and max(d, default=0) <= 2:
                        test = quotient(d, gaps, r)
                        assert test == exact, (P, lam, r, test, exact)
                        count['matrix'] += 1
        print('size', n, dict(count), flush=True)
        total.update(count)
        derivative.cache_clear()
    print('all', dict(total))


@cache
def untied(t, r):
    if not t:
        return 1
    return sum(untied(t-j, r) for j in range(1, t+1) if j % r)


def strings(w, r):
    counts = Counter({1: 1}) if r > 1 else Counter()
    for tie in (False,)+w:
        nxt = Counter()
        for run, total in counts.items():
            nxt[0] += total
            if run+1 < r and not (tie and run == 0):
                nxt[run+1] += total
        counts = nxt
    return sum(counts.values())


def long_runs(t):
    count = 0
    for size in range(2, t+1):
        for w in product((0, 1), repeat=size-2):
            for r in range(1, size+2):
                @cache
                def weyl(i):
                    z = untied(size-i, r)
                    for j in range(i+1, size-1):
                        if w[j-1]:
                            z -= untied(j-i, r)*weyl(j+1)
                    return z

                assert weyl(0) == strings(w, r), (w, r)
                weyl.cache_clear()
                count += 1
    print('intervals', count)


if __name__ == '__main__':
    examples(int(argv[1]), int(argv[2]))
    long_runs(int(argv[3]))
