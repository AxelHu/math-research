"""Three calculations of graded multiplicities, over the integers.

Use python3 tools/fusion_rules.py.  The PBW calculation works for any
pair.  The Demazure formula is used only on squares.  Tests on other
balanced pairs compare PBW and tableaux and are reported separately.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd, prod


def partitions(n, cap):
    if n == 0:
        yield ()
    for x in range(1, min(n, cap)+1):
        for rest in partitions(n-x, x):
            yield (x,)+rest


def padded(lam, m):
    assert len(lam) <= m
    return lam+(0,)*(m-len(lam))


def dimension(lam, m):
    x = padded(lam, m)
    pairs = list(combinations(range(m), 2))
    return (prod(x[i]-x[j]+j-i for i, j in pairs)
            // prod(j-i for i, j in pairs))


def dominant(weight):
    return all(a >= b for a, b in zip(weight, weight[1:]))


def plus(u, v):
    return tuple(a+b for a, b in zip(u, v, strict=True))


class Span:
    """Echelon basis with integer rows, for a rational vector space."""
    def __init__(self):
        self.pivots = {}

    def insert(self, row):
        while row:
            lead = min(row)
            if lead not in self.pivots:
                d = gcd(*row.values())
                new = {k: x//d for k, x in row.items()}
                self.pivots[lead] = new
                return new
            other = self.pivots[lead]
            a, b = other[lead], row[lead]
            d = gcd(a, b)
            a, b = a//d, b//d
            row = {k: x for k in row.keys() | other.keys()
                   if (x := a*row.get(k, 0)-b*other.get(k, 0))}
        return {}


def shift(weight, i, j, r=1):
    result = list(weight)
    result[i] -= r
    result[j] += r
    return tuple(result)


def lower(row, i, j):
    """Apply E_ji to a symmetric product of exterior columns, i < j."""
    result = Counter()
    for columns, c in row.items():
        for k, mask in enumerate(columns):
            if mask >> i & 1 and not (mask >> j & 1):
                between = (mask % (1 << j)) >> (i+1)
                sign = (-1)**between.bit_count()
                new = mask ^ (1 << i) ^ (1 << j)
                # Each height carries a symmetric power. The bit count
                # records the height, so a single sort is enough.
                target = tuple(sorted(columns[:k]+(new,)+columns[k+1:]))
                result[target] += c*sign
    return {k: x for k, x in result.items() if x}


@cache
def pbw(mu, m):
    """A basis of the second module adapted to PBW degree."""
    highest = tuple(sorted((1 << h)-1 for h in conjugate(mu)))
    bases = defaultdict(Span)
    layer = [(padded(mu, m), {highest: 1})]
    levels = []
    while layer:
        new = []
        for w, row in layer:
            v = bases[w].insert(row)
            if v:
                new.append((w, v))
        if not new:
            break
        levels.append(new)
        layer = []
        for w, v in new:
            for i, j in combinations(range(m), 2):
                if w[i] and (u := lower(v, i, j)):
                    layer.append((shift(w, i, j), u))
    assert sum(map(len, levels)) == dimension(mu, m)
    return levels


def fusion(lam, mu, m):
    """Diagonal negative coinvariants. Insert every relation before measuring."""
    lam = padded(lam, m)
    levels = pbw(mu, m)
    bases = defaultdict(Span)
    for step in levels:
        for w, row in step:
            for i in range(m-1):
                r = 1+lam[i]-lam[i+1]
                if w[i] < r:
                    continue
                target = shift(w, i, i+1, r)
                if not dominant(plus(lam, target)):
                    continue
                v = row
                for _ in range(r):
                    v = lower(v, i, i+1)
                bases[target].insert(v)

    result = Counter()
    for degree, step in enumerate(levels):
        for w, row in step:
            nu = plus(lam, w)
            if dominant(nu) and bases[w].insert(row):
                result[nu, degree] += 1
    assert sum(dimension(w, m)*c for (w, _), c in result.items()) == (
        dimension(lam, m)*dimension(mu, m))
    return result


def yam(lam, mu, m):
    # Grow the reading word from its right end, respecting northeast ties.
    order = sorted(((2*(x-y)+u, x, y, u)
                    for u, shape in enumerate((lam, mu))
                    for y, length in enumerate(shape)
                    for x in range(length)), reverse=True)
    indices = {(x, y, u): i for i, (c, x, y, u) in enumerate(order)}
    data = []
    shift = 0
    for c, x, y, u in order:
        later = [i for i, (c2, _, _, _) in enumerate(order) if c2 == c+1]
        shift += sum(y > order[i][2] for i in later)
        data.append((indices.get((x+1, y, u)), indices.get((x, y-1, u)), later))
    ans = Counter()
    weight = [0]*m
    w = []

    def visit(i, inv):
        if i == len(order):
            ans[tuple(weight), inv-shift] += 1
            return
        right, below, later = data[i]
        lo = w[below]+1 if below is not None else 0
        hi = w[right]+1 if right is not None else m
        for a in range(lo, hi):
            if a and weight[a-1] == weight[a]:
                continue
            weight[a] += 1
            w.append(a)
            visit(i+1, inv + sum(a > w[j] for j in later))
            w.pop()
            weight[a] -= 1

    visit(0, 0)
    return ans


def demazure_step(poly, i):
    result = Counter()
    for w, coeff in poly.items():
        a, b = w[i:i+2]
        for j in range(min(a+1, b), max(a+1, b)):
            target = w[:i]+(j, a+b-j)+w[i+2:]
            result[target] += coeff if a >= b else -coeff
    return {w: c for w, c in result.items() if c}


def demazure(lam, m):
    initial = tuple(x for a in padded(lam, m) for x in (a, a))
    poly = {initial: 1}
    for i in range(1, m):
        for j in range(2*i-1, i-1, -1):
            poly = demazure_step(poly, j)
    result = Counter()
    for w, v in poly.items():
        after = plus(w[:m], w[m:])
        rho = [x+m-1-i for i, x in enumerate(after)]
        if len(set(rho)) < m:
            continue
        sign = (-1)**sum(a < b for a, b in combinations(rho, 2))
        nu = tuple(a-m+1+i for i, a in enumerate(sorted(rho, reverse=True)))
        result[nu, sum(lam)-sum(w[m:])] += v*sign
    return Counter({k: v for k, v in result.items() if v})


def conjugate(lam):
    return tuple(sum(a > j for a in lam) for j in range(max(lam, default=0)))


def test_squares():
    for m in range(1, 7):
        total = terms = count = 0
        for n in range(11):
            for lam in partitions(n, n):
                if len(lam) > m or dimension(lam, m) > 750:
                    continue
                expected = fusion(lam, lam, m)
                assert expected == demazure(lam, m), (lam, m, 'Demazure')
                assert expected == yam(lam, lam, m), (lam, m, 'tableaux')
                total += sum(expected.values())
                terms += len(expected)
                count += 1
            pbw.cache_clear()
        print('square', m, 'letters', count, 'shapes', terms, 'entries', total, 'summands')


def test_reversal():
    for n in range(1, 10):
        count = terms = 0
        for lam in partitions(n, n):
            if lam[0] < len(lam):
                continue
            mu = conjugate(lam)
            left = yam(lam, lam, 2*len(lam))
            right = yam(mu, mu, 2*len(mu))
            dual = Counter({(padded(conjugate(w), 2*len(mu)), n-j): c
                            for (w, j), c in left.items()})
            assert right == dual, lam
            count += 1
            terms += len(dual)
        print('reversal', n, 'boxes', count, 'shapes', terms, 'entries')


def test_balanced():
    for n in range(2, 18):
        count = terms = total = 0
        for shape in partitions(n, n):
            m = min(6, len(shape)+2)
            if len(shape) >= m:
                continue
            a = tuple((x+1)//2 for x in shape)
            b = tuple(x//2 for x in shape if x >= 2)
            if not b or a == b or dimension(a, m)*dimension(b, m) > 200000:
                continue
            f = fusion(a, b, m)
            assert yam(a, b, m) == f, (a, b, m)
            count += 1
            terms += len(f)
            total += sum(f.values())
        pbw.cache_clear()
        print('unequal balanced', n, 'boxes', count, 'pairs', terms, 'entries', total, 'summands')


if __name__ == '__main__':
    test_squares()
    test_reversal()
    test_balanced()
