"""Extremal and adjacent pieces of fusion, by interpolation on tensor words."""
from collections import Counter
from functools import cache
from itertools import combinations, groupby, permutations, product
from math import prod
from sys import argv
from fusion_rules import conjugate, fusion, padded, partitions, pbw
from truncated_characters import llt, split

PRIME = 1_000_003


class Span:
    def __init__(self):
        self.rows = {}

    def insert(self, vector):
        while vector:
            x = min(vector)
            c = vector[x]
            if x not in self.rows:
                inv = pow(c, -1, PRIME)
                self.rows[x] = {a: b*inv % PRIME for a, b in vector.items()}
                return True
            for j, y in self.rows[x].items():
                v = (vector.get(j, 0)-c*y) % PRIME
                if v:
                    vector[j] = v
                else:
                    vector.pop(j, None)
        return False

    def piece(self, degree):
        for (d, _), row in self.rows.items():
            if d == degree:
                yield {w: x for (j, w), x in row.items() if j == d}


def fillings(shapes):
    """Standard fillings of a tuple, in order of increasing label."""
    cells = [(c, i, j) for c, sh in enumerate(shapes)
             for i, t in enumerate(sh) for j in range(t)]
    index = {v: 1 << i for i, v in enumerate(cells)}
    prev = [index.get((c, i-1, j), 0) | index.get((c, i, j-1), 0)
            for c, i, j in cells]

    def visit(used, word):
        if len(word) == len(cells):
            yield word
        for k, x in enumerate(cells):
            if not used >> k & 1 and not prev[k] & ~used:
                yield from visit(used | (1 << k), word+(x,))
    yield from visit(0, ())


@cache
def alternating(n):
    return [(p, (-1)**sum(x > y for x, y in combinations(p, 2)))
            for p in permutations(range(n))]


def words(shapes, tableau):
    columns = [(c, j, t) for c, sh in enumerate(shapes)
               for j, t in enumerate(conjugate(sh))]
    for group in product(*(alternating(t) for _, _, t in columns)):
        orders = {(c, j): p for ((c, j, _), (p, z)) in zip(columns, group)}
        yield tuple((orders[c, j][i], c) for c, i, j in tableau), prod(z for p, z in group)


def orderings(shapes):
    r = len(shapes)
    h = max(map(len, shapes))
    slots = [[padded(q, h)[i] for q in shapes] for i in range(h)]
    return [tuple(sorted(range(r), key=lambda c: -row[c])) for row in slots]


def interpolated(shapes, points):
    orders = orderings(shapes)
    r = len(shapes)
    rules = {}
    for i, order in enumerate(orders):
        for j, c in enumerate(order):
            rules[i, c] = [(i*r+b, b, prod(points[c]-points[k] for k in order[:b]))
                           for b in range(j+1)]
    n = sum(map(sum, shapes))
    radix = len(orders)*r
    powers = [radix**i for i in range(n)]

    @cache
    def expand(word):
        if not word:
            return [(0, 0, 1)]
        return [(d+j, rank+a*powers[len(word)-1], weight*b)
                for d, rank, weight in expand(word[:-1])
                for a, j, b in rules[word[-1]]]

    span = Span()
    for tableau in fillings(shapes):
        coeff = Counter()
        for w, sign in words(shapes, tableau):
            for d, rank, weight in expand(w):
                coeff[d, rank] += sign*weight
        assert span.insert({x: y % PRIME for x, y in coeff.items() if y % PRIME})
    expand.cache_clear()
    return span


def raw_jets(p, r, d):
    """No support assumption. All mode words with the row totals and degree d."""
    n = sum(p)
    h = len(p)
    radix = r*h
    powers = [radix**i for i in range(n)]
    constraints = {}
    size = 0

    def orders(left):
        if not any(left):
            yield ()
        for i, t in enumerate(left):
            if t:
                for w in orders(left[:i]+(t-1,)+left[i+1:]):
                    yield (i,)+w

    modes = [y for y in product(range(r), repeat=n) if sum(y) == d]
    for rows in orders(p):
        for cols in modes:
            size += 1
            w = sum((r*i+j)*v for i, j, v in zip(rows, cols, powers))
            for i, j, v in zip(rows, cols, powers):
                transfers = [(i, 0, w-q*v, q) for q in range(1, j+1)]
                if i > 0:
                    transfers.append((i, 1, w-r*v, 0))
                for label in transfers:
                    constraints.setdefault(label, {})[w] = 1
    matrix = Span()
    for row in constraints.values():
        matrix.insert(row)
    return size-len(matrix.rows), size


def compare(shapes, p=None):
    r = len(shapes)
    D = sum(i*sum(q) for i, q in enumerate(shapes))
    last = sum(sum(min(x, y) for x, y in zip(a, b))
               for a, b in combinations(shapes, 2))
    assert D >= last
    pts = (0, 1, 3, 2, 6, 4)
    generic = (0, 2, 7, 23, 43, 83)
    spans = [interpolated(shapes, u[:r]) for u in (pts, generic)]
    hist = [Counter(d for d, _ in s.rows) for s in spans]
    assert all(max(h) == last for h in hist)
    for d in {last, D-1}:
        joint = Span()
        for s in spans:
            for w in s.piece(d):
                joint.insert(w)
        assert hist[0][d] == hist[1][d] == len(joint.rows), (shapes, d, hist)
    count = 0
    if p:
        assert hist[0] == llt(shapes) == hist[1]
        for d in [D-1, D]:
            if d < 0:
                continue
            dim, size = raw_jets(p, r, d)
            assert dim == hist[0][d], (shapes, d, dim, hist[0][d])
            count += size
    return hist[0][last], hist[0][D-1], count


def lists(n, r):
    if n == r == 0:
        yield ()
    if r:
        for k in range(1, n-r+2):
            for p in partitions(k, k):
                for rest in lists(n-k, r-1):
                    yield (p,)+rest


def samples(limit):
    for n in range(2, limit+1):
        balanced = general = high = nxt = cols = 0
        for p in partitions(n, n):
            for r in range(2, min(4, p[0])+1):
                x, y, z = compare(split(p, r), p)
                balanced += 1
                high += x
                nxt += y
                cols += z
        for r in range(2, min(4, n)+1):
            for shapes in lists(n, r):
                x, y, _ = compare(shapes)
                general += 1
                high += x
                nxt += y
        print('jets', n, balanced, general, high, nxt, cols, flush=True)

def pieri(shape, m, t, exterior):
    p = padded(shape, m)
    if exterior:
        blocks = [tuple(letters) for _, letters in groupby(p)]
        caps = list(map(len, blocks))
    else:
        caps = [t]+[x-y for x, y in zip(p, p[1:])]
    a = [min(max(t-sum(caps[:i]), 0), s) for i, s in enumerate(caps)]
    out = Counter()
    by_level = {}
    for x in product(*(range(min(t, h)+1) for h in caps)):
        if sum(x) != t:
            continue
        if exterior:
            strip = [int(j < add) for add, h in zip(x, caps) for j in range(h)]
        else:
            strip = x
        nu = tuple(v+y for v, y in zip(p, strip))
        d = sum(max(0, y-z) for y, z in zip(x, a))
        out[nu, d] += 1
        by_level[x] = d

    path = {}
    for x, d in sorted(by_level.items(), key=lambda item: -item[1]):
        choices = []
        for i, j in permutations(range(len(x)), 2):
            if 0 < x[i] <= a[i] and a[j] <= x[j] < caps[j]:
                y = tuple(z+(l == j)-(l == i) for l, z in enumerate(x))
                assert by_level[y] == d+1
                choices.append(1+path[y])
        path[x] = max(choices, default=0)
        tied = [i for i in range(len(a)) if a[i] == x[i]]
        def possible(mask):
            recv = {k for j, k in enumerate(tied) if mask >> j & 1}
            send = sum(z for i, z in enumerate(x) if z <= a[i] and i not in recv)
            room = sum(caps[i]-z for i, z in enumerate(x) if z > a[i] or i in recv)
            return min(send, room)
        assert path[x] == max(possible(mask) for mask in range(1 << len(tied)))
    return out


def comparison(limit):
    for n in range(1, limit+1):
        ex = sy = terms = 0
        for m in range(1, 8):
            for t in range(1, min(n, 7)+1):
                for shape in partitions(n-t, n):
                    if len(shape) > m:
                        continue
                    for exterior in [False, True]:
                        if exterior and t > m:
                            continue
                        if not exterior and m+t > 11:
                            continue
                        b = (1,)*t if exterior else (t,)
                        rule = pieri(shape, m, t, exterior)
                        assert rule == fusion(shape, b, m), (shape, m, t, exterior)
                        terms += len(rule)
                        ex += exterior
                        sy += not exterior
        print('pieri', n, ex, sy, terms, flush=True)
        pbw.cache_clear()


if __name__ == '__main__':
    samples(int(argv[1]))
    comparison(int(argv[2]))
