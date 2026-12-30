"""Independent finite checks for Graphic Cox--Nagata rings.

No CAS. We use integers in both presentations, and F_10007 for
a separate calculation in the differential power ideal.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from random import Random

FIELD = 10007


def vertices(n):
    return range(n)


def complete(n):
    return tuple(combinations(vertices(n), 2))


def connected(n, edges):
    known = {0}
    for _ in range(n):
        for i, j in edges:
            if i in known or j in known:
                known.update((i, j))
    return len(known) == n


def pieces(n, edges):
    """Monomials are sorted tuples. Edge variables are negative and
    cuts are bit sets. Use vertex n-1 as root."""
    root_bit = 1 << (n-1)
    all_bits = 2*root_bit - 1
    cuts = range(1, root_bit)

    def crossing(a, b):
        e = []
        for t, (i, j) in enumerate(edges):
            if (a >> i & 1 and b >> j & 1) or (b >> i & 1 and a >> j & 1):
                e.append(t - len(edges))
        return tuple(e)

    for a, b in combinations(cuts, 2):
        union = a | b
        meet = a & b
        if not meet:
            c = all_bits ^ union
            yield (crossing(a, b) + (union,),
                   crossing(b, c) + (a,), crossing(a, c) + (b,))
        elif a != meet and b != meet:
            c, d = a ^ meet, b ^ meet
            yield ((a, b),
                   crossing(c, d)*2 + (meet, union),
                   crossing(meet, all_bits ^ union)*2 + tuple(sorted((c, d))))


def factor(a, b):
    """Subtract a submultiset b from a."""
    out = list(a)
    for x in b:
        out.remove(x)
    return tuple(out)


def multiply(a, b):
    return tuple(sorted(a+b))


def presentation(n, edges, toric):
    # Check images using expanded elementary products of y's.
    @cache
    def image(m):
        edge_weight = [0]*len(edges)
        coeff = Counter({(): 1})
        for a in m:
            if a < 0:
                edge_weight[a] += 1
                continue
            for t, (i, j) in enumerate(edges):
                if (a >> i ^ a >> j) & 1:
                    edge_weight[t] += 1
            ids = [j for j in vertices(n-1) if a >> j & 1]
            if toric:
                ids = ids[-1:]
            out = Counter()
            for b, c in coeff.items():
                for j in ids:
                    out[multiply(b, (j,))] += c
            coeff = out
        return tuple(edge_weight), coeff

    def weight(m):
        return sum(a.bit_count()*(2*n - a.bit_count()) for a in m if a > 0)

    lookup = defaultdict(list)
    heads = {}
    rules = []
    for m, f, g in pieces(n, edges):
        f, g = tuple(sorted(f)), tuple(sorted(g))
        assert len(set(m)) == len(m)
        assert weight(m) > max(weight(f), weight(g))
        assert image(m)[0] == image(f)[0] == image(g)[0]
        terms = [f, g]
        if toric:
            terms = [q for q in terms if image(q) == image(m)]
            assert len(terms) == 1
        assert sum((image(q)[1] for q in terms), Counter()) == image(m)[1]
        # A sparse graph can have several three-block reductions
        # with exactly the same head. Test all of these overlaps too.
        rules.append((m, terms))
        if m not in heads:
            heads[m] = terms
            lookup[m[-1]].append(m)

    @cache
    def normal(m):
        for a in sorted(set(m)):
            if a <= 0:
                continue
            for head in lookup[a]:
                if all(x in m for x in head):
                    rem = factor(m, head)
                    return sum((normal(multiply(rem, z)) for z in heads[head]), Counter())
        return Counter({m: 1})

    # Products of coprime initial monomials need no S-pair reduction.
    # For the others we expand both reductions of the lcm over Z.
    jobs = 0
    for (f, ff), (g, gg) in combinations(rules, 2):
        shared = tuple(set(f) & set(g))
        if shared:
            left = factor(g, shared)
            right = factor(f, shared)
            a = sum((normal(multiply(left, h)) for h in ff), Counter())
            b = sum((normal(multiply(right, h)) for h in gg), Counter())
            assert a == b
            jobs += 1
    counts = len(rules), jobs
    normal.cache_clear()
    image.cache_clear()
    return counts


def pairs_check(n, edges):
    x = presentation(n, edges, False)
    y = presentation(n, edges, True)
    assert x == y
    return x


def check_relations():
    for n in range(2, 6):
        edges = complete(n)
        tested = jobs = 0
        for mask in range(1 << len(edges)):
            e = tuple(g for i, g in enumerate(edges) if mask >> i & 1)
            if connected(n, e):
                rules, pairs = pairs_check(n, e)
                tested += 1
                jobs += pairs
        print("all connected labelled graphs", n, tested, "rules per graph", rules,
              "critical pairs per presentation", jobs)
    print("K6 rules and critical pairs per presentation", pairs_check(6, complete(6)))


def matrix(n, edges, lengths):
    """Missing edges have capacity greater than any simple path."""
    missing = 1 + sum(lengths)
    w = [[missing]*n for _ in range(n)]
    for (i, j), x in zip(edges, lengths):
        w[i][j] = w[j][i] = x
    return tuple(tuple(row) for row in w)


def eliminate(w, k):
    r = range(1, len(w))
    return tuple(tuple(min(w[i][j], w[0][i] + w[0][j] - 2*k)
                       if i != j else 0 for j in r) for i in r)


@cache
def series(w):
    if len(w) == 1:
        return (1,)
    out = Counter()
    for k in range(min(w[0][1:])+1):
        for i, c in enumerate(series(eliminate(w, k))):
            out[i+k] += c
    return tuple(out[j] for j in range(max(out)+1))


def direct(w):
    """Reduce all bounded multiples of (x_i-x_j)^(l_ij+1).
    The last vertex is the root. No power is required there."""
    n = len(w)
    box = [w[i][-1]+1 for i in vertices(n-1)]
    basis = list(product(*(range(a) for a in box)))
    dim = Counter(map(sum, basis))
    rows = {}

    def insert(row):
        while row:
            h = max(row)
            c = row[h]
            if h not in rows:
                inv = pow(c, -1, FIELD)
                rows[h] = {a: (v*inv) % FIELD for a, v in row.items()}
                dim[sum(h)] -= 1
                return
            for a, b in rows[h].items():
                z = (row.get(a, 0) - c*b) % FIELD
                if z:
                    row[a] = z
                else:
                    row.pop(a, None)

    for i, j in complete(n-1):
        d = w[i][j]+1
        for b in basis:
            row = {}
            for p in range(max(0, d+b[j]-box[j]+1), min(d+1, box[i]-b[i])):
                a = list(b)
                a[i] += p
                a[j] += d-p
                # Expand (x_j - x_i)^d on b.
                row[tuple(a)] = comb(d, p)*(-1)**p % FIELD
            insert(row)
    return tuple(dim[j] for j in range(max(i for i, c in dim.items() if c)+1))


def check_weights():
    rng = Random(65031)
    for n, labels in ((2, range(5)), (3, range(6)), (4, range(4)),
                      (5, (1, 2))):
        tested = 0
        edges = complete(n)
        for lengths in product(labels, repeat=len(edges)):
            w = matrix(n, edges, lengths)
            assert direct(w) == series(w)
            tested += 1
        print("arbitrary capacities", n, tested)
    for n in (5, 6, 7):
        for _ in range(50):
            w = matrix(n, complete(n), [rng.randint(1, 3) for _ in complete(n)])
            p = list(vertices(n))
            rng.shuffle(p)
            v = tuple(tuple(w[i][j] for j in p) for i in p)
            assert direct(w) == series(w) == series(v)
        print("random with a change of root and order", n, 50)
    series.cache_clear()


def pinned(d):
    """The last coordinate is zero. Use tight directed bounds."""
    n = len(d)
    ranges = [range(-d[i][-1], d[-1][i]+1) for i in vertices(n-1)]
    for x in product(*ranges):
        y = x + (0,)
        if all(y[j]-y[i] <= d[i][j] for i in vertices(n) for j in vertices(n)):
            yield y[:-1]


def compress(paths):
    paths = list(paths)
    for i in range(len(paths[0])):
        counts = Counter(x[:i] + x[i+1:] for x in paths)
        paths = [row[:i] + (k,) + row[i:] for row, b in counts.items() for k in range(b)]
    cnt = Counter(map(sum, paths))
    return tuple(cnt[i] for i in range(max(cnt)+1))


def metric(d):
    d = [list(u) for u in d]
    for k in vertices(len(d)):
        for i in vertices(len(d)):
            for j in vertices(len(d)):
                d[i][j] = min(d[i][j], d[i][k]+d[k][j])
    return tuple(tuple(row) for row in d)


def compare(d, m):
    w = tuple(tuple(m*x for x in row) for row in d)
    widths = tuple(tuple(a+b for a, b in zip(row, col)) for row, col in zip(w, zip(*w)))
    return series(widths), compress(pinned(w))


def check_alcoves():
    # All tight directed 3 by 3 arrays with off-diagonal entries 0,1,2.
    good = exceptions = 0
    cases = set()
    for a, b, c, d, e, f in product(range(3), repeat=6):
        m = metric(((0, a, b), (c, 0, d), (e, f, 0)))
        if m in cases:
            continue
        cases.add(m)
        gap = abs(m[0][1]+m[1][2]+m[2][0] - m[1][0]-m[2][1]-m[0][2])
        for t in (1, 2, 3):
            outer, inner = compare(m, t)
            assert (inner == outer) == (gap*t <= 1)
        good += (gap == 0)
        exceptions += (gap == 1)
    print("tight triangles", len(cases), "centred", good, "scale-one extras", exceptions)
    d = ((0, 2, 2, 2), (2, 0, 2, 3), (2, 1, 0, 2), (2, 2, 1, 0))
    assert d == metric(d)
    for i, j, k in combinations(vertices(4), 3):
        assert abs(d[i][j]+d[j][k]+d[k][i] - d[j][i]-d[k][j]-d[i][k]) <= 1
    outer, inner = compare(d, 1)
    assert sum(inner) < sum(outer)
    print("four labels, no initial triangle gap above one", outer, inner)
    for m in (1, 2):
        d = ((0, 0, 0), (1, 0, 0), (1, 1, 0))
        print("unit simplex at scale", m, *compare(d, m))
    rng = Random(65033)
    for n in (4, 5, 6):
        for _ in range(30):
            a = [[0]*n for _ in vertices(n)]
            centre = [rng.randrange(2) for _ in vertices(n)]
            for i, j in complete(n):
                a[i][j] = rng.randint(1, 2)
                a[j][i] = a[i][j] + centre[i]-centre[j]
            d = metric(a)
            outer, inner = compare(d, 1)
            assert outer == inner
        print("centred pinned samples", n, 30)


def normal_distances(width):
    """Enumerate laminar products directly, without vertex elimination.
    A repeated descendant set is allowed. The root is last."""
    n = len(width)
    cuts = range(1, 1 << (n-1))
    edges = complete(n)
    values = tuple(width[i][j] for i, j in edges)
    indicators = {a: tuple((a >> i ^ a >> j) & 1 for i, j in edges)
                  for a in cuts}
    members = {a: set(i for i in vertices(n-1) if a >> i & 1) for a in cuts}

    def normal(tree, slack):
        tight = [e for e, x in zip(edges, slack) if not x]
        for a in set(tree):
            if not a & (a-1):
                continue
            group = members[a]
            reach = {min(group)}
            for _ in range(len(group)-1):
                for i, j in tight:
                    if i in group and j in group and (i in reach or j in reach):
                        reach.update((i, j))
            if reach != group:
                return False
        return True

    def visit(tree, slack):
        if normal(tree, slack):
            yield tuple(a-b for a, b in zip(values, slack))
        start = tree[-1] if tree else 1
        for a in range(start, cuts.stop):
            if any((a & b) not in (0, b) for b in tree):
                continue
            left = tuple(x-y for x, y in zip(slack, indicators[a]))
            if min(left) >= 0:
                yield from visit(tree + (a,), left)

    distances = list(visit((), values))
    assert len(set(distances)) == len(distances) == sum(series(width))
    return distances


def cycle_bounds(width):
    n = len(width)
    edges = complete(n)
    trees = normal_distances(width)
    best = {}
    for k in range(3, n+1):
        for labels in combinations(vertices(n), k):
            for tail in permutations(labels[1:]):
                if tail[-1] < tail[0]:
                    continue
                path = (labels[0],) + tail + (labels[0],)
                cycle = tuple(zip(path, path[1:]))
                indices = [edges.index(tuple(sorted(pair))) for pair in cycle]
                best[cycle] = (sum(width[i][j] for i, j in cycle)
                               - max(sum(t[pos] for pos in indices) for t in trees))
    return best


def check_cycles():
    # Generate tight four-label bounds with entries in {0,1,2}.
    # Retain only one representative under integral translation:
    # d[0][i]=0. Compute the comparison count by direct enumeration.
    n = 4
    ordered = [(i, j) for i in vertices(n) for j in vertices(n) if i != j]
    triples = list(permutations(vertices(n), 3))
    seen = set()
    by_width = {}
    equal = failed = hidden = total = 0
    d = [[0]*n for i in vertices(n)]
    for values in product(range(3), repeat=len(ordered)):
        for (i, j), x in zip(ordered, values):
            d[i][j] = x
        if any(d[i][k] > d[i][j]+d[j][k] for i, j, k in triples):
            continue
        total += 1
        key = tuple(d[i][j]+d[0][i]-d[0][j] for i, j in ordered)
        if key in seen:
            continue
        seen.add(key)
        w = tuple(tuple(d[i][j]+d[j][i] for j in vertices(n)) for i in vertices(n))
        if w not in by_width:
            by_width[w] = cycle_bounds(w)
        witness = [cycle for cycle, b in by_width[w].items()
                   if abs(sum(d[i][j]-d[j][i] for i, j in cycle)) > b]
        assert bool(witness) == (sum(series(w)) > len(list(pinned(d))))
        if witness:
            failed += 1
            if all(abs(d[i][j]+d[j][k]+d[k][i]-d[j][i]-d[k][j]-d[i][k]) <= 1
                   for i, j, k in triples):
                hidden += 1
                assert all(len(cycle) == 4 for cycle in witness)
        else:
            equal += 1
    print("cycle test on four labels", total, "up to translation", len(seen),
          "widths", len(by_width), "equal", equal, "strict", failed,
          "strict invisible on triples", hidden)
    assert equal + failed == len(seen)


def main():
    if not __debug__:
        raise RuntimeError("The checks require assertions")
    check_weights()
    check_alcoves()
    check_relations()
    check_cycles()


if __name__ == "__main__":
    main()
