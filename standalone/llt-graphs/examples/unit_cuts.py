"""Exact checks for one crossing, the marked corner and the graded product.

Run python3 tools/unit_cuts.py from the repository root. Standard library only.
"""
from collections import Counter
from functools import cache
from itertools import accumulate, combinations, permutations, product
from springer_cuts import Span, derivative, equations, flows, marked, quotient


@cache
def paths(i, j, k):
    if k == 0:
        return ((),) if i == j else ()
    if j-i < k:
        return ()
    out = []
    for t in combinations(range(i+1, j), k-1):
        seq = (i,)+t+(j,)
        out.append(tuple((0, s, v) for s, v in zip(seq, seq[1:])))
    return out


def matrix_image(b, mon, kind, k):
    if kind == 'trace':
        for i in range(b):
            for j in range(i+k, b):
                for edges in paths(i, j, k):
                    yield tuple(sorted(mon+edges))+((1, j, i),)
    else:
        _, i, j = mon[-1]
        # The coefficient of Y_ij records row j and column i.
        if kind == 'left':
            for l in range(j+1-k):
                for edges in paths(l, j, k):
                    yield tuple(sorted(mon[:-1]+edges))+((1, i, l),)
        else:
            for l in range(i+k, b):
                for edges in paths(i, l, k):
                    yield tuple(sorted(mon[:-1]+edges))+((1, l, j),)


@cache
def costs(gaps):
    b = len(gaps)+1
    u = list(accumulate((0,)+tuple(z+1 for z in gaps)))
    out = []
    for w in permutations(range(b)):
        perm = tuple(accumulate(u[j]-u[i] for i, j in enumerate(w)))[:-1]
        inversions = sum(w[i] > w[j] for i, j in combinations(range(b), 2))
        out.append((perm, (-1)**inversions))
    return out


@cache
def mult(d, gaps, i, j):
    weight = tuple(z+int(i <= k < j)-int(j <= k < i) for k, z in enumerate(d))
    return sum(sign*len(flows(tuple(a-b for a, b in zip(weight, v))))
               for v, sign in costs(gaps) if all(x <= y for x, y in zip(v, weight)))


def corner(d, gaps, x, y):
    b = len(d)+1
    space = Span()
    dimension = 0
    for mon in marked(d):
        if not space.insert(equations(mon, gaps)):
            dimension += 1
    im = Span()
    size = Counter()
    for kind, k in [('left', x), ('right', y)]+[('trace', i) for i in range(min(x, y))]:
        for mon in (flows(d) if kind == 'trace' else marked(d)):
            q = {(0, kind, k, key): val for key, val in equations(mon, gaps).items()}
            q.update({(1, term): 1 for term in matrix_image(b, mon, kind, k)})
            v = im.insert(q)
            if v and min(v)[0] == 1:
                size[kind] += 1
    w = min(x, y)
    tr = w*mult(d, gaps, 0, 0)-sum(mult(d, gaps, b-w+i, i) for i in range(w))
    assert size['trace'] == tr, (d, gaps, x, y, size, tr)
    expected = sum(mult(d, gaps, i, j) for i in range(x) for j in range(b-y, b))
    assert dimension-sum(size.values()) == expected, (d, gaps, x, y, size, dimension, expected)
    return tr, expected


def test_corners():
    total = Counter()
    for b in range(3, 8):
        ds = set(product((0, 1), repeat=b-1)) if b <= 5 else {(1,)*(b-1)}
        if b <= 5:
            ds |= set(product((-1, 0, 1), repeat=b-1))
            ds |= {(2,)*(b-1)}
        if b == 5:
            ds.add((1, 2, 3, 2))
        for d in sorted(ds):
            z = (0,)+d+(0,)
            min_gap = tuple(max(0, 2*v-z[i]-z[i+2]) for i, v in enumerate(d))
            max_gap = tuple(max(lo, v+1) for lo, v in zip(min_gap, d))
            orders = {min_gap, max_gap}
            if b < 6:
                orders.add(tuple((a if k % 2 else e) for k, (a, e)
                                 in enumerate(zip(min_gap, max_gap))))
            for gaps in sorted(orders):
                for x, y in product(range(1, b), repeat=2):
                    if x+y >= b or (b == 7 and (x, y) != (3, 3)):
                        continue
                    tr, c = corner(d, gaps, x, y)
                    total['all'] += 1
                    total['higher'] += int(min(x, y) >= 2)
                    total['trace'] += int(tr > 0)
                    total['positive'] += int(c > 0)
            derivative.cache_clear()
            costs.cache_clear()
        print('corner up to', b, dict(total), flush=True)


def plus(*parts):
    result = Counter()
    for a in parts:
        result.update(a)
    return Counter({k: v for k, v in result.items() if v})


def times(*parts):
    result = Counter({0: 1})
    for a in parts:
        product_table = Counter()
        for i, v in result.items():
            for j, w in a.items():
                product_table[i+j] += v*w
        result = plus(product_table)
    return result


def det(A):
    if not A:
        return {0: 1}
    return plus(*(times({0: (-1)**j}, f, det([row[:j]+row[j+1:] for row in A[1:]]))
                  for j, f in enumerate(A[0])))


def adj(A):
    return [[times({0: (-1)**(i+j)},
                   det([row[:i]+row[i+1:] for row in A[:j]+A[j+1:]]))
             for j in range(len(A))] for i in range(len(A))]


def mul_row(v, M):
    return [plus(*(times(x, y) for x, y in zip(v, col))) for col in zip(*M)]


@cache
def pad(a, c, r):
    def bracket(k):
        return {j: 1 for j in range(k)}
    return plus(times({1: 1}, bracket(a), bracket(c)),
                times({r: -1}, bracket(max(0, a+c-r))))


def glue(d, caps, cuts, r):
    n = len(d)+1
    J = range(1, r+1)
    M = [[pad(a, c, r) for c in J] for a in J]
    B = adj(M)
    den = det(M)
    assert den
    for j in cuts:
        assert d[j-1] == 1 and caps[j-1] >= 2

    def attach(i, j, a, c):
        local = (1,)*a+d[i:j-1]+(1,)*c
        head = ((1,)+(0,)*(a-2) if a > 1 else ())+((2,) if a else ())
        tail = tuple(reversed(((1,)+(0,)*(c-2) if c > 1 else ())+((2,) if c else ())))
        gaps = head+caps[i:j-1]+tail
        assert len(gaps) == len(local)
        return quotient(local, gaps, r)

    row = [attach(0, cuts[0], 0, c) for c in J]
    for i, j in zip(cuts, cuts[1:]):
        block = [[attach(i, j, a, c) for c in J] for a in J]
        row = mul_row(mul_row(row, B), block)
    last = [[attach(cuts[-1], n, a, 0)] for a in J]
    result, = mul_row(mul_row(row, B), last)
    coeff = quotient(d, caps, r)
    assert times(coeff, *([den]*len(cuts))) == result, (d, caps, cuts, r, result, coeff)
    return coeff


def single_test():
    d = (1, 1, 2, 2, 1, 1)
    gaps = (1, 2, 1, 1, 2, 1)
    table = quotient(d, gaps, 3)
    # Weyl denominator count with the multiple-of-three intervals removed.
    def roots(weight):
        return sum(all((j-i) % 3 for _, i, j in mon) for mon in flows(weight))
    rhs = sum(sign*roots(tuple(a-b for a, b in zip(d, v)))
              for v, sign in costs(gaps))
    assert sum(table.values()) == rhs
    print('middle', d, gaps, sorted(table.items()), rhs, flush=True)


def products():
    count = 0
    for r, d, cuts in [
        (2, (1, 2, 1), (1, 3)),
        (2, (1, 2, 1, 2, 1), (1, 3, 5)),
        (2, (2, 1, 1, 1, 2), (2, 3, 4)),
        (3, (1, 1, 1, 1), (1, 4)),
        (3, (1, 2, 1), (1, 3)),
        (3, (1, 1, 1, 1, 1, 1), (2, 3, 4, 5)),
        (3, (1, 2, 1, 1, 1, 1), (1, 3, 4, 5)),
        (3, (1, 1, 1, 1, 1, 1, 1), (1, 2, 4, 6, 7)),
    ]:
        z = (0,)+d+(0,)
        lo = tuple(max(2 if i+1 in cuts else 0, 2*v-z[i]-z[i+2]) for i, v in enumerate(d))
        hi = tuple(max(c, v+1) for c, v in zip(lo, d))
        for caps in sorted({lo, hi}):
            ans = glue(d, caps, cuts, r)
            print('product', r, d, caps, cuts, sorted(ans.items()), flush=True)
            count += 1
            derivative.cache_clear()
    print('products', count)


if __name__ == '__main__':
    test_corners()
    products()
    single_test()
