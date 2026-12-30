"""Rational-rank tests on separated colourings, and field tests at the cubic fibre.

Run with Python 3.10+ and no external dependencies.  The two vertex
classes are contiguous blocks of indices in the fibre calculation.
"""
from collections import Counter
from functools import reduce
from heapq import heapify, heappop, heappush
from math import gcd


def colourings(m):
    # Fix the first rung.  Values 0, 1, 2 represent 0, A, B respectively.
    def visit(rungs):
        if len(rungs) == m:
            if rungs[-1][0] != 2 and rungs[-1][1] != 1:
                yield tuple(v for pair in rungs[1:] for v in pair)
            return
        a, b = rungs[-1]
        for x in range(3):
            for y in range(3):
                if x != y and x != b and y != a:
                    yield from visit(rungs + [(x, y)])

    yield from visit([(1, 2)])


def primitive(row):
    factor = reduce(gcd, row.values())
    if factor != 1:
        return {i: c // factor for i, c in row.items()}
    return row


def insert(table, row):
    """Eliminate over Q by integral row operations and gcd normalization."""
    while row:
        i = min(row)
        if i not in table:
            row = primitive(row)
            table[i] = row
            return row
        pivot = table[i]
        a, b = pivot[i], row[i]
        g = gcd(a, b)
        a, b = a // g, b // g
        if a != 1:
            row = {j: a * c for j, c in row.items()}
        for j, c in pivot.items():
            value = row.get(j, 0) - b * c
            if value:
                row[j] = value
            else:
                row.pop(j, None)
    return None


def check_image(m):
    words = list(colourings(m))
    rank = (3**m + 2**(m+1) + (-1)**m) // 6
    assert len(words) == rank
    columns = list(zip(*words))
    # In degree d encode A^i B^(d-i) at word j by i * rank + j.
    current = [{j: 1 for j in range(rank)}]
    fresh = current[:]
    betti = [1]
    hilbert = [1]
    while fresh:
        span = {}
        for row in current:
            insert(span, row.copy())
        for row in current:
            insert(span, {k+rank: c for k, c in row.items()})
        extra = []
        for row in fresh:
            for col in columns:
                value = {k+(rank if col[k % rank] == 1 else 0): c
                         for k, c in row.items() if col[k % rank]}
                new = insert(span, value)
                if new:
                    extra.append(new)
        # Operators applied to older generators already land in
        # A E_(d-1) + B E_(d-1), so it suffices to multiply fresh rows.
        current = list(span.values())
        fresh = extra
        betti.append(len(fresh))
        hilbert.append(len(span))
    assert sum(betti) == rank + ((m-1)//4 if not m % 2 else 0)
    print("image", m, rank, betti, hilbert)
    return betti, hilbert

# Encode exponent vectors in byte slots, with numerical order equal to
# lexicographic order from the last variable.  The pure cubes keep exponents
# of all reduced monomials below three.
BITS = 8


def factors(mon):
    while mon:
        k = ((mon & -mon).bit_length() - 1) // BITS
        power = (mon >> (k * BITS)) & 255
        yield k, power
        mon -= power << (k * BITS)


def lcm_mon(a, b):
    top = b
    for k, power in factors(a):
        top += max(0, power - (b >> (k * BITS) & 255)) << (k * BITS)
    return top


def leading(n, edges, prime):
    """Homogeneous Buchberger reduction, product and chain criteria."""
    units = [1 << (i * BITS) for i in range(n)]
    mask = 128 * sum(units)

    def divides(small, large):
        return not (large - small) & mask

    queue = []
    heads, basis = [], []
    bins = [[] for _ in units]

    def normal(poly):
        todo = [-m for m in poly]
        heapify(todo)
        rem = {}
        while todo:
            mon = -heappop(todo)
            c = poly.pop(mon, 0)
            if not c:
                continue
            index = next((j for k, _ in factors(mon) for j in reversed(bins[k])
                          if divides(heads[j], mon)), None)
            if index is None:
                rem[mon] = c
                continue
            delta = mon - heads[index]
            for t, a in basis[index].items():
                q = delta + t
                if q == mon:
                    continue
                if q not in poly:
                    heappush(todo, -q)
                poly[q] = (poly.get(q, 0) - a * c) % prime
        return rem

    def enter(poly):
        rem = normal(poly)
        if not rem:
            return
        lead = max(rem)
        inv = pow(rem[lead], -1, prime)
        i = len(heads)
        # Among pairs with this new polynomial it suffices to keep
        # divisibility-minimal lcm's. The third pair is an old pair.
        pairs = []
        for j, head in enumerate(heads):
            top = lcm_mon(lead, head)
            if top == head + lead or any(divides(x, top) for x, _ in pairs):
                continue
            pairs = [(x, r) for x, r in pairs if not divides(top, x)]
            pairs.append((top, j))
        for top, j in pairs:
            heappush(queue, (sum(d for _, d in factors(top)), top, i, j))
        slot = min((k for k, _ in factors(lead)), key=lambda k: (len(bins[k]), k))
        bins[slot].append(i)
        basis.append({m: a * inv % prime for m, a in rem.items()})
        heads.append(lead)

    for x in units:
        enter({3*x: 1})
    for i, j in edges:
        x, y = units[i], units[j]
        enter({2*x: 1, x+y: 1, 2*y: 1})
    while queue:
        _, top, i, j = heappop(queue)
        diff = {}
        for sign, index in ((1, i), (-1, j)):
            shift = top - heads[index]
            for mon, c in basis[index].items():
                x = mon + shift
                diff[x] = (diff.get(x, 0) + sign*c) % prime
        enter(diff)
    return heads


def check_fibre(m, prime):
    n = 2*m
    edges = sorted((i, m+(i+s) % m) for i in range(m) for s in (-1, 0, 1))
    heads = leading(n, edges, prime)
    tests = [[] for _ in range(n)]
    for mon in heads:
        tests[(mon.bit_length() - 1) // BITS].append(mon)
    mask = sum(128 << (i*BITS) for i in range(n))
    ans = Counter()

    def visit(i, z, d):
        if i == n:
            ans[d] += 1
            return
        for a in range(3):
            if any(not (z - h) & mask for h in tests[i]):
                break
            visit(i+1, z, d+a)
            z += 1 << (i*BITS)

    visit(0, 0, 0)
    print("fibre", m, prime, sum(ans.values()), [ans[i] for i in range(max(ans)+1)])
    return ans

def add(*polys):
    out = Counter()
    for f in polys:
        out.update(f)
    return out


def shift(f, degree, scale=1):
    return Counter({i+degree: c*scale for i, c in f.items()})


def multiply(f, g):
    return add(*(shift(g, i, c) for i, c in f.items()))


def shifts(m):
    closed_num = Counter({0: 1})
    one = Counter({0: 1})
    two = one.copy()
    opened = one.copy()
    for n in range(1, m+1):
        numerator = add(shift(one, 0, 2), shift(closed_num, 0, -1))
        torsion = Counter(n-2-i for i in range((n-1)//4)) if n % 2 else Counter()
        closed_num = add(numerator, multiply({0: 1, 1: -2, 2: 1}, torsion))
        one, two = (add(two, shift(one, 1)), add(opened, shift(add(one, two), 1)))
        opened = add(opened, shift(opened, 1, 2))

    exceptional = Counter(m-3-i for i in range((m-1)//4)) if not m % 2 else Counter()
    free = add(numerator, multiply({1: -2, 2: 1}, exceptional))
    assert all(c >= 0 for c in free.values())
    generators = add(free, shift(exceptional, 1, 2))
    flag = {0: 1, 1: 2, 2: 2, 3: 1}
    ideal = add(multiply({1: 2, 2: -1}, flag), {5: 1})
    specialized = add(multiply(free, flag), torsion, multiply(exceptional, ideal))
    threes = add(multiply(torsion, {1: 1, 2: 1}), multiply(exceptional, {3: 1, 4: 1}))
    return numerator, generators, specialized, threes


def main():
    for m in range(3, 10):
        num, generators, reduced, threes = shifts(m)
        if m <= 7:
            betti, hilbert = check_image(m)
            assert generators == Counter(dict(enumerate(betti)))
            for d, v in enumerate(hilbert):
                assert sum(c*(d-i+1) for i, c in num.items() if i <= d) == v
        for prime in (2, 3, 5, 10007):
            expected = add(reduced, threes) if prime == 3 else reduced
            assert check_fibre(m, prime) == expected
    print("All graded checks passed.")


if __name__ == "__main__":
    main()
