"""Certificates for upper bounds on the character of the matrix equations.

The calculation uses only inclusions of ideals. Each row produced by
the first stage is a combination of the generators over F_10007. Any
subset of the leading monomials yields a valid upper bound, whether
or not all critical pairs are processed. The second stage computes an
integer Hilbert numerator by deletion and colon.
"""
from collections import Counter
from functools import cache
from heapq import heappop, heappush
from itertools import combinations

MOD = 10007
BITS = 8
HIGH = 1 << (BITS-1)
MASK = 2*HIGH-1


def slots(m):
    """Iterate over the variables of a monomial with repetitions.

    Nonnegative exponent vectors are packed in base 256. Each variable
    is represented by an integer with a one in the corresponding digit.
    """
    while m:
        digit = ((m & -m).bit_length()-1) // BITS
        v = 1 << (BITS*digit)
        yield v
        m -= v


def lcm(a, b):
    val = b
    for x in set(slots(a)):
        val += x * max(0, (a//x & MASK) - (b//x & MASK))
    return val


def equations(p, r):
    edges = sorted(combinations(range(p), 2), key=lambda x: (x[0], -x[1]))
    index = {e: 1 << (BITS*i) for i, e in enumerate(reversed(edges))}
    weights = {v: j-i for (i, j), v in index.items()}
    rows = []
    for a, b in combinations(range(p), 2):
        if b-a < r:
            continue
        terms = {}
        for interior in combinations(range(a+1, b), r-1):
            path = (a,) + interior + (b,)
            mon = sum(index[e] for e in zip(path, path[1:]))
            terms[mon] = 1
        rows.append(terms)
    return rows, weights


def leading(p, r, bound):
    """Reverse lex priority on equal degrees, with the first listed
    variable examined first. Thus a smaller code leads. Each reduction
    increases the monomial code at the same total degree.
    """
    assert 2*bound < HIGH and bound >= r
    inputs, weights = equations(p, r)
    high_bits = sum(weights) * HIGH

    def divides(a, b):
        # At a first negative difference, the high bit is set.
        return ((b-a) & high_bits) == 0

    polys = []
    leads = []
    queue = []
    by_var = {v: [] for v in weights}

    def normal(row):
        todo = []
        for m in row:
            heappush(todo, m)
        rem = {}
        while todo:
            head = heappop(todo)
            coeff = row.pop(head, 0)
            if not coeff:
                continue
            buckets = (by_var[v] for v in sorted(set(slots(head))))
            i = next((j for bucket in buckets for j in reversed(bucket)
                      if divides(leads[j], head)), None)
            if i is None:
                rem[head] = coeff
                continue
            shift = head - leads[i]
            for m, a in polys[i].items():
                x = m + shift
                if x == head:
                    continue
                assert x > head
                if x not in row:
                    heappush(todo, x)
                row[x] = (row.get(x, 0) - coeff*a) % MOD
        return rem

    def enter(row, degree):
        row = normal(row)
        if not row:
            return
        head = min(row)
        assert all(sum(1 for _ in slots(x)) == degree for x in row)
        pivot = min(set(slots(head)), key=lambda v: (len(by_var[v]), v))
        inv = pow(row[head], -1, MOD)
        k = len(leads)
        by_var[pivot].append(k)
        polys.append({u: a*inv % MOD for u, a in row.items()})
        candidates = []
        for j, z in enumerate(leads):
            top = lcm(head, z)
            if top == head+z:
                continue
            height = degree + sum(1 for _ in slots(top-head))
            if height > bound or any(divides(w, top) for w, _, _ in candidates):
                continue
            candidates = [(w, i, d) for w, i, d in candidates if not divides(top, w)]
            candidates.append((top, j, height))
        for top, j, height in candidates:
            heappush(queue, (height, top, k, j))
        leads.append(head)

    for f in inputs:
        enter(f.copy(), r)
    while queue:
        d, top, i, j = heappop(queue)
        row = {}
        for k, sign in ((i, 1), (j, -1)):
            for m, a in polys[k].items():
                x = m + (top-leads[k])
                row[x] = (row.get(x, 0) + sign*a) % MOD
        enter(row, d)
    return leads, weights


def numerator(gens, weights):
    high_bits = sum(weights) * HIGH

    def minimal(terms):
        out = []
        for m in sorted(set(terms)):
            if not any(((m-g) & high_bits) == 0 for g in out):
                out.append(m)
        return tuple(out)

    def plus(a, b, sign=1, offset=0):
        c = list(a) + [0]*max(0, len(b)+offset-len(a))
        for j, x in enumerate(b):
            c[j+offset] += sign*x
        while c and c[-1] == 0:
            c.pop()
        return tuple(c)

    @cache
    def visit(state):
        if not state:
            return (1,)
        if 0 in state:
            return ()
        count = Counter(x for g in state for x in set(slots(g)))
        largest = max(count.values())
        if largest == 1:
            result = (1,)
            for g in state:
                d = sum(weights[x] for x in slots(g))
                result = plus(result, result, -1, d)
            return result
        v = max(x for x, freq in count.items() if freq == largest)
        drop = tuple(g for g in state if not (g//v & MASK))
        colon = minimal(g-v if (g//v & MASK) else g for g in state)
        a = visit(drop)
        return plus(a, plus(visit(colon), a, -1), 1, weights[v])

    red = minimal(gens)
    result = visit(red)
    count = visit.cache_info().currsize
    visit.cache_clear()
    return result, len(red), count


def verify(p, r, bound):
    lm, weights = leading(p, r, bound)
    series, size, states = numerator(lm, weights)
    target = [1]
    for d in sorted(weights.values()):
        if d % r == 0:
            target = [a-b for a, b in zip(target+[0]*d, [0]*d+target)]
    print(p, r, bound, size, states, len(series)-1, series == tuple(target), flush=True)
    if series != tuple(target):
        raise ValueError("upper bound does not prove equality")


if __name__ == "__main__":
    assert all(MOD % i for i in range(2, 101))
    print("p r cap leads states degree exact")
    for trial in [(7, 3, 9), (8, 3, 10), (9, 3, 13), (9, 4, 20)]:
        verify(*trial)
