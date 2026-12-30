"""Two-factor fusion by metric elimination and strip switching.

Run python3 tools/fusion_characters.py.  The implementation uses zero-based
indices.  Vertices (i, a) are after a letters, with row index i starting at 0.
The origin is denoted by None.  All comparisons are over the integers.
"""
from collections import Counter
from functools import cache
from itertools import combinations

from fusion_rules import fusion, padded, partitions


def shapes(P):
    """Ordered splittings into two partitions."""
    def visit(i, prev, suffix):
        if i < 0:
            a, b = zip(*suffix) if suffix else ((), ())
            yield tuple(filter(bool, a)), tuple(filter(bool, b))
            return
        for u in range(prev[0], P[i]-prev[1]+1):
            pair = u, P[i]-u
            yield from visit(i-1, pair, (pair,)+suffix)
    yield from visit(len(P)-1, (0, 0), ())


def chains(P, content):
    """Decreasing recursion through the horizontal differences."""
    if not content:
        if not any(P):
            yield (P,)
        return
    gaps = [a-b for a, b in zip(P, P[1:]+(0,))]

    def remove(i, left, p):
        if i == len(P):
            if left == 0:
                yield p
            return
        for r in range(min(left, gaps[i])+1):
            yield from remove(i+1, left-r, p+(P[i]-r,))

    for p in remove(0, content[-1], ()):
        if not any(p[len(content)-1:]):
            for path in chains(p, content[:-1]):
                yield path+(P,)


def shorten(path):
    """Compute b for the highest weight equations."""
    ans = {}
    for a in range(1, len(path)-1):
        prev = nxt = 0
        for i, p in enumerate(path[a]):
            nxt += path[a+1][i]-p
            ans[i, a] = max(0, nxt-prev)
            prev += p-path[a-1][i]
    return ans


def graph(path, b, order):
    """Form the shortened graph and close it by shortest paths."""
    m = len(path)-1
    rows = range(len(path[-1]))
    vertices = [(i, a) for a in range(1, m) for i in rows if path[a][i]]
    if order == 'back':
        vertices.reverse()
    elif order == 'row':
        vertices.sort()
    else:
        assert order == 'letter'
    start = len(vertices)
    vertices += [None]+[(i, m) for i in rows]
    ref = {v: i for i, v in enumerate(vertices)}
    large = 1+2*sum(path[-1])
    D = [[0 if i == j else large for j in ref] for i in ref]

    def edge(v, w, length):
        length -= b.get(v, 0)+b.get(w, 0)
        i, j = ref.get(v, start), ref.get(w, start)
        D[i][j] = D[j][i] = min(length, D[i][j])

    for a in range(1, m+1):
        for i in rows:
            edge((i, a), None, path[a][i])
            edge((i, a), (i, a-1), path[a][i]-path[a-1][i])
            if i:
                edge((i, a), (i-1, a-1), path[a-1][i-1]-path[a][i])
    if any(min(row) < 0 for row in D):
        return None
    for row in D:
        for i, r in enumerate(D):
            via = row[i]
            for j in range(i):
                if via+row[j] < r[j]:
                    r[j] = D[j][i] = via+row[j]
    return vertices, start, tuple(map(tuple, D))


def delete(D, k):
    """The update preserves the triangle inequalities."""
    return tuple(tuple(min(d, r[0]+t-2*k) for d, t in zip(r[1:], D[0][1:]))
                 for r in D[1:])


@cache
def branches(D, count):
    if not count:
        return Counter({(D, 0): 1})
    out = Counter()
    for k in range(1+min(D[0][1:])):
        for (E, d), v in branches(delete(D, k), count-1).items():
            out[E, d+k] += v
    return out


@cache
def expansion(P, content, highest=True, order='letter'):
    """The terminal distances and grades before a target is specified."""
    out = Counter()
    for path in chains(P, content):
        b = shorten(path) if highest else {}
        data = graph(path, b, order)
        if data is None:
            continue
        _, count, D = data
        shift = sum(b.values())
        for (E, d), v in branches(D, count).items():
            out[E, d+shift] += v
    return out


def accept(D, x):
    return all(abs(t-u) <= d for row, t in zip(D, x)
               for d, u in zip(row, x))


def project(law, delta):
    out = Counter()
    for (D, d), v in law.items():
        if accept(D, delta):
            out[d] += v
    return Counter({d: v for d, v in out.items() if v})


def data(alpha, beta):
    l = max(len(alpha), len(beta))
    a, b = padded(alpha, l), padded(beta, l)
    return tuple(x+y for x, y in zip(a, b)), (0,)+tuple(x-y for x, y in zip(a, b))


def graded_lr(alpha, beta, nu, order='letter'):
    P, delta = data(alpha, beta)
    return project(expansion(P, nu, True, order), delta)


def alternation(P, nu):
    """Independent Weyl extraction, using only the weight formula."""
    out = Counter()
    m = len(nu)

    def visit(i, unused, gamma, sign):
        if i == m:
            for key, v in expansion(P, gamma, False).items():
                out[key] += sign*v
            return
        for j, t in enumerate(unused):
            g = nu[i]-i+t
            if g >= 0:
                visit(i+1, unused[:j]+unused[j+1:], gamma+(g,), sign*(-1)**j)

    visit(0, tuple(range(m)), (), 1)
    return Counter({k: v for k, v in out.items() if v})


def ballot(x, y, z):
    a = b = 0
    for u, v, w in zip(x, y, z):
        b += w-v
        if b > a:
            return False
        a += v-u
    return True


def lr_chains(alpha, beta, nu):
    """Ordinary LR tableaux with the A part filled by its row indices."""
    l = max(len(alpha), len(beta))
    m = len(nu)
    if len(alpha) > m or len(beta) > m:
        return
    a, b = padded(alpha, m), padded(beta, l)
    first = [a[:i]+(0,)*(m-i) for i in range(l+1)]

    def rec(q, i, suffix):
        if i == 0:
            if q != a:
                return
            yield first+suffix
            return
        gaps = [min(x-y, x-w) for x, y, w in zip(q, q[1:]+(0,), a)]

        def remove(j, left, p):
            if j == m:
                if left == 0:
                    yield p
                return
            for r in range(min(left, gaps[j])+1):
                yield from remove(j+1, left-r, p+(q[j]-r,))

        for p in remove(0, b[i-1], ()):
            if suffix and not ballot(p, q, suffix[0]):
                continue
            yield from rec(p, i-1, [q]+suffix)

    if sum(alpha)+sum(beta) == sum(nu) and all(x <= y for x, y in zip(a, nu)):
        yield from rec(nu, l, [])


def switch(L, j):
    """Reflect the intermediate shape between two neighboring strips."""
    x, y, z = L[j-1:j+2]
    L[j] = tuple((min(x[i-1], v) if i else v)
                 + max(x[i], z[i+1] if i+1 < len(z) else 0)-y[i]
                 for i, v in enumerate(z))


def interleave(chain):
    l = (len(chain)-1)//2
    L = chain[:]
    for i in range(l):
        for j in range(l+i, 2*i+1, -1):
            switch(L, j)
    for i in range(l-1):
        pair = L[2*i:2*i+5]
        switch(pair, 1)
        switch(pair, 3)
        assert ballot(pair[1], pair[2], L[2*i+3])
        assert ballot(L[2*i+1], pair[2], pair[3])
    return L


def encode(chain):
    L = interleave(chain)
    l = (len(L)-1)//2
    m = len(L[0])
    path = [tuple(sum(L[2*i+2][:a])-sum(L[2*i][:a]) for i in range(l))
            for a in range(m+1)]
    b = shorten(path)
    x = {None: 0}
    for a in range(1, m+1):
        for i in range(l):
            A = sum(L[2*i+1][:a])-sum(L[2*i][:a])
            x[i, a] = 2*A-path[a][i]-b.get((i, a), 0)
    return path, b, x


def charge(chain, order='letter'):
    """Assign a grade to one ordinary tableau by ranks in the height fibers."""
    path, b, x = encode(chain)
    vertices, count, D = graph(path, b, order)
    d = sum(b.values())
    h = [x[v] for v in vertices]
    assert accept(D, h)
    for _ in range(count):
        lo = max(x-d for x, d in zip(h[1:], D[0][1:]))
        assert (h[0]-lo) % 2 == 0
        k = (h[0]-lo)//2
        assert 0 <= k <= min(D[0][1:])
        d += k
        D = delete(D, k)
        h = h[1:]
        assert accept(D, h)
    return d


def verify(bound=9, rank=5):
    """Exact comparisons on every ordered pair of total size at most bound."""
    count = Counter()
    for n in range(bound+1):
        for P in partitions(n, n):
            if len(P) > rank:
                continue
            m = min(rank, max(n, 1))
            possible = [nu for nu in partitions(n, n)
                        if len(P) <= len(nu) <= min(2*len(P), m)
                        and all(sum(nu[:i]) <= sum(P[:i]) for i in range(1, m+1))]
            laws = {}
            for nu in possible:
                law = expansion(P, nu)
                signed = alternation(P, nu)
                back = expansion(P, nu, True, 'back')
                row = expansion(P, nu, True, 'row')
                laws[nu] = (law, signed, back, row)
                count['shape pairs'] += 1
                count['different tags'] += not (law == signed == back == row)
            for a, b in shapes(P):
                count['ordered pairs'] += 1
                _, x = data(a, b)
                computed = Counter()
                for nu, choices in laws.items():
                    count['target comparisons'] += 1
                    z = project(choices[0], x)
                    for law in choices[1:]:
                        assert z == project(law, x), (a, b, nu, z, law)
                    heights = Counter(charge(t) for t in lr_chains(a, b, nu))
                    assert heights == z, (a, b, nu, z, heights)
                    for d, v in z.items():
                        computed[padded(nu, m), d] = v
                small, big = sorted((a, b), key=sum)
                exact = fusion(big, small, m)
                assert computed == exact, (a, b, computed-exact, exact-computed)
                count['nonzero graded terms'] += len(exact)
                count['ordinary tableaux'] += sum(exact.values())
            branches.cache_clear()
            expansion.cache_clear()
        print(n, dict(sorted(count.items())), flush=True)
    return count


if __name__ == '__main__':
    import sys
    verify(*map(int, sys.argv[1:]))
