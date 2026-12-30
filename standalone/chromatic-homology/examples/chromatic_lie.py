"""Independent calculation with the multilinear Chevalley--Eilenberg complex.

Vertices, not edges, index the generators. Unique-sink orientations are
encoded by the lexicographically first topological order of their DAG.
This program builds no subgraph cube and uses no broken circuit tests.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product


def graph(missing):
    return tuple(e for e in combinations(range(7), 2) if "%d%d" % e not in missing.split())


PAIR = (graph("02 05 06 13 24 35 36 46"), graph("02 03 04 13 14 36 45 56"))


def set_partitions(items):
    if not items:
        yield ()
        return
    v, *rest = items
    for parts in set_partitions(rest):
        yield ((v,),) + parts
        for i, block in enumerate(parts):
            yield ((v,) + block,) + parts[:i] + parts[i+1:]


@lru_cache(None)
def expansion(word):
    """The same bracket in the free associative algebra, before commuting."""
    if len(word) == 1:
        return [(word, 1)]
    ans = []
    for u, k in expansion(word[1:]):
        ans.extend([((word[0],) + u, k), (u + (word[0],), -k)])
    return ans


class Multilinear:
    def __init__(self, n, edges):
        self.n = n
        self.adj = [set() for _ in range(n)]
        for a, b in edges:
            self.adj[a].add(b)
            self.adj[b].add(a)
        self.levels = [[] for _ in range(n)]
        for p in set_partitions(list(range(n))):
            for b in product(*(self.basis(block) for block in p)):
                self.levels[n-len(b)].append(b)
        self.products = [self.transitions(i) for i in range(n-1)]

    @lru_cache(None)
    def insert(self, v, word):
        # Recompute the greedy extension, as blocking one source may expose another.
        remaining = (v,) + word
        order = []
        while remaining:
            x = min(x for i, x in enumerate(remaining)
                    if self.adj[x].isdisjoint(remaining[:i]))
            order.append(x)
            remaining = tuple(y for y in remaining if y != x)
        return tuple(order)

    @lru_cache(None)
    def basis(self, block):
        if len(block) == 1:
            return [block]
        out = set()
        for i in range(1, len(block)):
            v = block[i]
            rest = block[:i] + block[i+1:]
            if self.adj[v].isdisjoint(rest):
                continue
            for word in self.basis(rest):
                out.add(self.insert(v, word))
        return sorted(out)

    @lru_cache(None)
    def bracket(self, first, second):
        assert first[-1] < second[-1]
        result = Counter()
        for letters, c in expansion(second):
            word = first
            for v in reversed(letters):
                if self.adj[v].isdisjoint(word):
                    break
                word = self.insert(v, word)
            else:
                result[word] -= c
        return [(w, c) for w, c in result.items() if c]

    def transitions(self, i):
        target = {b: k for k, b in enumerate(self.levels[i+1])}
        lists = []
        for basis in self.levels[i]:
            out = []
            for a, b in combinations(range(len(basis)), 2):
                # Bring a,b to the front, bracket them, return to position a.
                sign = (-1)**(b-1)
                for w, c in self.bracket(basis[a], basis[b]):
                    t = basis[:a] + (w,) + basis[a+1:b] + basis[b+1:]
                    out.append((target[t], a, b, c*sign))
            lists.append(out)
        return lists

    def matrix(self, i, j, m):
        p = self.n-i
        target = {a: b for b, a in enumerate(words(p-1, j, m))}
        width = len(target)
        cols = []
        for transitions in self.products[i]:
            for v in words(p, j, m):
                col = {}
                for k, a, b, c in transitions:
                    t = v[a]+v[b]
                    if t < m:
                        new = v[:a]+(t,)+v[a+1:b]+v[b+1:]
                        h = k*width + target[new]
                        assert h not in col
                        col[h] = c
                cols.append(col)
        return len(self.levels[i+1])*width, cols


@lru_cache(None)
def words(c, j, m):
    if c == 0:
        return [()] if j == 0 else []
    if j < 0 or j > c*(m-1):
        return []
    return [(a,)+v for a in range(m) for v in words(c-1, j-a, m)]


def check_composite(cols, images):
    for col in cols:
        total = defaultdict(int)
        for key, a in col.items():
            for t, b in images[key].items():
                total[t] += a*b
        assert not any(total.values())


def reduce_to_core(cols):
    """Eliminate generators with short substitution formulas by integral moves."""
    from heapq import heapify, heappop, heappush
    rows = defaultdict(dict)
    work = [col.copy() for col in cols]
    for i, col in enumerate(work):
        for j, c in col.items():
            rows[j][i] = c
    heap = [(len(row), j) for j, row in rows.items()]
    heapify(heap)
    rank = 0
    while heap:
        size, j = heappop(heap)
        if size != len(rows[j]):
            continue
        choices = [i for i, a in rows[j].items() if abs(a) == 1]
        if not choices:
            continue
        p = min(choices, key=lambda i: (len(work[i]), i))
        a = rows[j][p]
        targets = list(work[p].items())
        row = rows.pop(j)
        for i in row:
            del work[i][j]
        for k, b in targets:
            if k == j:
                continue
            for i, c in row.items():
                val = rows[k].get(i, 0) - a*b*c
                if val:
                    rows[k][i] = work[i][k] = val
                elif i in rows[k]:
                    del rows[k][i]
                    del work[i][k]
            if rows[k]:
                heappush(heap, (len(rows[k]), k))
        assert not work[p]
        rank += 1
    active = [i for i, c in enumerate(work) if c]
    return rank, [[r.get(i, 0) for i in active] for r in rows.values() if r]


def factors(cols):
    rank, core = reduce_to_core(cols)
    ts = ()
    if core:
        from sympy import ZZ, Matrix
        from sympy.matrices.normalforms import invariant_factors
        ds = [abs(int(x)) for x in invariant_factors(Matrix(core), domain=ZZ) if x]
        rank += len(ds)
        ts = tuple(t for t in ds if t > 1)
    return rank, ts


def calculate(n, edges, m, verbose=False):
    ce = Multilinear(n, edges)
    print("sizes", list(map(len, ce.levels)))
    ans = {}
    for j in range((m-1)*n+1):
        old, rank0, ts = [], 0, ()
        for i, source in enumerate(ce.levels):
            dim = len(source) * len(words(n-i, j, m))
            if i < n-1:
                h, cols = ce.matrix(i, j, m)
                assert dim == len(cols)
                assert h == len(ce.levels[i+1]) * len(words(n-i-1, j, m))
                check_composite(old, cols)
                rank, new = factors(cols)
            else:
                rank, new, cols = 0, (), []
            free = dim-rank0-rank
            assert free >= 0
            if free or ts:
                ans[i, j] = free, ts
            if verbose and dim:
                print("CE", i, j, dim, rank, free, dict(Counter(ts)))
            rank0, ts, old = rank, new, cols
    return ans


def expected_table():
    # i, j, free rank, number of elementary factors of order 3.
    rows = [
        (5,1,10,0), (4,2,19,0), (5,2,10,0), (3,3,3,0), (4,3,36,0), (5,3,0,10),
        (3,4,36,0), (4,4,27,19), (2,5,3,0), (3,5,66,3), (4,5,10,17),
        (2,6,31,0), (3,6,50,33), (2,7,70,3), (3,7,17,14), (1,8,12,0),
        (2,8,56,25), (1,9,43,0), (2,9,14,9), (1,10,41,8), (0,11,8,0),
        (1,11,9,6), (0,12,15,0), (0,13,7,0), (0,14,1,0)
    ]
    result = {(i, j): (free, (3,)*r) for i, j, free, r in rows}
    result[1, 11] = 9, (3,)*5 + (6,)
    return result


if __name__ == "__main__":
    first, second = (calculate(7, e, 3, True) for e in PAIR)
    assert first == second == expected_table()
    print("identical in", len(first), "nonzero bidegrees")
