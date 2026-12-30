"""Graded multiplication tables for the ballot-word upper bound."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import isqrt
from sys import argv

from truncated_characters import llt, split, target
from fusion_rules import partitions

PRIME = 1000003
assert all(PRIME % j for j in range(2, isqrt(PRIME)+1))


def words(P):
    if not P:
        yield ()
        return
    for i, k in enumerate(P):
        if i+1 < len(P) and P[i+1] == k:
            continue
        Q = P[:i]+(k-1,)+P[i+1:]
        if not Q[-1]:
            Q = Q[:-1]
        for w in words(Q):
            yield w+(i,)


def colorings(w, r):
    P = Counter(w)
    initial = tuple((P[i]+r-1-l)//r for i in range(len(P)) for l in range(r))

    @cache
    def count(j, x):
        if j < 0:
            return 1
        i = w[j]
        total = 0
        for u in range(i*r, (i+1)*r):
            if x[u] > 0 and (u+r >= len(x) or x[u+r] < x[u]):
                total += count(j-1, x[:u]+(x[u]-1,)+x[u+1:])
        return total

    return count(len(w)-1, initial)


def generators(w):
    """Return (set, degree) for the elementary generators."""
    rows = [tuple(j for j, s in enumerate(w) if s == i) for i in range(max(w)+1)]
    bounds = {row: 0 for row in rows}
    for i, s in enumerate(w):
        if not s:
            continue
        cut = tuple(u for u in rows[s-1] if u < i)+tuple(v for v in rows[s] if v > i)
        gap = len(cut)-len(rows[s])
        bounds[cut] = min(bounds.get(cut, gap), gap)
    result = defaultdict(list)
    for group, gap in bounds.items():
        assert gap >= 0
        for degree in range(gap+1, len(group)+1):
            result[degree].append(group)
    return result


def add(v, w, scale=1):
    for i, value in w.items():
        res = (v.get(i, 0)+scale*value) % PRIME
        if res:
            v[i] = res
        elif i in v:
            del v[i]


class Quotient:
    def __init__(self, size):
        self.size = size
        self.pivots = {}

    def kill(self, vec):
        while vec:
            a = max(vec)
            if a in self.pivots:
                add(vec, self.pivots[a], -vec[a])
            else:
                inv = pow(vec[a], -1, PRIME)
                self.pivots[a] = {i: (s*inv) % PRIME for i, s in vec.items()}
                break

    def project(self):
        # Express all input symbols in the ordered basis of nonpivots.
        table = []
        count = 0
        for i in range(self.size):
            if i in self.pivots:
                v = {}
                for j, coeff in self.pivots[i].items():
                    if j != i:
                        add(v, table[j], -coeff)
                table.append(v)
            else:
                table.append({count: 1})
                count += 1
        return table, count


def hilbert(w, r):
    """Present each next degree on x_i times the preceding basis.

    Dividing by the induced commutators makes multiplication well defined,
    and the fresh generators supply the remaining relations of that degree.
    """
    n = len(w)
    dims = [1]
    tables = []
    polys = generators(w)
    for d in range(1, n*(r-1)+1):
        step = dims[-1]
        quotient = Quotient(n*step)

        def action(l, j, v):
            if l == d-1:
                return {i+j*step: c for i, c in v.items()}
            u = {}
            for i, c in v.items():
                add(u, tables[l][i+j*dims[l]], c)
            return u

        if d >= 2:
            for a in range(dims[-2]):
                for i, j in combinations(range(n), 2):
                    left = tables[-1][a+i*dims[-2]]
                    right = tables[-1][a+j*dims[-2]]
                    v = action(d-1, j, left)
                    add(v, action(d-1, i, right), -1)
                    quotient.kill(v)
        if d >= r:
            for a in range(dims[d-r]):
                for j in range(n):
                    v = {a: 1}
                    for l in range(d-r, d):
                        v = action(l, j, v)
                    quotient.kill(v)

        for group in polys[d]:
            elem = [{0: 1}]+[{} for _ in range(d)]
            for i, j in enumerate(group):
                for k in reversed(range(min(d, i+1))):
                    add(elem[k+1], action(k, j, elem[k]))
            quotient.kill(elem[d])

        table, dim = quotient.project()
        if not dim:
            break
        dims.append(dim)
        tables.append(table)
    return dims


def check(n, r):
    count = matches = total = 0
    for P in partitions(n, n):
        hist = Counter()
        for w in words(P):
            coeffs = hilbert(w, r)
            candidates = colorings(w, r)
            assert sum(coeffs) == candidates, (P, w, r, coeffs, candidates)
            hist.update(dict(enumerate(coeffs)))
            total += candidates
            count += 1
        assert sum(hist.values()) == target(P, r)
        assert hist == llt(split(P, r)), (P, hist)
        matches += 1
    return r, n, matches, count, total


if __name__ == '__main__':
    print('r size shapes words colorings')
    for n in range(1, int(argv[2])+1):
        print(*check(n, int(argv[1])), flush=True)
