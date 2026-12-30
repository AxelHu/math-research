"""Direct fusion computations in symmetric powers of exterior powers.

All ranks are over a prime field as a numerical cross-check. The module
and the orbit of the proposed kernel generator are computed by separate
filtrations before comparison with the two smaller fusion products.
No character formula or incidence relation is used for the filtrations.
"""
from collections import Counter, defaultdict, deque
from functools import cache
from math import factorial, prod
from sys import argv

from fusion_rules import dimension
from truncated_ballot import PRIME, add


def one_piece(n, a, b):
    """Highest vector of weight a*w1 + b*w(n-1)."""
    return (1,)*a+((1 << (n-1))-1,)*b


def two_planes(n, a, b):
    """The paired planes are separate symmetric powers even in rank four."""
    outside = 1 | (1 << (n-1))
    inside = ((1 << n)-1) ^ outside
    return (outside,)*a+(inside,)*b


def total_dimension(n, pieces):
    return prod(dimension(tuple(a+b if i == 0 else b for i in range(n-1)), n)
                if not paired else dimension((a, a), n)*dimension((b, b), n)
                for a, b, paired in pieces)


def weight(n, monomial):
    exps = [sum((mask >> i) & 1 for factor in monomial for mask in factor)
            for i in range(n)]
    return tuple(x-y for x, y in zip(exps, exps[1:]))


@cache
def local(factor, cut, i, j):
    """E_ij with the two Cartan powers symmetrized separately."""
    out = Counter()
    for a, mask in enumerate(factor):
        if not (mask >> j & 1) or mask >> i & 1:
            continue
        lo, hi = sorted((i, j))
        between = (mask % (1 << hi)) >> (lo+1)
        toggled = list(factor)
        toggled[a] ^= (1 << i) | (1 << j)
        updated = tuple(sorted(toggled[:cut])+sorted(toggled[cut:]))
        out[updated] += (-1)**between.bit_count()
    return tuple(out.items())


class Tensor:
    def __init__(self, n, pieces, points):
        assert len(points) == len(pieces) == len(set(points))
        self.n = n
        self.points = points
        self.cuts = [a for a, b, paired in pieces]
        self.reference = tuple(two_planes(n, a, b) if paired else one_piece(n, a, b)
                               for a, b, paired in pieces)
        self.size = total_dimension(n, pieces)
        self.roots = [(i, i+1) for i in range(n-1)]+[(i+1, i) for i in range(n-1)]

    def act(self, row, i, j, degree):
        out = defaultdict(int)
        coeffs = [pow(point, degree, PRIME) for point in self.points]
        for monomial, value in row.items():
            for k, factor in enumerate(monomial):
                if coeffs[k]:
                    for changed, sign in local(factor, self.cuts[k], i, j):
                        term = monomial[:k]+(changed,)+monomial[k+1:]
                        out[term] += value*coeffs[k]*sign
        return {key: v % PRIME for key, v in out.items() if v % PRIME}

    def coefficient(self, power, degree):
        """Coefficient in the divided negative highest-root current."""
        rows = {0: {self.reference: 1}}
        for _ in range(power):
            next_rows = defaultdict(dict)
            for e, v in rows.items():
                for i in range(min(len(self.points), degree-e+1)):
                    add(next_rows[e+i], self.act(v, self.n-1, 0, i))
            rows = next_rows
        result = {}
        add(result, rows.get(degree, {}), pow(factorial(power), -1, PRIME))
        return result

    def filtration(self, power, degree):
        """Insert the putative kernel first at each level, after lower degrees.

        Constant simple root operators together with E_n1 times the
        parameter generate the current algebra. Representatives reduced
        by earlier rows may be reused because their lower-degree errors
        stay in the previous filtration step after a homogeneous action.
        """
        pivots = {}
        all_grades, part_grades = Counter(), Counter()
        orbit, whole = deque(), deque([{self.reference: 1}])
        level = 0
        while orbit or whole or level == degree:
            following = [deque(), deque()]
            if level == degree:
                orbit.append(self.coefficient(power, degree))
            for index, rows in enumerate([orbit, whole]):
                while rows:
                    row = rows.popleft()
                    while row:
                        pivot = max(row)
                        if pivot not in pivots:
                            break
                        add(row, pivots[pivot], -row[pivot])
                    if not row:
                        continue
                    coeff = pow(row[pivot], -1, PRIME)
                    row = {m: c*coeff % PRIME for m, c in row.items()}
                    pivots[pivot] = row
                    key = level, weight(self.n, pivot)
                    all_grades[key] += 1
                    if index == 0:
                        part_grades[key] += 1
                    for i, j in self.roots:
                        child = self.act(row, i, j, 0)
                        if child:
                            rows.append(child)
                    forward = self.act(row, self.n-1, 0, 1)
                    if forward:
                        following[index].append(forward)
            orbit, whole = following
            level += 1
            if len(pivots) == self.size:
                break
        assert len(pivots) == self.size
        return all_grades, part_grades


def compute(params, u, test, spacing=0):
    n, r, a, b, c, d, p = params
    pieces = ([(a+1, b+1, False)]*(c-u)+[(a, b+1, False)]*(d-c+u)
              + [(a+1, b, False)]*u+[(a, b, False)]*(r-d-u)
              + [(a, b, True)]*p)
    assert len(pieces) == r+p
    points = tuple(i if not spacing else (i+3)**2 for i in range(r+p))
    tensor = Tensor(n, pieces, points)
    degree = (r-1)*(a+b)+d+u-1 if test else -1
    return tensor.filtration(a+b+1, degree)


def summary(data):
    totals = Counter()
    for (degree, wt), value in data.items():
        totals[degree] += value
    return [totals[i] for i in range(max(totals, default=-1)+1)]


def check(params, u):
    n, r, a, b, c, d, p = params
    assert 0 < u <= min(c, r-d) and c <= d
    before, kernel = compute(params, u, True)
    after, _ = compute(params, u-1, False, 1)
    smaller = n, r-2, a, b, c-1, d-1, p+1
    paired, _ = compute(smaller, u-1, False, 1)
    e = (r-1)*(a+b)+d+u-1
    moved = Counter({(i+e, wt): val for (i, wt), val in paired.items()})
    print(params, u, 'ranks', before.total(), after.total(), kernel.total(),
          'grades', summary(before), 'kernel from', e, summary(paired), flush=True)
    assert moved == kernel
    assert after+kernel == before
    if before.total() <= 300:
        assert compute(params, u, True, 1) == (before, kernel)


if __name__ == '__main__':
    print("modulus", PRIME, "parameters n r A B c d p, u of source")
    if len(argv) > 1:
        check(tuple(map(int, argv[1:-1])), int(argv[-1]))
    else:
        cases = [
            ((3, 2, 0, 0, 1, 1, 0), 1), ((4, 2, 1, 1, 1, 1, 0), 1),
            ((3, 2, 2, 1, 1, 1, 0), 1), ((3, 3, 1, 0, 1, 2, 0), 1),
            ((3, 3, 0, 1, 1, 1, 0), 1), ((4, 3, 0, 0, 1, 2, 0), 1),
            ((3, 4, 0, 0, 2, 2, 0), 1), ((3, 4, 0, 0, 2, 2, 0), 2),
            ((4, 4, 0, 0, 2, 2, 0), 2), ((3, 5, 0, 0, 2, 3, 0), 2),
            ((3, 2, 1, 1, 1, 1, 1), 1), ((3, 3, 1, 0, 1, 2, 1), 1),
            ((3, 2, 1, 0, 1, 1, 2), 1), ((4, 2, 0, 1, 1, 1, 1), 1),
        ]
        for data, amount in cases:
            check(data, amount)
