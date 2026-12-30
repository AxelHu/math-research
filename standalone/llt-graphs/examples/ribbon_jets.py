"""Direct tests of a two-copy jet filtration, over Q.

A row of the jet matrix is the coefficient of x^a z^b in
v(x) tensor v(x+z). Its total z degree is the level. The columns
are pairs of exterior-basis words. A separate tableau loop calculates
the cospin LLT polynomial with the same pair of shapes.

All changes of basis use integers. We test the swap modulo the *previous*
space before adding the rows in a new degree. Permuting the letters
identifies all weights in an orbit, so only decreasing weights are retained.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb, gcd, prod


class Basis:
    def __init__(self):
        self.pivots = {}

    def reduce(self, row):
        row = {k: v for k, v in row.items() if v}
        while row:
            lead = min(row)
            if lead not in self.pivots:
                break
            other = self.pivots[lead]
            a, b = other[lead], row[lead]
            d = gcd(a, b)
            row = {k: v for k in row.keys() | other.keys()
                   if (v := (a//d)*row.get(k, 0) - (b//d)*other.get(k, 0))}
        return row

    def add(self, row):
        reduced = self.reduce(row)
        if not reduced:
            return False
        d = gcd(*reduced.values())
        self.pivots[min(reduced)] = {k: v//d for k, v in reduced.items()}
        return True


@cache
def reordered(column):
    return tuple((word, (-1)**sum(a > b for a, b in combinations(word, 2)))
                 for word in permutations(column))


@cache
def taylor(counts):
    """Coefficient of each z^b in (x+z)^counts, with the x exponents implicit."""
    return [(sum(b), b, prod(comb(a, c) for a, c in zip(counts, b, strict=True)))
            for b in product(*(range(a+1) for a in counts))]


def leading(weight):
    return all(a >= b for a, b in zip(weight, weight[1:]))


def adds(x, y):
    return tuple(i+j for i, j in zip(x, y, strict=True))


def exterior(sh, m):
    """Expand each column determinant in the independent row variables."""
    columns = [sorted(y for i, y in sh if i == x) for x in sorted({i for i, _ in sh})]
    height = max(max(c) for c in columns)+1
    slots = [combinations(range(m), len(c)) for c in columns]
    patterns = defaultdict(lambda: defaultdict(Counter))
    for idx, word in enumerate(product(*slots)):
        freq = Counter(sum(word, ()))
        weight = tuple(freq[i] for i in range(m))
        for terms in product(*(reordered(c) for c in word)):
            a = [0]*(height*m)
            for (w, _), c in zip(terms, columns, strict=True):
                for i, y in zip(w, c, strict=True):
                    a[y*m+i] += 1
            patterns[weight][tuple(a)][idx] += prod(sign for _, sign in terms)
    return patterns


def jet_ranks(sh, m):
    patterns = exterior(sh, m)
    matrices = defaultdict(lambda: defaultdict(Counter))
    for (v, left), (w, right) in product(patterns.items(), repeat=2):
        weight = adds(v, w)
        if not leading(weight):
            continue
        for (i, a), (j, b) in product(left.items(), right.items()):
            total = adds(i, j)
            tensor = [((k, l), x*y) for (k, x), (l, y) in product(a.items(), b.items())]
            for deg, z, c in taylor(j):
                # total and z determine the x exponents.
                row = matrices[weight, deg][total, z]
                for col, scalar in tensor:
                    row[col] += scalar*c
    dimensions = Counter()
    spaces = defaultdict(Basis)
    for weight, j in sorted(matrices):
        basis = spaces[weight]
        rows = matrices[weight, j].values()
        for row in rows:
            diff = row.copy()
            for (x, y), t in row.items():
                diff[y, x] -= (-1)**j * t
            assert not basis.reduce(diff), (sh, m, weight, j)
        dimensions[weight, j] = sum(basis.add(row) for row in rows)
    return +dimensions


def tableau_counts(sh, m):
    """Raw LLT by directed attacks, with ordinary French tableau inequalities."""
    n = len(sh)
    content = [x-y for x, y in sh]
    same = [(i, j) for i in range(n) for j in range(n) if content[i] == content[j]]
    up = [(i, j) for i in range(n) for j in range(n) if content[i]+1 == content[j]]
    row = [(i, sh.index((x+1, y))) for i, (x, y) in enumerate(sh) if (x+1, y) in sh]
    col = [(i, sh.index((x, y+1))) for i, (x, y) in enumerate(sh) if (x, y+1) in sh]
    words = [(w, tuple(w.count(i) for i in range(m))) for w in product(range(m), repeat=n)
             if all(w[i] <= w[j] for i, j in row) and all(w[i] < w[j] for i, j in col)]

    def inversions(u, v):
        return sum(u[i] > v[j] for i, j in same) + sum(v[i] > u[j] for i, j in up)

    greedy = tuple(y-min(b for a, b in sh if x == a) for x, y in sh)
    shift = inversions(greedy, greedy)
    result = Counter()
    for (u, a), (v, b) in product(words, repeat=2):
        key = adds(a, b)
        if leading(key):
            result[key, inversions(u, v)-shift] += 1
    assert min((d for _, d in result), default=0) == 0
    return result


def ribbon(path):
    x, y = 0, sum(path)
    boxes = [(x, y)]
    for down in path:
        x, y = x+1-down, y-down
        boxes.append((x, y))
    return tuple(boxes)


def check(sh, m):
    left = jet_ranks(sh, m)
    right = tableau_counts(sh, m)
    assert left == right, (m, sh, sorted((left-right).items())[:4], sorted((right-left).items())[:4])
    return len(right), sum(right.values())


def ribbons():
    for m, end in [(1, 7), (2, 7), (3, 5), (4, 4), (6, 3)]:
        shapes = terms = dimension = 0
        for n in range(1, end+1):
            for path in product([0, 1], repeat=n-1):
                hits, d = check(ribbon(path), m)
                terms += hits
                dimension += d
                shapes += 1
        print(f'm={m} through n={end}: {shapes} shapes, {terms} weight/degree pairs, '
              f'{dimension} dominant dimensions')


if __name__ == '__main__':
    ribbons()
