#!/usr/bin/env python3
"""Tests for rectangles.tex, using integer Kostka flows, lattices and Hall operators.

Run with Python 3, no extra packages. Branch trees use slope_checks.py.
We keep the two counting programs disjoint. Finite interpolation and field
checks test normalizations, not assertions about complex varieties.
"""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod

from cyclic_checks import PRIMES, act, normalize, predicted
from hall_action import interpolate, partitions
from slope_checks import evaluate
from torus_ideals import flag_count, lattice_counts


def decreasing(xs):
    return tuple(sorted((x for x in xs if x), reverse=True))


def b(shape):
    return sum(i*x for i, x in enumerate(shape))


def pairs(xs):
    return sum(comb(x, 2) for x in xs)


def conjugate(shape):
    return tuple(sum(x >= i for x in shape) for i in range(1, max(shape, default=0)+1))


@dataclass(frozen=True)
class Data:
    # normalization orders (n,m) for the two coordinates, and the branch rank a
    branches: tuple
    length: int
    dimension: int

    @property
    def rank(self):
        return sum(n*a for n, m, a in self.branches)

    @property
    def columns(self):
        return decreasing(a for n, m, a in self.branches for _ in range(n))

    @property
    def height(self):
        return self.dimension+pairs(self.columns)

    @property
    def rectangles(self):
        rects = []
        for n, m, a in self.branches:
            m = min(n, m)
            rects.extend((j*n//m-(j-1)*n//m, a) for j in range(1, m+1))
        return tuple(sorted(rects, reverse=True))


def invariants(tree):
    """Compute from branch delta and pairwise contact changes, not from Hall shifts."""
    if isinstance(tree, int):
        return Data(((1, 1, tree),), 0, 0)
    sections = []
    length = dimension = 0
    for e, d, children in tree:
        for child in children:
            sub = invariants(child)
            length += sub.length
            dimension += sub.dimension
            for n, _, a in sub.branches:
                z, w = e*n, d*n
                change = (z*w-z-w+n)//2
                length += a*change
                dimension += a*a*change
                for u, v, h in sections:
                    contact = min(z*v, w*u)
                    length += min(a, h)*contact
                    dimension += a*h*contact
                sections.append((z, w, a))
    return Data(tuple(sections), length, dimension)


def divisions(total, limits):
    if not limits:
        if total == 0:
            yield ()
        return
    for head in range(min(total, limits[0])+1):
        for rest in divisions(total-head, limits[1:]):
            yield (head,)+rest


@cache
def cost(rows, cols):
    if not rows:
        assert not cols
        return 0
    return min(pairs(v) + cost(rows[1:], decreasing(x-y for x, y in zip(cols, v)))
               for v in divisions(rows[0], cols))


def sign(perm):
    return (-1)**sum(i > j for i, j in combinations(perm, 2))


@cache
def jacobi(lam):
    result = Counter()
    for sigma in permutations(range(len(lam))):
        terms = tuple(x-i+sigma[i] for i, x in enumerate(lam))
        if min(terms, default=0) >= 0:
            result[decreasing(terms)] += sign(sigma)
    return tuple((x, y) for x, y in result.items() if y)


@cache
def kostka(lam, nu):
    """Ordinary Kostka numbers by horizontal-strip removal."""
    if not nu:
        return int(not lam)
    steps = tuple(x-y for x, y in zip(lam, lam[1:]+(0,)))
    return sum(kostka(decreasing(x-z for x, z in zip(lam, take)), nu[1:])
               for take in divisions(nu[0], steps))


@cache
def lr_test(nu, budget):
    """In h coordinates, sum the products of Schur functions with total b = budget."""
    if not nu:
        return (((), 1),) if budget == 0 else ()
    result = Counter()
    for shape in partitions(nu[0]):
        if b(shape) > budget:
            continue
        tail = lr_test(nu[1:], budget-b(shape))
        for terms, factor in jacobi(shape):
            for rest, value in tail:
                result[decreasing(terms+rest)] += factor*value
    return tuple((x, y) for x, y in result.items() if y)


def leading(lam, nu, budget):
    return sum(v*kostka(lam, a) for a, v in lr_test(nu, budget))


def generalized(rectangles):
    """Parabolic Kostka polynomials by nonnegative flows on the positive roots
    across blocks, with the dot-action sign. No Hall operators are used here.
    """
    size = sum(a for l, a in rectangles)
    blocks = tuple(i for i, (l, a) in enumerate(rectangles) for _ in range(a))
    gamma = tuple(l for l, a in rectangles for _ in range(a))
    start = tuple(g+size-1-i for i, g in enumerate(gamma))
    result = Counter()

    def insert(j, values, degree):
        if j < 0:
            shape = tuple(x-size+1+i for i, x in enumerate(sorted(values, reverse=True)))
            result[decreasing(shape), degree] += sign(values)*(-1)**comb(size, 2)
            return
        width = blocks.index(blocks[j])
        # Each unit sent to a strictly earlier block adds one to the degree.
        for move in range(values[j]+1 if width else 1):
            final = values[j]-move
            if final in values[j+1:]:
                continue
            for take in divisions(move, (move,)*width):
                changed = tuple(x+y for x, y in zip(values, take))
                insert(j-1, changed+values[width:j]+(final,)+values[j+1:], degree+move)

    insert(size-1, start, 0)
    return {k: v for k, v in result.items() if v}


def spectrum(data):
    rects = data.rectangles
    d_rect = sum(min(l, k)*min(a, h) for (l, a), (k, h) in combinations(rects, 2))
    assert d_rect <= data.length
    values = generalized(rects)
    assert values and min(values.values()) > 0
    assert max(j for a, j in values) == d_rect
    return {(a, j+data.length-d_rect): v for (a, j), v in values.items()}


def top_orbit(data, y):
    ranks = sorted(a for n, m, a in data.branches)
    # Clear all negative exponents before evaluation in integers.
    drops = [h-j for a, h in zip(ranks, ranks[1:]) for j in range(a)]
    assert data.dimension >= sum(drops)
    return y**(data.dimension-sum(drops))*prod(y**i-1 for i in drops)


def flag_geometry(limit=9):
    """Check the cost characterization separately on every nilpotent type."""
    count = 0
    for n in range(1, limit+1):
        for lam in partitions(n):
            cols = conjugate(lam)
            p = PRIMES[0]
            for nu in partitions(n):
                loss = cost(cols, nu)
                dim = b(lam)-loss
                points = list(range(2, 2+dim+3))
                ys = [flag_count(cols, nu, y) % p for y in points]
                coeffs = interpolate(points, ys, p)
                top = leading(lam, nu, loss)
                assert top > 0 and coeffs[dim:] == [top, 0, 0], (lam, nu, loss, coeffs, top)
                count += 1
    print('Weak flag fibers, dimension and multiplicity', count, flush=True)


def predict_at(tree, data, y, p):
    return predicted(data.rank, data.length, lambda h: evaluate(tree, h)[0], y, False, p)


def leading_table(data, spec):
    result = {}
    for nu in partitions(data.rank):
        loss = cost(data.columns, nu)
        top = [0]*(data.length+1)
        for (lam, j), v in spec.items():
            top[j] += v*leading(lam, nu, loss)
        assert min(top) >= 0 and top[-1] > 0
        result[nu] = (data.height-loss, top)
    return result


def isolate(tree):
    """List of independent one-branch slope words, for the gluing test."""
    if isinstance(tree, int):
        return [tree]
    return [[(e, d, [one])] for e, d, children in tree
            for child in children for one in isolate(child)]


def specialize(tree, y, p):
    data = invariants(tree)
    if data.dimension == 0:
        assert len(data.branches) == 1
        return {nu: flag_count(data.columns, nu, y) % p for nu in partitions(data.rank)}
    return {nu: sum(values) % p for nu, values in predict_at(tree, data, y, p).items()}


def split_flags(nu, tables, p):
    if len(tables) == 1:
        return tables[0][nu]
    first, rest = tables[0], tables[1:]
    width = sum(next(iter(first)))
    answer = 0
    for steps in divisions(width, nu):
        left = decreasing(steps)
        right = decreasing(x-y for x, y in zip(nu, steps))
        answer += first[left]*split_flags(right, rest, p)
    return answer % p


def compare(name, tree, p, direct=None):
    data = invariants(tree)
    spec = spectrum(data)
    check_chain(spec)
    targets = leading_table(data, spec)
    branches = isolate(tree)
    cross = data.dimension-sum(invariants(br).dimension for br in branches)
    points = list(range(3, 3+data.height+3))
    outputs = []
    for y in points:
        table = predict_at(tree, data, y, p)
        top = top_orbit(data, y)
        if len(branches) > 1:
            factors = [specialize(br, y, p) for br in branches]
        for nu, row in table.items():
            assert row[-1] == top*flag_count(data.columns, nu, y) % p
            if len(branches) > 1:
                assert sum(row) % p == pow(y, cross, p)*split_flags(nu, factors, p) % p
        outputs.append(table)
    cells = 0
    for nu, (dimension, target) in targets.items():
        for length, count in enumerate(target):
            ys = [table[nu][length] for table in outputs]
            coeffs = interpolate(points, ys, p)
            assert not any(coeffs[dimension+1:]), (name, nu, length, coeffs)
            assert coeffs[dimension] == count, (name, nu, length, coeffs, target)
            cells += 1
    if direct:
        for y, level, observed in direct:
            expected = outputs[points.index(y)]
            for nu, row in expected.items():
                from_lattices = sum(c*flag_count(cols, nu, y) for cols, c in observed.items())
                assert from_lattices % p == row[level], (name, y, level, nu)
    print(name, p, 'n D R A', data.rank, data.length, data.dimension, data.height,
          'rectangles', data.rectangles, 'nonzero Schur terms', len(spec),
          'flag coefficients', cells, flush=True)
    return cells


def lattice_test(model, tree, values, cutoff):
    """Count all lattices, then remove the powers of (1-sY^j)^(-1)."""
    data = invariants(tree)
    rows = []
    for y in values:
        counts = list(lattice_counts(data.rank, y, cutoff, normalize(model), act))
        for _, _, a in data.branches:
            for i in range(a):
                for j in reversed(range(1, len(counts))):
                    for cols, c in counts[j-1].items():
                        counts[j][cols] -= y**i*c
        for length, counter in enumerate(counts):
            assert min(counter.values(), default=0) >= 0
            if length > data.length:
                assert not any(counter.values())
            else:
                if length == data.length:
                    assert +counter == Counter({data.columns: top_orbit(data, y)})
                rows.append((y, length, counter))
    return rows


def cases():
    section = (1, {1: 1})
    half = (2, {1: 1})
    cusp = (3, {2: 1})
    node = [(1, 1, [1, 1])]
    mixed = [(2, 1, [1]), (3, 2, [1])]
    return [
        ('node', node, ([section, (1, {1: 2})], [3, 5], 2)),
        ('cusp', [(3, 2, [1])], ([cusp], [3, 5], 2)),
        ('two ranks', [(1, 1, [1, 2])], ([section, section, (1, {1: 2})], [3, 5], 2)),
        ('doubled cusp', [(3, 2, [2])], ([cusp, cusp], [3, 5], 2)),
        ('mixed order', mixed, ([half, cusp], [3], 4)),
        ('contact', [(1, 2, [1, 2])], None),
        ('distinct colors', [(1, 1, [1, 2, 3])], None),
        ('two smooth sections', [(2, 1, [1, 1])], None),
        ('different widths', [(2, 1, [2]), (1, 1, [1])], None),
        ('two repeated', [(2, 1, [2]), (1, 1, [2])], None),
        ('three slopes', [(2, 1, [1]), (3, 2, [1]), (1, 1, [1])], None),
        ('inversion', [(3, 2, [1]), (4, 3, [1])], None),
        ('multiple residual', [(2, 1, [[(2, 3, [1])]])], None),
        ('two levels', [(2, 1, [node]), (1, 1, [1])], None),
        ('upper repeat', [(3, 2, [1]), (1, 1, [2])], None),
        ('upper and lower', [(2, 1, [1]), (3, 2, [1]), (1, 2, [1])], None),
        ('nested slopes', [(1, 1, [mixed])], None),
        ('two colors and tie', [(3, 2, [2]), (1, 1, [1])], None),
        ('longer rational slope', [(5, 3, [1])], None),
        ('Euclidean remainder', [(7, 5, [1])], None),
        ('repeated depth', [(3, 4, [2])], None)
    ]


@cache
def gaussian(j, r):
    if not r or not j:
        return (1,)
    a = gaussian(j-1, r)
    b = gaussian(j, r-1)
    value = list(a)+[0]*r
    for i, c in enumerate(b):
        value[j+i] += c
    return tuple(value)


def multiply(a, b):
    values = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            values[i+j] += x*y
    return values


def strings(lam, rect):
    """Fermionic multiplicities for current-algebra fusion, in its own grading."""
    out = Counter()
    n = sum(lam)
    sizes = [sum(lam[i:])-sum(w*max(0, h-i) for w, h in rect) for i in range(1, n+1)]
    if min(sizes) < 0:
        return out
    source = [decreasing(w for w, h in rect if h == i) for i in range(n+1)]

    def width(shape, j):
        return sum(min(z, j) for z in shape)

    for middle in product(*(partitions(m) for m in sizes)):
        seq = ((),)+middle
        bins = []
        degree = 0
        for i in range(1, n):
            shape = seq[i]
            for length in shape:
                degree += width(shape, length)-width(seq[i+1], length)
            for a in range(1, n+1):
                p = (width(source[i], a)+width(seq[i-1], a)+width(seq[i+1], a)
                     -2*width(shape, a))
                if p < 0:
                    break
                if shape.count(a):
                    bins.append((p, shape.count(a)))
            else:
                continue
            break
        else:
            ys = [1]
            for p, k in bins:
                ys = multiply(ys, gaussian(p, k))
            for j, y in enumerate(ys):
                out[degree+j] += y
    return out


def check_fusion(rect, spec, n, deg):
    tr = tuple((h, w) for w, h in rect)
    for shape in partitions(n):
        expected = Counter({j: x for (a, j), x in spec.items() if a == shape})
        assert strings(conjugate(shape), tr) == expected, (shape, rect)
        reversed_spec = Counter({deg-j: x for j, x in expected.items()})
        assert strings(shape, rect) == reversed_spec, (shape, rect)


def immediate(low, high):
    """Dominated, with at most one box moved."""
    width = max(len(low), len(high))
    a = low+(0,)*(width-len(low))
    h = high+(0,)*(width-len(high))
    return (sum(abs(x-y) for x, y in zip(a, h)) <= 2 and
            all(sum(a[:j]) <= sum(h[:j]) for j in range(1, width+1)))


def check_chain(spec):
    levels = {}
    for shape, j in spec:
        levels.setdefault(j, []).append(shape)
    for j in range(min(levels), max(levels)):
        a, b = levels[j], levels[j+1]
        assert all(any(immediate(u, v) for v in b) for u in a), (a, b)
        assert all(any(immediate(u, v) for u in a) for v in b), (a, b)
    return len(spec)


def lists(n, limit=None):
    if n == 0:
        yield ()
        return
    # Enumerate by area while generating the list in decreasing width order.
    for size in range(1, n+1):
        for h in range(1, size+1):
            if size % h:
                continue
            k = (size//h, h)
            if limit is None or k <= limit:
                for tail in lists(n-size, k):
                    yield (k,)+tail


def chains(limit=7):
    ncases = nterms = total = 0
    for n in range(1, limit+1):
        for rect in lists(n):
            spec = generalized(rect)
            deg = sum(min(l, k)*min(a, h) for (l, a), (k, h) in combinations(rect, 2))
            assert min(spec.values()) > 0
            assert min(j for m, j in spec) == 0 and max(j for m, j in spec) == deg
            check_fusion(rect, spec, n, deg)
            ncases += 1
            nterms += check_chain(spec)
            theta = decreasing(h for l, h in rect for _ in range(l))
            for nu in partitions(n):
                loss = cost(theta, nu)
                support = {j for lam, j in spec if cost(conjugate(lam), nu) == loss}
                assert support == set(range(min(support), deg+1))
                total += 1
    print('Rectangle lists, Schur support entries, flag intervals (both fusion gradings)',
          ncases, nterms, total, flush=True)


def main():
    flag_geometry()
    chains()
    total = exact = 0
    for name, tree, raw in cases():
        direct = None
        if raw:
            model, values, cutoff = raw
            direct = lattice_test(model, tree, values, cutoff)
            exact += len(direct)*len(partitions(invariants(tree).rank))
        counts = [compare(name, tree, p, direct) for p in PRIMES]
        assert len(set(counts)) == 1
        total += counts[0]
    print('Per prime:', total, 'leading flag coefficients;', exact, 'lattice checks')


if __name__ == '__main__':
    main()
