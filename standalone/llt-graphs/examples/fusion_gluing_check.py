"""Exact check of the auxiliary algebra in fusion-bases.

The test chord system and the constraint system are ordered. We compare
all pairs of matchings on distinct endpoints through four chords, and
also a four-terminal example with repeated endpoints. No equality is
assumed in the enumeration. A strict gap here is not a counterexample
to simultaneous bases.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product

from fusion_bases import crossings
from fusion_rules import Span


def matchings(points):
    if not points:
        yield ()
        return
    for j in range(1, len(points)):
        for rest in matchings(points[1:j]+points[j+1:]):
            yield ((points[0], points[j]),)+rest


@cache
def vectors(n, chords):
    """All ordered differences for i < j. Coordinate 0 is at the root."""
    cuts = [tuple(int(a < i <= b) for a, b in chords) for i in range(n)]
    return tuple(tuple(x-y for x, y in zip(u, v))
                 for u, v in combinations(cuts, 2))


def constraints(n, chords, bounds):
    result = {}
    for v, e in zip(vectors(n, chords), bounds, strict=True):
        if sum(map(abs, v)) <= e:
            continue
        w = max(v, tuple(-x for x in v))
        result[w] = min(result.get(w, e), e)
    return tuple(sorted(result.items()))


@cache
def dimensions(p, equations):
    """Hilbert numbers of the special quotient and number of sign points.

    A monomial in the square-zero variables is specified by a bit mask.
    Divide each kth power by k!. Insert its multiples by all monomials
    into the relation space with exact elimination over the rationals.
    """
    relations = Span()
    for v, e in equations:
        terms = {}
        for subset in combinations([i for i, x in enumerate(v) if x], e+1):
            mask = sum(1 << i for i in subset)
            terms[mask] = (-1)**sum(v[i] == -1 for i in subset)
        for z in range(1 << p):
            if z.bit_count()+e+1 <= p:
                relations.insert({u | z: c for u, c in terms.items() if not u & z})
    free = Counter(z.bit_count() for z in range(1 << p)
                   if z not in relations.pivots)
    signs = sum(all(abs(sum(x*y for x, y in zip(t, v))) <= e
                    for v, e in equations)
                for t in product((-1, 1), repeat=p))
    return tuple(free[i] for i in range(p+1)), signs


def in_range(chords):
    pairs = list(crossings(chords))
    active = {i for pair in pairs for i in pair}
    return len(active) <= 3 or any(all(i in pair for pair in pairs) for i in active)


def enumerate_pairs(p):
    systems = list(matchings(tuple(range(2*p))))
    totals = Counter()
    gaps = Counter()
    distances = [tuple(sum(map(abs, v)) for v in vectors(2*p, m)) for m in systems]
    for chords in systems:
        covered = in_range(chords)
        for bounds in distances:
            equations = constraints(2*p, chords, bounds)
            hilbert, signs = dimensions(p, equations)
            gap = sum(hilbert)-signs
            assert gap >= 0 and (not covered or gap == 0)
            totals[covered] += 1
            gaps[gap] += 1
    print(p, 'chords;', totals.total(), 'ordered pairs;', totals[True],
          'in the gluing range; gaps', sorted(gaps.items()))


def repeated_example():
    chords = ((0, 2), (0, 2), (1, 3), (1, 3))
    equations = constraints(4, chords, (2,)*6)
    hilbert, signs = dimensions(4, equations)
    assert hilbert == (1, 4, 6, 2, 0) and signs == 12
    print('Repeated endpoints:', hilbert, sum(hilbert), 'versus', signs)


if __name__ == '__main__':
    for size in range(5):
        enumerate_pairs(size)
    repeated_example()
