"""Simultaneous principal-unit invariants on the incidence jet.

Monomials split by the weight of the constant diagonal GL_n and the jet
degree. The quotient by the incidence coefficients is computed first.
Separate derivative matrices test both independent principal unit groups.
All ranks here are over the prime field and are numerical checks only.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb
from sys import argv

from truncated_ballot import PRIME, Quotient, add


def monos(n, r, degree, start):
    for m in combinations_with_replacement(range(start, start+n*r), degree):
        weights = Counter(j % n for j in m)
        yield m, tuple(weights[i] for i in range(n)), sum(j//n % r for j in m)


def blocks(n, r, a, b, chamber):
    """Keep one GL_n weight per permutation orbit if requested."""
    by_weight = defaultdict(lambda: defaultdict(list))
    x = list(monos(n, r, a, 0))
    y = list(monos(n, r, b, n*r))
    for left, u, i in x:
        for right, v, j in y:
            weight = tuple(s-t for s, t in zip(u, v))
            if not chamber or all(w >= z for w, z in zip(weight, weight[1:])):
                by_weight[weight][i+j].append(left+right)
    return by_weight


def orbit_size(weight):
    result = 1
    left = len(weight)
    for count in Counter(weight).values():
        result *= comb(left, count)
        left -= count
    return result


def pairing(n, r, multiples, d, index):
    """Multiply the jet equations by all remaining monomials."""
    quotient = Quotient(len(index))
    for j in range(min(r, d+1)):
        for m in multiples.get(d-j, ()):
            relation = {}
            for k in range(j+1):
                for i in range(n):
                    pair = (n*k+i, n*(r+j-k)+i)
                    relation[index[tuple(sorted(m+pair))]] = 1
            quotient.kill(relation)
    return quotient


def derivatives(n, r, d, m, previous):
    """One column for all logarithmic derivatives, before and after restriction."""
    ordinary, reduced = {}, {}
    for z, exponent in Counter(m).items():
        for k in range(1, z//n % r+1):
            target = list(m)
            target.remove(z)
            target.append(z-n*k)
            index, projection = previous[d-k]
            pos = index[tuple(sorted(target))]
            label = z//(n*r), k
            add(ordinary, {(label, pos): exponent})
            for i, c in projection[pos].items():
                add(reduced, {(label, i): c*exponent})
    return ordinary, reduced


def invariants(n, r, a, b, chamber=True):
    positions = blocks(n, r, a, b, chamber)
    multiples = blocks(n, r, a-1, b-1, chamber) if a*b else {}
    sizes, lifts = Counter(), Counter()
    for weight, degrees in sorted(positions.items()):
        orbit = orbit_size(weight) if chamber else 1
        previous = {}
        for d, basis in sorted(degrees.items()):
            index = {m: i for i, m in enumerate(basis)}
            quotient = pairing(n, r, multiples.get(weight, {}), d, index)
            table, dimension = quotient.project()
            before, after, joint = Quotient(0), Quotient(0), Quotient(0)
            for i, m in enumerate(basis):
                src, dst = derivatives(n, r, d, m, previous)
                # The rank of the stacked map minus the derivative rank
                # is the dimension of the image of the ambient kernel.
                combined = src.copy()
                combined.update({((2, 0), j): value for j, value in table[i].items()})
                joint.kill(combined)
                before.kill(src)
                if i not in quotient.pivots:
                    after.kill(dst)
            size = dimension - len(after.pivots)
            lift = len(joint.pivots) - len(before.pivots)
            assert 0 <= lift <= size
            sizes[d] += orbit*size
            lifts[d] += orbit*lift
            previous[d] = index, table
    return sizes, lifts


def dim(n, a, b):
    return (comb(n+a-1, n-1)*comb(n+b-1, n-1)
            - comb(n+a-2, n-1)*comb(n+b-2, n-1))


def expected(n, r, a, b):
    total = 1
    for i in range(1, r+1):
        v = (b+r-i)//r
        total *= dim(n, (a+b+r-i)//r-v, v)
    return total


def aligned(n, r, a, b):
    value = 1
    for i in range(1, r+1):
        value *= dim(n, (a+r-i)//r, (b+r-i)//r)
    return value


def check(n, r, a, b, chamber=True):
    sizes, lifts = invariants(n, r, a, b, chamber)
    target = expected(n, r, a, b)
    gap = sizes-lifts
    print((n, r, a, b), "target", target, "observed", sizes.total(),
          "ambient", lifts.total(), "new", sorted(gap.items()), flush=True)
    assert sizes.total() == target
    assert lifts.total() == aligned(n, r, a, b)


if __name__ == "__main__":
    print("modulus", PRIME)
    if len(argv) == 5:
        check(*map(int, argv[1:]))
    else:
        for case in [(3, 2, 1, 1), (3, 2, 2, 1), (3, 3, 2, 2),
                     (4, 3, 2, 1), (3, 3, 3, 2), (4, 3, 3, 2),
                     (3, 4, 4, 1), (3, 4, 2, 3), (3, 3, 4, 2),
                     (3, 4, 3, 3), (4, 3, 4, 1), (3, 5, 2, 1),
                     (3, 5, 1, 4), (3, 3, 0, 4)]:
            check(*case)
