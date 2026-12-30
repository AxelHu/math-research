"""Check all bidegrees in the two-axis hook formula against the HHL expansion.

For each marked subset the two graph factors use deletion and contraction,
including loops and parallel copies. No Möbius sums appear in this path.
The reference path uses HHL, partition weights, and inverse Kostka coefficients.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from sys import argv

from bicumulants import blocks, numerator, partitions, quotient


def ordered(edges):
    return tuple(sorted((min(i, j), max(i, j)) for i, j in edges))


@cache
def tutte(n, edges):
    if not edges:
        return (1,) if n == 1 else ()
    (a, b), rest = edges[0], edges[1:]
    if a == b:
        p = tutte(n, rest)
        return (0,) + p if p else ()

    def glue(i):
        if i == b:
            return a
        return i - int(i > b)

    smaller = ordered((glue(i), glue(j)) for i, j in rest)
    left = tutte(n, rest)
    right = tutte(n-1, smaller)
    if not right:
        assert not left
        return ()
    # Deletion contributes zero for a bridge by the spanning convention.
    m = max(len(left), len(right))
    return tuple(x+y for x, y in zip(left+(0,)*(m-len(left)),
                                     right+(0,)*(m-len(right)), strict=True))


@cache
def factor(colors, positions):
    edges = ordered((colors[i], colors[j]) for i in positions for j in range(i))
    p = tutte(1+max(colors), edges)
    if p:
        assert len(p) == len(edges) - max(colors) + 1
        lo = sum(i == j for i, j in edges)
        assert not any(p[:lo]) and min(p[lo:]) > 0
    return tuple((i, a) for i, a in enumerate(p) if a)


@cache
def subsets(lam, k):
    cells = [(i, j) for j, width in enumerate(lam) for i in range(width) if i or j]
    return Counter((tuple(sorted(i for i, _ in sel)), tuple(sorted(j for _, j in sel)))
                   for sel in combinations(cells, k))


def check(n):
    tests = terms = positive = 0
    for lam in partitions(n):
        for c in blocks(lam[0]):
            for r in blocks(len(lam)):
                data = numerator(lam, c, r)
                for k in range(n):
                    nu = (n-k,) + (1,)*k
                    from_hhl = quotient(data, nu, (1,)*max(c), (1,)*max(r))
                    formula = Counter()
                    for (H, V), multiplicity in subsets(lam, k).items():
                        terms += multiplicity
                        x = factor(c, H)
                        if not x:
                            continue
                        y = factor(r, V)
                        for i, a in x:
                            for j, b in y:
                                formula[i, j] += a*b*multiplicity
                    assert formula == from_hhl, (lam, c, r, k, formula, from_hhl)
                    tests += 1
                    positive += bool(formula)
    print(n, "hooks", tests, "nonzero", positive, "marked subsets", terms, flush=True)


if __name__ == "__main__":
    for n in range(1, int(argv[1] if len(argv) > 1 else 7)+1):
        check(n)
