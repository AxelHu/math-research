#!/usr/bin/env python3
"""Verify the three-copy certificate in Three scales for permutation moments.

Run python3 -B tools/check_phase_scales.py from the project root.
Uses the standard library and the matching verifier in phase_scales_wiring.py.
No field sample enters the characteristic-zero classification.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, lcm

from phase_scales_wiring import FORMS, analyze, character, check, shortest_negative_norm

PERMS = tuple(permutations(range(3)))
PAIRS = tuple(combinations(range(3), 2))
TARGET = (7, 17, 23, 31, 41, 47, 71, 73, 79, 103, 127)


def representatives():
    """Fix the first permutation to id, then quotient by simultaneous conjugation."""
    conjugate = [[PERMS.index(tuple(g[q[g.index(i)]] for i in range(3)))
                  for q in PERMS] for g in PERMS]
    for t in product(range(6), repeat=6):
        if all(t <= tuple(c[x] for x in t) for c in conjugate):
            yield (0,) + t


@lru_cache(None)
def factors(n):
    """Prime factors with multiplicities of a positive integer."""
    check(n > 0, "nonpositive argument in factorization")
    d, out = 2, Counter()
    while d * d <= n:
        while n % d == 0:
            n //= d
            out[d] += 1
        d += 1
    if n > 1:
        out[n] += 1
    return out


def integral_kernel(rows, n):
    """Return a rational nullspace basis scaled to integers, and a pivot minor."""
    pivots = {}
    det = Fraction(1)
    for row in rows:
        v = [Fraction(x) for x in row]
        for i in range(n):
            c = v[i]
            if not c:
                continue
            if i not in pivots:
                det *= c
                pivots[i] = [x / c if x else 0 for x in v]
                break
            for j in range(i, n):
                if pivots[i][j]:
                    v[j] -= c * pivots[i][j]
    check(det.denominator == 1, "pivot product should be an integer minor")
    basis = []
    for free in range(n):
        if free in pivots:
            continue
        v = [0] * n
        v[free] = 1
        for i in sorted(pivots, reverse=True):
            v[i] = -sum(x * y for x, y in zip(v, pivots[i]) if x and y)
        scale = lcm(*(x.denominator for x in v))
        check(det.numerator % scale == 0, "basis denominator not dividing the pivot minor")
        basis.append([int(x * scale) for x in v])
    for vector in basis:
        check(all(sum(x * y for x, y in zip(row, vector)) == 0 for row in rows),
              "integer basis failed substitution")
    return basis, abs(det.numerator)


def base_kernel(perms):
    """Fix X_{k-1}=0 and eliminate Y_{k-1} by the row sum."""
    rows = []
    width = 4 * (len(perms[0]) - 1)
    for form, perm in zip(FORMS, perms):
        for y, x in enumerate(perm[:-1]):
            row = [0] * (2 * width)
            if 4 * x < width:
                row[4*x:4*x+4] = form
            row[width+4*y:width+4*y+4] = [-c for c in form]
            rows.append(row)
    basis, minor = integral_kernel(rows, 2 * width)
    expanded = []
    for v in basis:
        last = [sum(v[j+i] - v[width+j+i] for j in range(0, width, 4))
                for i in range(4)]
        expanded.append(v[:width] + [0] * 4 + v[width:] + last)
    return expanded, minor


def defect(basis, j):
    half = len(basis[0]) // 2

    def entry(v, w):
        return sum(v[t+j] * w[t+j] - v[t+j+half] * w[t+j+half]
                   for t in range(0, half, 4))

    return [[entry(v, w) for v in basis] for w in basis]


def restrictions(basis, bad):
    """On three copies, test all independent families of at most d-1 equalities."""
    yield basis
    dim = len(basis)
    check(dim <= 3, "unexpected dimension for a nontrivial pair of defects")
    equations = []
    for form in FORMS:
        for i, j in PAIRS:
            equation = [sum(c * (v[4*i+t] - v[4*j+t]) for t, c in enumerate(form))
                        for v in basis]
            if any(equation):
                equations.append(equation)
    for d in range(1, dim):
        for rows in combinations(equations, d):
            if dim == 2:
                a, b = rows[0]
                minor = gcd(a, b)
                kernel = [[b // minor, -a // minor]]
            else:
                kernel, minor = integral_kernel(rows, dim)
            bad.update(factors(minor))
            if len(kernel) != dim - d:
                continue
            yield [[sum(x * y for x, y in zip(row, col)) for col in zip(*basis)]
                   for row in kernel]


def principal_norm(a, c):
    """Norm of a maximal-rank nonzero principal minor over Q(sqrt(2))."""
    n = len(a)
    for r in range(n, 0, -1):
        for indices in combinations(range(n), r):
            s, t = 0, 0
            for perm in permutations(indices):
                x, y = 1, 0
                for i, j in zip(indices, perm):
                    x, y = x*a[i][j] + 2*y*c[i][j], y*a[i][j] + x*c[i][j]
                sign = (-1)**sum(i > j for i, j in combinations(perm, 2))
                s += sign*x
                t += sign*y
            if s or t:
                return r, abs(s*s - 2*t*t)
    return 0, 1


def is_zero(matrix):
    return not any(any(row) for row in matrix)


def classify():
    bad = {key: set() for key in ("matching", "equality", "norm")}
    stats, classes = Counter(), Counter()
    for indices in representatives():
        basis, minor = base_kernel(tuple(PERMS[i] for i in indices))
        bad["matching"].update(factors(minor))
        if is_zero(defect(basis, 1)) or is_zero(defect(basis, 2)):
            stats["scalar"] += 1
            continue
        stats[f"d={len(basis)}"] += 1
        for sub in restrictions(basis, bad["equality"]):
            _, norm = principal_norm(defect(sub, 1), defect(sub, 2))
            f = factors(norm)
            bad["norm"].update(f)
            classes[tuple(sorted(q for q in f if q > 2 and f[q] % 2))] += 1

    check(stats == {"scalar": 6827, "d=2": 1220, "d=3": 4}, "orbit counts")
    expected = {
        (): 22034, (7,): 2432, (17,): 540, (17, 23): 60, (23,): 240,
        (31,): 1442, (41,): 300, (47,): 180, (71,): 120, (73,): 120,
        (79,): 60, (103,): 60, (127,): 60,
    }
    check(classes == expected and sum(classes.values()) == 27648, "norm counts")
    check(bad == {
        "matching": {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 103},
        "equality": {2, 3, 5, 7, 11, 13, 17, 19},
        "norm": {2, 3, 5, 7, 11, 17, 23, 31, 41, 47, 71, 73, 79, 103, 127},
    }, "exceptional prime lists")
    check({q for key in classes for q in key} == set(TARGET), "unexpected prime support")
    check(all((q,) in classes for q in TARGET), "missing singleton square class")
    exceptions = set().union(*bad.values())
    check({q for q in exceptions if q % 8 == 1} == {17, 41, 73}, "unexpected bad prime")
    print("representatives:", dict(stats))
    print("norm classes:", dict(sorted(classes.items())))
    for stage, primes in bad.items():
        print(f"{stage} primes:", sorted(primes))


LINES = {
    7:    ("0031453",  1, 2),
    17:   ("0334154",  5, 2),
    23:   ("0341354",  3, 4),
    31:   ("0013454",  1, 4),
    41:   ("0130445",  4, 7),
    47:   ("0103544", -2, 7),
    71:   ("0134255", -1, 6),
    73:   ("0130544", -4, 9),
    79:   ("0134453",  7, 8),
    103:  ("0135443",  5, 8),
    127:  ("0134350", -1, 8),
}


def line_witnesses():
    """All eleven use the same extra equality: site 0, input rows 0 and 1."""
    check(tuple(LINES) == TARGET, "missing line witness")
    for q, (indices, a, b) in LINES.items():
        perms = tuple(PERMS[int(i)] for i in indices)
        check(perms[0] == (0, 1, 2), "first permutation must be the identity")
        basis, minor = base_kernel(perms)
        check(len(basis) == 2, "wrong dimension before the extra equality")
        h, i = (v[0] - v[4] for v in basis)
        g = gcd(h, i)
        line = [[(i // g) * x - (h // g) * y for x, y in zip(*basis)]]
        x, y = defect(line, 1)[0][0], defect(line, 2)[0][0]
        check(x * b == y * a and abs(a*a - 2*b*b) in (q, 2*q), "wrong line direction")
        scale = gcd(x, y)
        check(x % a == 0 and x // a * b == y, "nonintegral line scale")
        print(f"line {q}: {indices} ({a}, {b}) m0={minor} g={g} c0={x // a}")
        check(scale and all(r % 8 != 1 for r in factors(minor * g * scale)),
              "line witness may fail on reduction")
        if q % 8 == 1:
            theta = next(t for t in range(q) if t*t % q == 2)
            pairs = [(perm, perm) for perm in perms]
            pairs[0] = (perms[0], (1, 0, 2))
            result = analyze(tuple(pairs), q, theta)
            u, v = result.signatures
            check(result.dim == 5 and {u[0], v[0]} == {0, 1}, "expected a rank drop")
            print(f"k=3, p={q}, theta={theta}, dim=5, M(+, -)={result.moments(q)}")


FOUR = {
    89:  ("0123", "0231", "3201", "1320", "1032", "3210", "2301"),
    97:  ("0123", "1230", "1302", "3120", "3012", "0312", "2130"),
    113: ("0123", "2310", "3102", "0231", "1203", "2031", "0321"),
}


def four_witnesses():
    for p, strings in FOUR.items():
        perms = tuple(tuple(map(int, s)) for s in strings)
        basis, minor = base_kernel(perms)
        check(len(basis) == 3, "unexpected dimension in four-copy witness")
        check(all(q % 8 != 1 for q in factors(minor)), "bad pivot in four-copy witness")
        rank, norm = principal_norm(defect(basis, 1), defect(basis, 2))
        f = factors(norm)
        odd = {q for q in f if q != 2 and f[q] % 2}
        expected = {89: {79, 89}, 97: {7, 97}, 113: {7, 113, 127}}
        check(rank == 3 and f[p] == 1 and odd == expected[p],
              "unexpected four-copy norm")
        print(f"k=4, p={p}, pivot={minor}, norm powers={dict(sorted(f.items()))}")
        theta = next(t for t in range(p) if t*t % p == 2)
        result = analyze(tuple((q, q) for q in perms), p, theta)
        u, v = result.signatures
        check(u[0] != v[0], "expected a rank drop")
        print(f"  theta={theta}, dim={result.dim}, M(+, -)={result.moments(p)}")

    for p, q in ((89, 7), (97, 7), (113, 17)):
        check(character(q, p) == -1, "expected complex separation in three copies")


def equal_heights():
    p, theta = 12497, 2006
    check(factors(p) == {p: 1} and p % 8 == 1 and theta**2 % p == 2, "field check")
    check(max(shortest_negative_norm(p)) == 7 and character(73, p) == -1,
          "expected H=7 and nonresidue 73")
    pairs = [(PERMS[int(i)], PERMS[int(i)]) for i in LINES[73][0]]
    pairs[0] = (PERMS[0], (1, 0, 2))
    result = analyze(tuple(pairs), p, theta)
    u, v = result.signatures
    check(u[0] == v[0] == 1 and u[1] != v[1], "expected opposite signs")
    print(f"k=3, p={p}, H=7, dim={result.dim}, M(+, -)={result.moments(p)}")

    p, theta = 327881, 151392
    check(factors(p) == {p: 1} and p % 8 == 1 and theta**2 % p == 2, "field check")
    check(all(character(q, p) == 1 for q in TARGET), "three copies already distinguish")
    check(max(shortest_negative_norm(p)) == 7, "expected H=7")
    perms = (tuple(map(int, s)) for s in FOUR[97])
    result = analyze(tuple((q, q) for q in perms), p, theta)
    u, v = result.signatures
    check(u[0] == v[0] == 3 and u[1] != v[1], "expected opposite signs")
    print(f"k=4, p={p}, H=7, dim={result.dim}, M(+, -)={result.moments(p)}")


def boundary_examples():
    """Check both matching ranks from the original, unreduced permutations."""
    cases = (
        (2637017, 687030,
         "0123 0231 1302 1023 3210 2301 0132",
         "1023 0231 1302 1023 3210 2301 0132", 6, ((2, 1), (1, -1))),
        (1163257, 838721,
         "01234 14320 13402 21403 04321 13240 20413",
         "01234 14320 43102 21403 40321 13240 40213", 5, ((0, 1), (1, -1))),
    )
    for p, theta, first, second, dim, signatures in cases:
        check(factors(p) == {p: 1} and p % 8 == 1 and theta**2 % p == 2, "bad field")
        pairs = [(tuple(map(int, a)), tuple(map(int, b)))
                 for a, b in zip(first.split(), second.split())]
        result = analyze(pairs, p, theta)
        check(result.dim == dim and result.signatures == signatures, "boundary witness")
        print(f"k={result.k}, p={p}, dim={dim}, M(+, -)={result.moments(p)}")
    check(character(31, 1163257) == -1, "three-copy sign at first omitted prime")
    check(5891433**2 - 2 * 3725260**2 == 2637017**2, "square-norm witness")


if __name__ == "__main__":
    classify()
    line_witnesses()
    four_witnesses()
    equal_heights()
    boundary_examples()
