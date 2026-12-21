#!/usr/bin/env python3
"""Exact permutation certificates for the seven cubic evaluation sites.

Run with Python 3.9+ and only its standard library.  The default checks p=17.
Each pair of permutations maps output row indices to input row indices.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from math import isqrt

POINTS = ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (1, -2), (-2, 1))
FORMS = tuple((s**3, s**2 * t, s * t**2, t**3) for s, t in POINTS)
ANCHOR = 2                          # The site [1:1].
S_SITES = (2, 0, 3, 4, 5, 6)      # Omit [0:1], i.e., multiply by S.
T_SITES = (2, 1, 4, 3, 6, 5)      # Swap S and T, omit [1:0].


def check(condition, message):
    if not condition:
        raise ValueError(message)


def character(x, p):
    y = pow(x, (p - 1) // 2, p)
    return -1 if y == p - 1 else y


# Construction.  Only the output of finish() enters the matching system.
class Builder:
    def __init__(self):
        self.first = [[] for _ in POINTS]
        self.groups = [[] for _ in POINTS]

    def append(self, count=1):
        """Add identity rows, returning the index of the first new row."""
        start = len(self.first[0])
        for column in self.first + self.groups:
            column.extend(range(start, start + count))
        return start

    def identify(self, site, i, j):
        """Require the two input rows to agree at this site."""
        group = self.groups[site]
        src, dst = group[i], group[j]
        self.groups[site] = [dst if label == src else label for label in group]

    def probe(self, sites, reverse=False):
        """Add a six-site Latin matching with one collapsed cubic site."""
        start = self.append(3)
        for h, site in enumerate(sites):
            if h < 3:
                perm = [(i + h) % 3 for i in range(3)]
            else:
                perm = [(h - i) % 3 for i in range(3)]
            if reverse:
                perm = [perm.index(i) for i in range(3)]
            self.first[site][start:] = [start + j for j in perm]
        omitted, = set(range(7)).difference(sites)
        self.identify(omitted, start, start + 1)
        self.identify(omitted, start, start + 2)
        return start

    def add(self, origin, left, right, anchor=ANCHOR):
        """Return a row with value left + right - origin at the chosen anchor."""
        u = self.append(3)
        v, w = u + 1, u + 2
        sites = [j for j in range(7) if j != anchor]
        for site in sites[:2]:
            self.identify(site, v, origin)
            self.identify(site, w, u)
        for site in sites[2:4]:
            self.identify(site, u, origin)
            self.identify(site, w, v)
        self.identify(anchor, u, left)
        self.identify(anchor, v, right)
        return w

    def finish(self):
        """Encode each final equality class by a single relative cycle."""
        pairs = []
        for first, groups in zip(self.first, self.groups):
            classes = {}
            for row, label in enumerate(groups):
                classes.setdefault(label, []).append(row)
            cycle = list(range(len(first)))
            for indices in classes.values():
                for a, b in zip(indices, indices[1:] + indices[:1]):
                    cycle[a] = b
            pairs.append((tuple(first), tuple(cycle[i] for i in first)))
        return tuple(pairs)


def four_blocks(a, b):
    builder = Builder()
    origin = builder.append()
    unit = builder.append()
    multiples = {0: origin, 1: unit}

    def multiple(n):
        if n not in multiples:
            left = multiple(n // 2)
            doubled = 2 * (n // 2)
            if doubled not in multiples:
                multiples[doubled] = builder.add(origin, left, left)
            if n % 2:
                multiples[n] = builder.add(origin, multiples[doubled], unit)
        return multiples[n]

    for sites, m in ((S_SITES, a), (T_SITES, b)):
        for reverse, scale in ((False, m + 1), (True, m - 1)):
            target = multiple(abs(scale))
            start = builder.probe(sites, reverse)
            builder.identify(ANCHOR, start, origin)
            builder.identify(ANCHOR, start + 1, target)
    return builder.finish()


# Verification.  Reconstruct all 14k equations on 8k coordinates from scratch.
def matching_system(wiring):
    check(len(wiring) == 7, "expected seven pairs")
    k = len(wiring[0][0])
    rows = []
    for form, pair in zip(FORMS, wiring):
        check(len(pair) == 2, "expected a pair")
        for perm in pair:
            check(sorted(perm) == list(range(k)), "invalid permutation")
            for y, x in enumerate(perm):
                row = {}
                for col, value in enumerate(form):
                    if value:
                        row[4 * x + col] = value
                        row[4 * (k + y) + col] = -value
                rows.append(row)
    return k, rows


def echelon(rows, p):
    """Sparse elimination. The second result is det for a full-rank square."""
    pivots = {}
    det = 1
    for row in rows:
        x = {j: v % p for j, v in row.items() if v % p}
        while x:
            j = min(x)
            c = x[j]
            if j not in pivots:
                if sum(i > j for i in pivots) % 2:
                    det = -det
                det = det * c % p
                inv = pow(c, -1, p)
                pivots[j] = {i: v * inv % p for i, v in x.items()}
                break
            for i, v in pivots[j].items():
                value = (x.get(i, 0) - c * v) % p
                if value:
                    x[i] = value
                else:
                    x.pop(i, None)
    return pivots, det


def nullspace(rows, n, p):
    pivots, _ = echelon(rows, p)
    order = sorted(pivots, reverse=True)
    basis = []
    for free in range(n):
        if free in pivots:
            continue
        v = [0] * n
        v[free] = 1
        for j in order:
            v[j] = -sum(v[i] * c for i, c in pivots[j].items()) % p
        check(all(sum(v[i] * c for i, c in row.items()) % p == 0 for row in rows),
              "incorrect nullspace vector")
        basis.append(v)
    return basis


def augmented_signature(rows, k, z, p):
    """Take a principal minor on independent columns of the full bordered matrix."""
    n = 8 * k
    matrix = [{} for _ in range(n)] + [row.copy() for row in rows]
    for i in range(2 * k):
        sign = 1 if i < k else -1
        matrix[4 * i + 1][4 * i + 1] = sign
        matrix[4 * i + 2][4 * i + 2] = sign * z
    for r, row in enumerate(rows, n):
        for j, c in row.items():
            matrix[j][r] = c
    cols, _ = echelon(matrix, p)
    minor = [{j: c for j, c in matrix[i].items() if j in cols} for i in sorted(cols)]
    reduced, det = echelon(minor, p)
    check(len(reduced) == len(cols), "singular principal minor")
    return len(cols), character(det, p)


def restricted_signature(form, p):
    """Diagonalize by congruence, independently of the principal-minor check."""
    a = [row[:] for row in form]
    rank, det = 0, 1
    while a:
        n = len(a)
        i = next((j for j in range(n) if a[j][j]), None)
        if i is None:
            pair = next(((j, h) for j in range(n) for h in range(j) if a[j][h]), None)
            if pair is None:
                break
            i, h = pair
            # The vector e_i + e_h now has nonzero norm.
            a[i] = [(u + v) % p for u, v in zip(a[i], a[h])]
            for row in a:
                row[i] = (row[i] + row[h]) % p
        d = a[i][i]
        rank += 1
        det = det * d % p
        inv = pow(d, -1, p)
        rest = [j for j in range(n) if j != i]
        a = [[(a[j][h] - a[j][i] * inv * a[i][h]) % p for h in rest] for j in rest]
    return rank, character(det, p)


def defects(basis, k, p):
    """The three symmetric matrices for x1^2, 2 x1 x2, x2^2."""
    def entry(v, w, i, j):
        return sum((v[t+i] * w[t+j] - v[t+i+4*k] * w[t+j+4*k])
                   for t in range(0, 4 * k, 4)) % p

    a = [[entry(v, w, 1, 1) for w in basis] for v in basis]
    b = [[(entry(v, w, 1, 2) + entry(v, w, 2, 1)) % p for w in basis] for v in basis]
    c = [[entry(v, w, 2, 2) for w in basis] for v in basis]
    return a, b, c


@dataclass
class Result:
    k: int
    basis: list
    defects: tuple
    signatures: tuple

    @property
    def dim(self):
        return len(self.basis)

    def moments(self, p):
        values = []
        for rank, sign in self.signatures:
            exponent = 2 * (self.dim - 4 * self.k) - rank
            power = str(exponent // 2) if exponent % 2 == 0 else f"{exponent}/2"
            values.append(f"{'+' if sign == 1 else '-'}{p}^({power})")
        return "  ".join(values)


def analyze(wiring, p, theta):
    k, rows = matching_system(wiring)
    basis = nullspace(rows, 8 * k, p)
    a, b, c = defects(basis, k, p)
    signatures = []
    m = 8 * k - len(basis)
    for z in (theta, -theta):
        restricted = [[(x + z * y) % p for x, y in zip(r, s)] for r, s in zip(a, c)]
        rank, sign = restricted_signature(restricted, p)
        expected = rank + 2 * m, sign * character((-1)**m, p)
        check(augmented_signature(rows, k, z, p) == expected, "bordered form mismatch")
        signatures.append((rank, sign))
    return Result(k, basis, (a, b, c), tuple(signatures))

def rank_one(result, site, p):
    """Check all three defects as matrices relative to row 1 minus row 0."""
    form = FORMS[site]
    h = [sum(c * (v[j+4] - v[j]) for j, c in enumerate(form)) % p for v in result.basis]
    check(any(h), "the anchor difference never varies")
    j = next(i for i, x in enumerate(h) if x)
    factors = []
    for matrix in result.defects:
        factor = matrix[j][j] * pow(h[j], -2, p) % p
        check(matrix == [[factor * x * y % p for y in h] for x in h],
              "defect does not factor through the prescribed anchor")
        factors.append(factor)
    return tuple(factors)


def single_probe(sites, reverse=False):
    builder = Builder()
    builder.probe(sites, reverse)
    return builder.finish()


def probe_checks(p, theta):
    for j, (s, t) in enumerate(POINTS):
        sites = tuple(i for i in range(7) if i != j)
        result = analyze(single_probe(sites), p, theta)
        check(result.dim == 5, "unexpected single probe dimension")
        direction = (t**2, -s * t, s**2)
        coefficients = rank_one(result, sites[0], p)
        i = next(i for i, x in enumerate(direction) if x)
        scale = coefficients[i] * pow(direction[i], -1, p) % p
        check(scale and coefficients == tuple(scale * x % p for x in direction),
              "incorrect direction")

    c = rank_one(analyze(single_probe(S_SITES), p, theta), ANCHOR, p)[0]
    check((3 * c + 5) % p == 0, "wrong normalization on S")
    for sites, expected in ((S_SITES, (c, 0, 0)), (T_SITES, (0, 0, c))):
        for reverse in (False, True):
            result = analyze(single_probe(sites, reverse), p, theta)
            check(result.dim == 5, "unexpected probe dimension")
            sign = -1 if reverse else 1
            check(rank_one(result, ANCHOR, p) == tuple(sign * x % p for x in expected),
                  "wrong sign or anchor scaling")
    return c


def four_check(wiring, a, b, c, p, theta):
    result = analyze(wiring, p, theta)
    check(rank_one(result, ANCHOR, p) == (4*c*a % p, 0, 4*c*b % p),
          "four-block defect identity failed")
    additions, rem = divmod(result.k - 14, 3)
    check(rem == 0 and result.dim == 20 + 2 * additions, "wrong fiber dimension")
    return result


def shortest_negative_norm(p):
    """Find a nonnegative pair realizing H_p. Signs do not affect the norm."""
    for h in range(1, isqrt(p) + 1):
        for i in range(h + 1):
            for a, b in ((i, h), (h, i)):
                if character(a*a - 2*b*b, p) == -1:
                    return a, b
    raise ValueError("no non-residue norm")


def short_zero(p, theta):
    """Get a small signed pair with a + theta b = 0, a - theta b != 0."""
    def centered(x):
        return (x + p//2) % p - p//2

    pairs = ((centered(-theta * b), b) for b in range(1, isqrt(p) + 1))
    return min(pairs, key=lambda pair: max(map(abs, pair)))


def low_absolute_17():
    perms = ((0, 1, 2), (2, 0, 1), (0, 2, 1), (1, 2, 0),
             (2, 1, 0), (1, 0, 2), (1, 0, 2))
    return tuple((perm, perm) for perm in perms)

def display(label, result, p):
    print(f"{label}: k={result.k}, dim={result.dim}, "
          f"(rank,chi)={result.signatures}, M(+, -)={result.moments(p)}")


def examples(p, theta):
    c = probe_checks(p, theta)
    a, b = shortest_negative_norm(p)
    print(f"p={p}, theta={theta}, H={max(a,b)}, c={c}; all seven probes checked")
    for name, (a, b) in (("sign", (a, b)), ("absolute", short_zero(p, theta))):
        wiring = four_blocks(a, b)
        result = four_check(wiring, a, b, c, p, theta)
        plus, minus = result.signatures
        if name == "sign":
            check(plus[0] == minus[0] == 1 and plus[1] == -minus[1], "sign example")
        else:
            check((plus[0], minus[0]) == (0, 1), "absolute example")
        display(f"four blocks {name} ({a}, {b})", result, p)

    # Omitting [1:2] gives norm 14 up to a square.
    result = analyze(single_probe((2, 0, 1, 4, 5, 6)), p, theta)
    plus, minus = result.signatures
    check(plus[0] == minus[0] == 1 and plus[1] * minus[1] == character(7, p),
          "three-copy character identity")
    display("omit [1:2]", result, p)
    if p == 17:
        result = analyze(low_absolute_17(), p, theta)
        check(result.dim == 6 and sorted(result.signatures) == [(1, 1), (2, 1)],
              "three-copy absolute example")
        display("direct absolute", result, p)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--field", type=int, nargs=2, default=(17, 6), metavar=("P", "THETA"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", choices=("sign", "absolute", "direct"),
                      help="write just the 14 permutation lines to stdout")
    mode.add_argument("--verify", metavar="FILE",
                      help="read 14 lines, each a zero-based permutation separated by spaces")
    args = parser.parse_args()
    p, theta = args.field
    check(p > 2 and p % 8 == 1 and all(p % d for d in range(2, isqrt(p) + 1)),
          "expected a prime congruent to 1 mod 8")
    check((theta**2 - 2) % p == 0, "expected a square root of 2")
    if args.verify:
        with open(args.verify, encoding="utf-8-sig") as source:
            lines = [tuple(map(int, line.split())) for line in source if line.strip()]
        check(len(lines) == 14, "expected exactly 14 lines")
        wiring = tuple(zip(lines[::2], lines[1::2]))
        display(args.verify, analyze(wiring, p, theta), p)
    elif args.emit:
        if args.emit == "direct":
            check(p == 17, "the direct absolute example is for p=17")
            wiring = low_absolute_17()
        elif args.emit == "sign":
            wiring = four_blocks(*shortest_negative_norm(p))
        else:
            wiring = four_blocks(*short_zero(p, theta))
        for pair in wiring:
            for perm in pair:
                print(*perm)
    else:
        examples(p, theta)


if __name__ == "__main__":
    main()
