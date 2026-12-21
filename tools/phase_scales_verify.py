"""Verify the exact fourth-order classification in Three scales.

python3 tools/phase_scales_verify.py verify build/dets.txt --output build/four --jobs 3
python3 tools/phase_scales_verify.py example 327881 --output build/four

The verification command uses python-flint for exact integer linear algebra.
The first stage reads the sorted primitive ratios from phase_scales_four.cpp.
The second stage reconstructs selected witnesses from their row permutations
and verifies the two integer coefficients of a bordered determinant.
"""

import argparse
from collections import Counter
from hashlib import sha256
from multiprocessing import Pool
from functools import lru_cache
from itertools import permutations, combinations
from math import factorial, gcd, prod
from pathlib import Path

from flint import fmpz, fmpz_mat

from phase_scales_wiring import Builder, analyze, character

RATIO_DIGEST = "5b64a0172c28ffa8718f593ebdd5ec752b6d575178460514acb0a19b0eaba183"
OUTPUT_DIGESTS = {
    "units": "a9cd152cb5fa029c9827f74de020499088316a27b2265bf86fe45790b1eeeb80",
    "pairs": "729d501b4d2994ab0fefaf3b0bd7b259b4c2927b4c36d243b3d6fe7361234e0b",
    "candidates": "b8160c36fd41ec331be484b936462c3c481d3c8653f406a45c1bb37f62037203",
}


def digest(path):
    with path.open("rb") as file:
        h = sha256()
        for block in iter(lambda: file.read(1 << 20), b""):
            h.update(block)
        return h.hexdigest()


def factor(n):
    result = [(int(p), int(e)) for p, e in fmpz(n).factor()]
    check(prod(p**e for p, e in result) == n, "Incorrect product")
    check(all(e > 0 and fmpz(p).is_prime() for p, e in result), "Nonprime factor")
    check(len({p for p, e in result}) == len(result), "Repeated prime")
    return result


PERMS = tuple(permutations(range(4)))
PAIRS = tuple(combinations(range(4), 2))
FORMS = (
    (-1, 2, -1, -2),
    (2, -1, -2, -1),
    (3, 3, 1, 1),
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
)
COEFFS = ((-1, 8, 1, 8), (8, -1, 8, 1))
MASK = (1 << 36) - 1


def check(value, message):
    if not value:
        raise ValueError(message)


def extra_equation(site, i, j):
    return [c * ((k == i) - (k == j)) for c in FORMS[site] for k in range(3)]


EXTRA = [extra_equation(site, i, j) for site in range(7) for i, j in PAIRS]


def first_permutations(n):
    """The top 28 bits encode the six site permutations in base 24."""
    entries = []
    for _ in range(6):
        n, i = divmod(n, 24)
        entries.append(PERMS[i])
    check(n == 0, "Unused routing bits")
    return (PERMS[0], *reversed(entries))


def constraints(perms):
    return [
        [
            c * ((perms[3 + b][i] == k) - (perms[j][i] == k))
            for b, c in enumerate(FORMS[j])
            for k in range(3)
        ]
        for j in range(3)
        for i in range(3)
    ]


def linear_labels(data, perms):
    return fmpz_mat(
        [
            [c * int(perms[b][i] == k) for b, c in enumerate(data) for k in range(3)]
            for i in range(4)
        ]
    )


def gram(x):
    return x.transpose() * x


FIXED = [gram(linear_labels(data, [PERMS[0]] * 4)) for data in COEFFS]


@lru_cache(16)
def first_data(n):
    perms = first_permutations(n)
    rows = constraints(perms)
    chart = [a - gram(linear_labels(data, perms[3:])) for a, data in zip(FIXED, COEFFS)]
    return rows, chart


def additional(code):
    # Six slots of six bits. Tags start at one, zero ends the list.
    bits = code & MASK
    while bits:
        bits, tag = divmod(bits, 64)
        check(1 <= tag <= 42, "Invalid equality index")
        yield tag - 1


def selected(code):
    rows, chart = first_data(code >> 36)
    rows = list(rows)
    rows.extend(EXTRA[i] for i in additional(code))
    return rows, chart


def independent(rows):
    # A row basis over the rationals. If the resulting bordered
    # determinant is a unit at one reduction, this step is valid there.
    m = fmpz_mat(rows)
    if len(rows) <= 11 and m.rank() == len(rows):
        return rows
    echelon, _, rank = m.transpose().rref()
    idx = [next(i for i in range(len(rows)) if echelon[j, i]) for j in range(rank)]
    return [rows[i] for i in idx]


def interpolation(d):
    # d! times evaluation at sqrt(2) from the values at 0,...,d.
    for i in range(d + 1):
        a, b = 1, 0
        denom = 1
        for j in range(d + 1):
            if j != i:
                a, b = 2 * b - j * a, a - j * b
                denom *= i - j
        scale = factorial(d) // denom
        yield a * scale, b * scale


COEFFICIENTS = [tuple(interpolation(d)) for d in range(8)]


def bordered(code):
    # The degree is at most d. Only the unconstrained d-dimensional
    # part contributes a variable determinant after a change of basis.
    rows, (a, b) = selected(code)
    rows = independent(rows)
    r = len(rows)
    d = 12 - r
    check(1 <= d <= 7, "Wrong kernel dimension")
    first = [u + list(v) for u, v in zip(a.tolist(), zip(*rows))]
    first.extend(row + [0] * r for row in rows)
    base = fmpz_mat(first)
    shift = fmpz_mat([row + [0] * r for row in b.tolist()] + [[0] * (12 + r)] * r)
    x, y = 0, 0
    for i, (real, other) in enumerate(COEFFICIENTS[d]):
        det = int(base.det())
        x += real * det
        y += other * det
        if i < d:
            base += shift
    scale = factorial(d)
    check(x % scale == y % scale == 0, "Nonintegral interpolation")
    return x // scale, y // scale, d


def choose(source, dest):
    """Reduce the parity vectors and retain one witness per pivot.

    A norm prime can occur only with even valuation. Retain extra
    witnesses when needed for the absolute classification.
    """
    check(digest(source) == RATIO_DIGEST, "Unexpected input. Generate the full sorted file.")
    basis = {}
    primes = set()
    seen = set()
    coords = set()
    palette = set()
    witnesses = []
    previous = None
    for idx, line in enumerate(source.open(), start=1):
        a, b, code = map(int, line.split())
        check(a > 0 and b and gcd(a, b) == 1, "Unnormalized ratio")
        check(not previous or previous < (a, b), "Unsorted or duplicate pair")
        previous = a, b
        norm = abs(a * a - 2 * b * b)
        if norm in seen:
            continue
        seen.add(norm)
        vector = set()
        support = set()
        for q, e in factor(norm):
            if q == 2:
                continue
            check(q % 8 in (1, 7), "Unexpected prime in a primitive norm")
            support.add(q)
            if e % 2:
                vector.add(q)
        coords.update(vector)
        primes.update(support)
        keep = False
        # All tails consist of primes below the pivot.
        while vector:
            pivot = max(vector)
            vector.remove(pivot)
            if pivot not in basis:
                basis[pivot] = tuple(sorted(vector))
                keep = True
                break
            vector.symmetric_difference_update(basis[pivot])
        if keep or any(q % 8 == 1 and q not in palette for q in support):
            palette.update(support)
            witnesses.append((code, a, b, *sorted(q for q in support if q % 8 == 1)))
    print("ratios", idx, "norms", len(seen), "odd primes", len(primes), "max norm", max(seen))
    print("support", len(coords), "rank", len(basis), "candidates", sum(q % 8 == 1 for q in primes))
    print("max candidate", max(q for q in primes if q % 8 == 1), "witnesses", len(witnesses))
    check((idx, len(seen), len(primes)) == (3614307, 2491628, 845178), "Norm counts")
    check((len(coords), len(basis), len(witnesses)) == (845038, 844847, 844918), "Basis counts")
    extras = sorted(q for q in primes - coords if q % 8 == 1)
    check(len(extras) == 70 and min(extras) == 2637017, "Unexpected even valuations")
    small = (7, 17, 23, 31, 41, 47)
    check(all(any(character(q, p) == -1 for q in small) for p in extras), "Missing three-copy sign")
    print("Allowed primes outside the odd support", len(extras))
    # Eliminate upwards to express each pivot in the nonpivot variables.
    links = {}
    for p, row in sorted(basis.items()):
        normal = set()
        for q in row:
            if q not in basis:
                normal.symmetric_difference_update((q,))
            elif q in links:
                normal.symmetric_difference_update(links[q])
        if normal:
            links[p] = tuple(sorted(normal))
    print("links", len(links), "weights", Counter(map(len, links.values())))
    check(all(len(v) == 1 for v in links.values()), "Mixed linkage")
    check(len(set(links.values())) == len(links) == len(coords) - len(basis), "Links not disjoint")
    check(len(links) == 191, "Number of pairs")
    for name, values in [
        ("pairs", sorted((p, *tail) for p, tail in links.items())),
        ("units", sorted((p,) for p in basis if p not in links)),
        ("candidates", sorted((p,) for p in primes if p % 8 == 1)),
        ("witnesses", sorted(witnesses)),
    ]:
        with (dest / (name + ".txt")).open("w", newline="\n") as f:
            for v in values:
                print(*v, file=f)
        if name in OUTPUT_DIGESTS:
            check(digest(dest / (name + ".txt")) == OUTPUT_DIGESTS[name], name + " checksum")


def inspect(line):
    code, a, b, *primes = map(int, line.split())
    x, y, d = bordered(code)
    check(x and x * b == y * a, "Wrong primitive ratio for " + str(code))
    h = gcd(x, y)
    check(all((a * a - 2 * b * b) % p == 0 for p in primes), "Bad norm divisor")
    factors = tuple(q for q, _ in factor(h))
    hits = [p for p in primes if h % p]
    return d, factors, hits


def verify(dest, jobs):
    expected = set(map(int, (dest / "candidates.txt").read_text().split()))
    hits = set()
    content = set()
    histogram = Counter()
    with (dest / "witnesses.txt").open() as file, Pool(jobs) as pool:
        for d, primes, realized in pool.imap_unordered(inspect, file, chunksize=1200):
            histogram[d] += 1
            content.update(primes)
            hits.update(realized)
    check(histogram == {1: 611686, 2: 231485, 3: 1747}, "Dimensions of the selected witnesses")
    check(len(expected) == 432301 and expected == hits, "Missing absolute witness")
    check(all(q % 8 != 1 or q in hits for q in content), "Uncovered content divisor")
    first = next(q for q in range(17, 2000000, 8) if q not in hits and fmpz(q).is_prime())
    check(first == 1163257 and max(hits) == 976689463675326241, "Unexpected range")
    print("witness dimensions", sorted(histogram.items()), "max content prime", max(content))
    print("verified", len(hits), "allowed primes, first omitted", first)


def routing(code):
    builder = Builder()
    builder.append(4)
    builder.first = [list(pi) for pi in first_permutations(code >> 36)]
    for tag in additional(code):
        site, pair = divmod(tag, 6)
        builder.identify(site, *PAIRS[pair])
    return builder.finish()


def example(dest, p):
    """Print an absolute witness when available, otherwise a signed one."""
    check(p % 8 == 1 and fmpz(p).is_prime(), "Use a prime congruent to one modulo eight")
    for name, expected in OUTPUT_DIGESTS.items():
        check(digest(dest / (name + ".txt")) == expected, "Regenerate the verified tables")
    small = (7, 17, 23, 31, 41, 47, 71, 73, 79, 103, 127)
    three = any(character(q, p) != 1 for q in small)
    absolute = p in set(map(int, (dest / "candidates.txt").read_text().split()))
    print("p =", p)
    print("absolute order", 3 if p in (17, 41, 73) else 4 if absolute else ">4")
    with (dest / "witnesses.txt").open() as f:
        for line in f:
            code, a, b, *primes = map(int, line.split())
            if absolute:
                if p not in primes:
                    continue
                x, y, _ = bordered(code)
                if x % p == y % p == 0:
                    continue
            elif character(a * a - 2 * b * b, p) != -1:
                continue
            pairs = routing(code)
            theta = int(fmpz(2).sqrtmod(p))
            result = analyze(pairs, p, theta)
            u, v = result.signatures
            check(u != v and (u[0] != v[0]) == absolute, "Failed direct verification")
            print("complex order", 3 if three else 4)
            print("Four-copy witness for", "magnitude" if absolute else "sign")
            for row in zip(*pairs):
                print(" ".join("".join(map(str, s)) for s in row))
            print("theta", theta, "dim", result.dim, "moments", result.moments(p))
            return
    check(not absolute and not three, "Missing witness")
    print("complex order >4")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    verify_cmd = commands.add_parser("verify")
    verify_cmd.add_argument("input", type=Path)
    verify_cmd.add_argument("--jobs", type=int, default=1)
    example_cmd = commands.add_parser("example")
    example_cmd.add_argument("prime", type=int)
    for command in (verify_cmd, example_cmd):
        command.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    dest = args.output
    if args.mode == "verify":
        check(args.jobs > 0, "Use a positive number of jobs")
        dest.mkdir(parents=True, exist_ok=True)
        choose(args.input, dest)
        verify(dest, args.jobs)
    else:
        example(dest, args.prime)


if __name__ == "__main__":
    main()
