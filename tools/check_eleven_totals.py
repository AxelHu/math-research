#!/usr/bin/env python3
"""Preprint 188. Check the rank totals, fixed-point trace, and Hilbert series.

With no argument, use the recorded counts. A log from check_eleven_rank
can instead be checked against the table. The row elimination is in C++.
"""

import argparse
from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path

# One row per orbit. The entries are the representative, the number of
# initial independent rows, and the number of pivots after projection.
RECORDED = (
    (0, 430896, 1906),
    (1, 431806, 1874),
    (2, 432672, 1721),
    (3, 433289, 1444),
    (4, 433400, 1185),
    (5, 433024, 1053),
    (6, 432169, 1056),
    (7, 431215, 1203),
    (8, 430383, 1408),
    (9, 430079, 1566),
    (10, 430257, 1786),
    (11, 431102, 1910),
    (12, 432225, 1903),
    (13, 433319, 1741),
    (14, 434071, 1451),
    (15, 434146, 1205),
    (16, 433630, 1078),
    (17, 432575, 1074),
    (18, 431373, 1218),
    (20, 430033, 1637),
    (21, 430406, 1853),
    (22, 431460, 1989),
    (23, 432850, 1905),
    (24, 434071, 1701),
    (25, 434744, 1436),
    (26, 434627, 1220),
    (27, 433897, 1071),
    (30, 430210, 1439),
    (31, 430022, 1695),
    (32, 430598, 1919),
    (33, 431881, 1993),
    (34, 433351, 1898),
    (35, 434503, 1689),
    (36, 434970, 1451),
    (40, 430830, 1222),
    (41, 430031, 1448),
    (42, 430030, 1726),
    (43, 430797, 1925),
    (44, 432159, 1980),
    (45, 433544, 1881),
    (50, 431612, 1068),
    (51, 430496, 1213),
    (52, 429898, 1456),
    (53, 430067, 1729),
    (54, 430882, 1928),
    (60, 432397, 1024),
    (61, 431214, 1029),
    (62, 430283, 1215),
    (63, 429829, 1476),
    (70, 432779, 1165),
    (71, 432037, 979),
    (72, 431042, 1030),
    (80, 432797, 1445),
    (81, 432526, 1172),
    (90, 432423, 1716),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_quadrics():
    sections = [(a, b) for a in range(10) for b in range(10 - a) if b < 9]
    sections.append((10, -1))
    labels = [(a + 11 * b) % 99 for a, b in sections]
    require(len(set(labels)) == 55, "the degree-nine section labels must be distinct")

    # Compute over the integers, with the signs of the two substitutions.
    rows = defaultdict(dict)
    for i, j in combinations_with_replacement(range(55), 2):
        a = sections[i][0] + sections[j][0]
        b = 2 + sections[i][1] + sections[j][1]
        value = 1 if i == j else 2
        if a < 11:
            rows[a, b][i, j] = value
        else:
            rows[a - 11, b + 1][i, j] = -value
            rows[a - 11, b + 10][i, j] = -value
    require(len(rows) == 154, "coefficient count")
    require(rows[10, 1] == {(0, 54): 2}, "the singleton uv")
    pivots = {}
    divided = []
    for key, row in sorted(rows.items()):
        squares = [pair for pair in row if pair[0] == pair[1]]
        require(len(squares) <= 1, f"two squares in coefficient {key}")
        if squares:
            pair = squares[0]
            sign = row[pair]
            require(abs(sign) == 1, "square pivot")
            if pair not in pivots:
                pivots[pair] = {ij: sign * x for ij, x in row.items()}
                continue
            for ij, x in pivots[pair].items():
                row[ij] = row.get(ij, 0) - sign * x
        require(all(x % 2 == 0 for x in row.values()), "division by two")
        pairs = [ij for ij, x in row.items() if (x // 2) % 2]
        weights = {(labels[i] + labels[j]) % 99 for i, j in pairs}
        require(len(weights) == 1, f"inhomogeneous or empty row {key}")
        divided.append(pairs)
    require(len(pivots) == 55 and len(divided) == 99, "quadratic row totals")
    return labels


def squarefree_widths(labels):
    count = [[0] * 99 for _ in range(7)]
    count[0][0] = 1
    for weight in labels:
        for degree in range(6, 0, -1):
            for w, value in enumerate(count[degree - 1]):
                count[degree][(w + weight) % 99] += value
    require(sum(count[6]) == comb(55, 6), "squarefree width")
    return count[6]


def parse_log(path):
    records = {}
    degrees = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("degree "):
            fields = line.split()
            require(fields[2::2] == ["columns", "inherited", "new"], line)
            d, width, base, extra = map(int, fields[1::2])
            require(d not in degrees, f"duplicate degree {d}")
            degrees[d] = (width, base, extra)
        if line.startswith("certificate "):
            w, partner, base, extra, total, gap = map(int, line.split()[1:])
            require(w not in records and w <= partner == (-10 * w) % 99, line)
            require(base + extra == total and gap >= 0, line)
            records[w] = (base, extra)
    require(degrees == {
        2: (1485, 0, 99),
        3: (26235, 4919, 185),
        4: (341055, 123126, 1339),
        5: (3478761, 1903767, 8484),
    }, "degree totals")
    require(records == {w: (b, c) for w, b, c in RECORDED}, "orbit table mismatch")
    return records


def rank_bound(records):
    widths = squarefree_widths(check_quadrics())
    visited = set()
    counts = {1: [0, 0, 0], 2: [0, 0, 0]}
    for w, (base, extra) in records.items():
        partner = (-10 * w) % 99
        orbit = {w, partner}
        require(w <= partner and not visited.intersection(orbit), f"overlap at {w}")
        require((-10 * partner) % 99 == w, f"bad partner for {w}")
        visited.update(orbit)
        require(base >= 0 and extra >= 0, f"negative count at {w}")
        require(base + extra <= widths[w - 1] + widths[partner - 1], f"width at {w}")
        totals = counts[len(orbit)]
        totals[0] += 1
        totals[1] += base
        totals[2] += extra
    require(visited == set(range(99)), "incomplete orbit coverage")
    require(counts[1][0] == 11 and counts[2][0] == 44, "orbit counts")
    for size, (n, base, extra) in counts.items():
        print(f"Size {size}  representatives {n}  initial {base}  projected {extra}")
    lower = sum(size * (base + extra) for size, (_, base, extra) in counts.items())
    require(lower == 42910988, "binary lower bound")
    repeated = 2 * (comb(60, 6) - comb(55, 6))
    ideals = 2 * (comb(60, 6) - comb(45, 6))
    image = lower + repeated - ideals
    upper = comb(45, 5) - image
    print(f"Squarefree rank {lower}  augmented rank {lower + repeated}")
    print(f"Arrow rank {image}  upper bound on H_40 {upper}")
    require(upper == 1, "upper bound")
    return upper


def monomial(degree):
    return [int(i == degree % 11) for i in range(11)]


def multiply(f, g):
    """Cyclic convolution in Z[t]/(t^11-1)."""
    result = [0] * 11
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            result[(i + j) % 11] += a * b
    return result


def fixed_point_check(records):
    # Keep denominators cleared by 11^m in degree m. At a primitive
    # eleventh root, 11/(1-t^r) = -sum_{a=1}^{10} a t^(r*a).
    den = monomial(0)
    coeffs = [den]
    for m in range(1, 6):
        factor = [0] * 11
        for i in range(1, 11):
            factor[(i * m) % 11] = -i
        den = multiply(den, factor)
        coeffs.append(multiply(den, monomial(m * (m - 1))))

    # Trace of x -> zeta*x on the dual degree-five section space.
    powers = [monomial(0)] + [[0] * 11 for _ in range(5)]
    for marked in [0] * 9 + [1, 1]:
        for total in range(5, 0, -1):
            for m in range(1, total + 1):
                coeff = multiply(coeffs[m], monomial(marked * m))
                term = multiply(powers[total - m], coeff)
                powers[total] = [x + y for x, y in zip(powers[total], term)]
    trace = powers[5]
    scale = 11**5
    # The cyclotomic relation permits adding a constant to all coefficients.
    shift, rem = divmod(scale * comb(45, 5) - sum(trace), 11)
    require(rem == 0, "cyclotomic shift")
    require(all((x + shift) % scale == 0 for x in trace), "trace denominator")
    dims = [(x + shift) // scale for x in trace]
    require(min(dims) >= 0 and sum(dims) == comb(45, 5), "character dimensions")
    odd = [i for i, d in enumerate(dims) if d % 2]
    require(odd == [2, 3, 7, 8, 9], "trace modulo two")
    fixed = [w for w in range(1, 99, 11) if (-10 * w) % 99 == w]
    require(fixed == [45] and dims[1] % 2 == 0, "parity of the domain")
    require(sum(records[45]) == 435425, "rank at label 45")
    print(f"Dimensions modulo eleven {dims}")
    print("The one-dimensional kernel has label 45.")


def binomial(exponent, degree):
    if exponent < 0:
        return (-1)**degree * comb(degree - exponent - 1, degree)
    return comb(exponent, degree)


def hilbert_check(last):
    layers = []
    for q in range(40):
        layer = sum(2**i * comb(45, i) * binomial(32 - q, q - i)
                    for i in range(q + 1))
        layers.append(layer)
    require(min(layers) > 0 and layers[39] == comb(45, 6), "known layers")
    layers.append(last)
    require(sum(layers) == 18790235519409189638234, "multiplicity")
    print(f"Transverse layers {layers}")
    print(f"Generic multiplicity {sum(layers)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path, nargs="?", help="full C++ verifier output")
    args = parser.parse_args()
    if args.log:
        records = parse_log(args.log)
        print("All recorded counts agree with the supplied log.")
    else:
        print("Using recorded counts. Run the C++ verifier to recompute the pivots.")
        records = {w: (b, c) for w, b, c in RECORDED}
    require(len(records) == len(RECORDED) == 55, "record count")
    last = rank_bound(records)
    fixed_point_check(records)
    hilbert_check(last)


if __name__ == "__main__":
    main()
