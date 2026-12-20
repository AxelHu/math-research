#!/usr/bin/env python3
"""The degree-five piece of the square algebra for a plane sextic.

On the Fermat curve x^6 + y^6 + z^6 = 0 over F_1009 we use the
15 monomials of degree 4 as a basis. A monomial of degree 8 reduces
by x^6 = -y^6-z^6. All quadrics preserve the two exponents modulo 6,
giving 36 independent blocks of products with cubic monomials.
"""
from collections import defaultdict
from itertools import combinations_with_replacement as multisets
from math import comb


P = 1009
BASIS = [(i, j) for i in range(5) for j in range(5-i)]
VARIABLES = range(len(BASIS))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def weight(indices):
    return tuple(sum(BASIS[i][s] for i in indices) % 6 for s in (0, 1))


def quadrics():
    rows = defaultdict(list)
    for i, j in multisets(VARIABLES, 2):
        a = BASIS[i][0] + BASIS[j][0]
        b = BASIS[i][1] + BASIS[j][1]
        c = 1 if i == j else 2
        if a < 6:
            rows[a, b].append((i, j, c))
        else:
            rows[a - 6, b].append((i, j, -c))
            rows[a - 6, b + 6].append((i, j, -c))
    require(len(rows) == 39, "number of independent quadrics")
    return rows


def add_row(row, pivots):
    while row:
        j = min(row)
        coefficient = row[j] % P
        if not coefficient:
            del row[j]
            continue
        if j not in pivots:
            inv = pow(coefficient, -1, P)
            pivots[j] = {i: c * inv % P for i, c in row.items() if c % P}
            return
        for i, c in pivots[j].items():
            v = (row.get(i, 0) - coefficient * c) % P
            if v:
                row[i] = v
            else:
                row.pop(i, None)


def main():
    columns = defaultdict(dict)
    for m in multisets(VARIABLES, 5):
        block = columns[weight(m)]
        block[m] = len(block)
    pivots = {w: {} for w in columns}
    relations = quadrics()
    count = 0
    for c in multisets(VARIABLES, 3):
        x, y = weight(c)
        for (u, v), rel in relations.items():
            w = ((x+u) % 6, (y+v) % 6)
            row = {columns[w][tuple(sorted(c+(i, j)))]: k for i, j, k in rel}
            add_row(row, pivots[w])
            count += 1
    sizes = sum(map(len, columns.values()))
    rank = sum(map(len, pivots.values()))
    print(f"{len(columns)} blocks, {sizes} columns, {count} rows, rank {rank}, quotient {sizes-rank}")
    print("Nullities in lexicographic order of the residues")
    for i in range(6):
        print(*(len(columns[i, j]) - len(pivots[i, j]) for j in range(6)))
    require(sizes == comb(19,5) and count == 39 * comb(17,3), "matrix shape")
    require(sizes - rank == 21, "unexpected dimension")


if __name__ == "__main__":
    main()
