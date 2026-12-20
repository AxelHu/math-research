#!/usr/bin/env python3
"""Evaluate 462 rank-two determinants in transverse degree 27.

All operations are exact in F_1009. On the curve x^10+y^10=z^10 use
consecutive windows of 27 points after a deterministic shuffle. The
bundles come from changing coordinates on the symmetric square of P^1.
The common quintic columns are eliminated once per point set. For nine
entries the script also evaluates the full 54 by 54 determinants.
"""
from math import prod


P = 1009
COUNT = 462
SIZE = 27
COMMON = 21
EXTRA = 12
SHIFT = 26
MASK = (1 << SHIFT) - 1


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def numbers(seed):
    while True:
        seed = 48271 * seed % 2147483647
        yield seed


def points():
    roots = {}
    for y in range(P):
        roots.setdefault(pow(y, 10, P), []).append(y)
    result = [(x, y, 1) for x in range(P)
              for y in roots.get((1 - pow(x, 10, P)) % P, ())]
    random = numbers(208)
    for i in range(len(result) - 1, 0, -1):
        j = next(random) % (i+1)
        result[i], result[j] = result[j], result[i]
    require(len(result) >= COUNT + SIZE - 1, "insufficient points")
    return result


def determinant(rows):
    n = len(rows)
    value = 1
    for j in range(n):
        pivot = next((k for k in range(j, n) if rows[k][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            value = -value
        diagonal = rows[j][j]
        value = value * diagonal % P
        inverse = pow(diagonal, -1, P)
        row = rows[j]
        for i in range(j+1, n):
            factor = rows[i][j] * inverse % P
            if factor:
                rows[i] = [(u - factor*v) % P for u, v in zip(rows[i], row)]
    return value


def quintics(point):
    x, y, _ = point
    return [pow(x, i, P) * pow(y, j, P) % P for i in range(6) for j in range(6-i)]


def eliminate(block):
    # Row-reduce the first 21 quintic evaluations, keeping the action
    # on the remaining columns. Each of the last six rows then has
    # the form [-B A^(-1) | identity] in the original row coordinates.
    work = [row + [int(i == j) for j in range(COMMON)] for i, row in enumerate(block)]
    delta = 1
    for j in range(COMMON):
        pivot = next((i for i in range(j, COMMON) if work[i][j]), None)
        if pivot is None:
            return None
        if pivot != j:
            work[j], work[pivot] = work[pivot], work[j]
            delta = -delta
        delta = delta * work[j][j] % P
        inverse = pow(work[j][j], -1, P)
        work[j] = [v * inverse % P for v in work[j]]
        for i in range(j+1, SIZE):
            factor = work[i][j]
            work[i] = [(u - factor*v) % P for u, v in zip(work[i], work[j])]
    return delta * delta % P, [row[COMMON:] for row in work[COMMON:]]


def windows(values):
    selected = []
    for start in range(len(values) - SIZE + 1):
        data = eliminate(values[start:start+SIZE])
        if data is not None:
            selected.append((start, *data))
        if len(selected) == COUNT:
            return selected
    raise ArithmeticError("insufficient regular windows")


def transform(row, point):
    return sum(a*b for a, b in zip(row, point)) % P


def bundles(pool):
    random = numbers(20827)
    count = 0
    while count < COUNT:
        matrix = [[next(random) % P for _ in range(3)] for _ in range(3)]
        if not determinant([r[:] for r in matrix]):
            continue
        if any(transform(matrix[0], point) == 0 for point in pool):
            continue
        yield matrix
        count += 1


def extras(matrix, point):
    # On the affine chart X != 0 a marked root t satisfies
    # t^2 = (Y/X) t - Z/X. The two vectors are t^2 and t^3 in (1,t).
    x, y, z = [transform(row, point) for row in matrix]
    inv = pow(x, -1, P)
    b = y * inv % P
    c = z * inv % P
    forms = [pow(y, i, P) * pow(z, 5-i, P) % P for i in range(6)]
    entries = [(u * h) % P for u in (-c, -b*c, b, b*b-c) for h in forms]
    packed = sum(t << (SHIFT*i) for i, t in enumerate(entries))
    return x*x % P, packed, entries


def reduced(data, start, delta2, left):
    block = data[start:start+SIZE]
    packed = [r[1] for r in block]
    # An unreduced digit is at most 22 * 1008^2. There are no carries.
    rows = []
    for j, coefficients in enumerate(left):
        val = packed[COMMON + j] + sum(c*r for c, r in zip(coefficients, packed))
        rows.append([((val >> (SHIFT*i)) & MASK) % P for i in range(2*EXTRA)])
    small = [r[:EXTRA] for r in rows] + [r[EXTRA:] for r in rows]
    return determinant(small) * delta2 * prod(d[0] for d in block) % P


def direct(values, data, start):
    # Use the same order of basis sections, with rows grouped by
    # component. Scaling the first row of each pair restores det(frame).
    first, second = [], []
    for i in range(start, start+SIZE):
        x2, _, r = data[i]
        v = values[i]
        first.append([u*x2 % P for u in v + [0]*COMMON + r[:EXTRA]])
        second.append([0]*COMMON + v + r[EXTRA:])
    return determinant(first + second)


def main():
    require(22*(P-1)**2 <= MASK, "unsafe digit width")
    pool = points()
    values = [quintics(p) for p in pool]
    selected = windows(values)
    pool = pool[:selected[-1][0]+SIZE]
    print(f"{len(selected)} windows on {len(pool)} points", flush=True)
    columns = []
    sample = {0, COUNT//2, COUNT-1}
    for j, matrix in enumerate(bundles(pool)):
        data = [extras(matrix, pt) for pt in pool]
        column = [reduced(data, *params) for params in selected]
        if j in sample:
            for i in sample:
                require(column[i] == direct(values, data, selected[i][0]), "direct mismatch")
        columns.append(column)
    det = determinant(columns)
    print(f"{COUNT} point sets, {COUNT} bundles, determinant {det} modulo {P}")
    require(det == 759, "unexpected evaluation determinant")


if __name__ == "__main__":
    main()
