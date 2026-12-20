#!/usr/bin/env python3
"""Independent determinant evaluations for (e,d,t)=(11,1,8) over F_1009.

The 105 by 105 matrix is formed using sections of the plane bundles
in the paper, with the 56 shared columns eliminated for each point set.
This is an illustration. The characteristic-zero result is proved in the paper.
"""

from math import comb


P = 1009
TARGET = 3 * comb(7, 4)


def fermat_points():
    """Use overlapping windows of 31 points of x^11+y^11=z^11, z=1."""
    inverse = pow(11, -1, P - 1)
    points = []
    for x in range(TARGET + 30):
        y = pow(1 - pow(x, 11, P), inverse, P)
        assert (x**11 + y**11 - 1) % P == 0
        points.append((x, y))
    return points


def bundles(points):
    """Choose lambda=z+u*x+v*y and quadratics x^2+a*xy+b*y^2, xy+c*y^2."""
    state = 17

    def coefficient():
        nonlocal state
        state = (1664525 * state + 1013904223) % (2**32)
        return state % P

    choices = []
    while len(choices) < TARGET:
        u, v, a, b, c = [coefficient() for _ in range(5)]
        if (c*c - a*c + b) % P == 0:
            continue
        if any((1 + u*x + v*y) % P == 0 for x, y in points):
            continue
        choices.append((u, v, a, b, c))
    assert len(set(choices)) == TARGET
    return choices


def evaluation_columns(points, parameters):
    """The six sections lifting binary quintics on the marked line."""
    u, v, a, b, c = parameters
    blocks = [[], []]
    frame = []
    for x, y in points:
        frame.append((1 + u*x + v*y) % P)
        inverse = pow(frame[-1], -1, P)
        quintics = [x**k * y**(5-k) % P for k in range(6)]
        for rows, value in zip(blocks, (x*x + a*x*y + b*y*y, x*y + c*y*y)):
            factor = -value * inverse % P
            rows.append([entry * factor % P for entry in quintics])
    return blocks, frame


def residual_relations(points):
    """Eliminate the 28 shared sextics and return three independent relations."""
    assert len(points) == 31
    rows = []
    for i, (x, y) in enumerate(points):
        values = [x**a * y**b % P for a in range(7) for b in range(7-a)]
        rows.append(values + [int(i == j) for j in range(31)])

    pivot_product = 1
    for column in range(28):
        pivot = next(i for i in range(column, 31) if rows[i][column])
        rows[pivot], rows[column] = rows[column], rows[pivot]
        pivot_product = pivot_product * rows[column][column] % P
        scale = pow(rows[column][column], -1, P)
        rows[column] = [x * scale % P for x in rows[column]]
        for i in range(column + 1, 31):
            factor = rows[i][column]
            rows[i] = [(x - factor*y) % P for x, y in zip(rows[i], rows[column])]
    assert all(not any(row[:28]) for row in rows[28:])
    # The row operations occur twice. The common determinant factor is
    # the square of the pivot product. Grouping 3 residual rows past 28
    # pivot rows has even sign.
    return [row[28:] for row in rows[28:]], pivot_product**2 % P


def determinant(rows):
    """Return an exact determinant modulo P, with pivoting."""
    result = 1
    for column in range(len(rows)):
        pivot = next((i for i in range(column, len(rows)) if rows[i][column]), None)
        if pivot is None:
            return 0
        if pivot != column:
            rows[pivot], rows[column] = rows[column], rows[pivot]
            result = -result
        result = result * rows[column][column] % P
        inverse = pow(rows[column][column], -1, P)
        for i in range(column + 1, len(rows)):
            factor = rows[i][column] * inverse % P
            for j in range(column + 1, len(rows)):
                rows[i][j] = (rows[i][j] - factor * rows[column][j]) % P
    return result % P


def residual_determinant(relations, start, evaluation):
    blocks, frame = evaluation
    rows = []
    for block in blocks:
        columns = list(zip(*block[start:start+31]))
        for relation in relations:
            rows.append([sum(x*y for x, y in zip(relation, col)) % P for col in columns])
    # The two constant sections have determinant lambda in the plane frame.
    # Restore this point-dependent factor for each bundle and point set.
    result = determinant(rows)
    for value in frame[start:start+31]:
        result = result * value % P
    return result


def direct_determinant(points, start, evaluation):
    """Check selected entries using the uncompressed 62 by 62 matrix."""
    blocks, frame = evaluation
    rows = []
    sextics = [[x**a * y**b % P for a in range(7) for b in range(7-a)]
               for x, y in points[start:start+31]]
    zeros = [0] * 28
    for i in range(31):
        first = sextics[i] + zeros + blocks[0][start+i]
        rows.append([frame[start+i] * value % P for value in first])
    for i in range(31):
        rows.append(zeros + sextics[i] + blocks[1][start+i])
    return determinant(rows)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active.")
    points = fermat_points()
    choices = bundles(points)
    evaluations = [evaluation_columns(points, parameter) for parameter in choices]
    matrix = []
    for start in range(TARGET):
        relations, scale = residual_relations(points[start:start+31])
        row = [residual_determinant(relations, start, evaluation)
               for evaluation in evaluations]
        if start % 13 == 0:
            direct = direct_determinant(points, start, evaluations[start])
            assert direct == scale * row[start] % P
        matrix.append(row)
    result = determinant(matrix)
    print(f"{TARGET} point sets, {TARGET} plane bundles, determinant {result} mod {P}")
    assert result == 247


if __name__ == "__main__":
    main()
