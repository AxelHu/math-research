#!/usr/bin/env python3
"""Independent checks of the two normalizations in cumulants.tex.

Use the integral HHL statistics on arbitrary fillings of a partition,
test both plethystic triangularity identities by the character table,
then compare ribbon sums to the cumulant of the HHL inputs.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial

from action_arrays import assignments
from cumulant_checks import Diagram, blocks, coefficient, divide, schur, skew
from hall_action import monomial, partitions, z_part
from rectangle_checks import conjugate, jacobi


@cache
def character(lam, rho):
    return sum(v*monomial(rho, nu) for nu, v in jacobi(lam))


def add(out, row, c=1):
    for d, x in row.items():
        out[d] += c*x


def multiply(row, other):
    out = Counter()
    for (q, t), a in row.items():
        for (i, j), b in other.items():
            out[q+i, t+j] += a*b
    return out


def dominates(u, v):
    return all(sum(u[:i]) >= sum(v[:i]) for i in range(1, len(v)+1))


@cache
def hhl(lam):
    """Accumulate from all ordinary box fillings, in top-down row order."""
    boxes = sorted(skew(lam), key=lambda p: (-p[1], p[0]))
    n = len(boxes)
    heights = conjugate(lam)
    attacks = []
    descents = []
    for i, j in combinations(range(n), 2):
        x, y = boxes[i]
        a, b = boxes[j]
        if y == b or (y == b+1 and a < x):
            attacks.append((i, j))
        if x == a and y == b+1:
            descents.append((i, j, lam[y]-x-1, heights[x]-y))
    rows = {}
    for mu in partitions(n):
        result = Counter()
        for w in assignments(mu):
            q = sum(w[i] > w[j] for i, j in attacks)
            t = 0
            for i, j, arm, major in descents:
                if w[i] > w[j]:
                    q -= arm
                    t += major
            assert q >= 0
            result[q, t] += 1
        rows[mu] = result
    return rows


def triangular(lam):
    """Check the defining triangular conditions on X(1-q) and X(1-t)."""
    n = sum(lam)
    basis = schur(hhl(lam), n)
    assert basis[n,] == Counter({(0, 0): 1})
    count = 0
    for axis, bound in enumerate((lam, conjugate(lam))):
        selected = {nu: Counter() for nu in partitions(n) if not dominates(nu, bound)}
        for rho in partitions(n):
            over_power = Counter()
            for mu, coeff in basis.items():
                add(over_power, coeff, character(mu, rho))
            for step in rho:
                d = (step, 0) if not axis else (0, step)
                over_power = multiply(over_power, {(0, 0): 1, d: -1})
            for nu, row in selected.items():
                add(row, over_power, character(nu, rho)*(factorial(n)//z_part(rho)))
        for nu, row in selected.items():
            assert not any(row.values()), (lam, nu, axis, row)
            count += 1
    return count


def in_columns(inputs):
    return tuple(sorted(((h, c) for c, lam in enumerate(inputs) for h in conjugate(lam)),
                        key=lambda q: (-q[0], q[1])))


def direct(inputs):
    """Compute product coefficients on the full alphabet by distributing letters."""
    columns = in_columns(inputs)
    r = len(inputs)
    n = sum(h for h, _ in columns)
    rows = {mu: Counter() for mu in partitions(n)}
    for pi in blocks(r):
        shapes = [conjugate([h for h, c in columns if pi[c] == j]) for j in range(max(pi)+1)]
        factor = (-1)**max(pi)*factorial(max(pi))

        @cache
        def product_coefficient(k, rem):
            if k == len(shapes)-1:
                return hhl(shapes[k])[tuple(sorted((a for a in rem if a), reverse=True))]
            out = Counter()
            for group in product(*(range(m+1) for m in rem)):
                if sum(group) != sum(shapes[k]):
                    continue
                left = tuple(sorted((x for x in group if x), reverse=True))
                tail = tuple(m-i for m, i in zip(rem, group))
                add(out, multiply(hhl(shapes[k])[left], product_coefficient(k+1, tail)))
            return out
        for mu, value in rows.items():
            add(value, product_coefficient(0, mu), factor)
        product_coefficient.cache_clear()
    return {mu: divide(value, r-1) for mu, value in rows.items()}


def ribbon(height, vertical):
    """Enumerate the ribbon from its southeast endpoint back to the northwest."""
    x = y = 0
    boxes = [(x, y)]
    for step in range(1, height):
        if step in vertical:
            y += 1
        else:
            x -= 1
        boxes.append((x, y))
    return tuple(boxes)


def via_ribbons(inputs):
    cols = in_columns(inputs)
    n = sum(h for h, _ in cols)
    possible = tuple((i, t) for i, (h, _) in enumerate(cols) for t in range(1, h))
    colors = tuple(c for _, c in cols)
    numerator = {mu: Counter() for mu in partitions(n)}
    checked = 0
    for flags in product((False, True), repeat=len(possible)):
        choices = [set() for _ in cols]
        major = 0
        for (i, step), chosen in zip(possible, flags):
            if chosen:
                choices[i].add(step)
                major += cols[i][0]-step
        data = Diagram([ribbon(h, steps) for (h, _), steps in zip(cols, choices)])
        shift = {(i, j): sum(step < cols[j][0] for step in choices[i])
                 for i, j in combinations(range(len(cols)), 2)}
        assert all(b <= data.minimum[p] for p, b in shift.items())
        indiv = {}
        for mu in partitions(n):
            row = Counter()
            for w in assignments(mu):
                if data.valid(w):
                    cnt = data.counts(w)
                    exps = {p: cnt[p]-b for p, b in shift.items()}
                    add(row, coefficient(exps, colors, major))
            add(numerator[mu], row)
            indiv[mu] = divide(row, len(inputs)-1)
        schur(indiv, n)
        checked += 1
    return checked, {mu: divide(value, len(inputs)-1) for mu, value in numerator.items()}


def published_example():
    data = Diagram([skew((2, 2), (1,)), skew((2,)), skew((1, 1))])
    answers = (
        [[2, 2, 1], [2, 1], [2, 2, 1], [4, 2], [2], [1], [2, 1], [1]],
        [[0, 0, 1, 1], [0, 1, 1], [0, 0, 1, 1], [0, 2, 2], [1, 2],
         [1, 1], [0, 1, 1], [1, 1]]
    )
    indices = [(2, 2, 1, 1, 1), (2, 2, 2, 1), (3, 1, 1, 1, 1), (3, 2, 1, 1),
               (3, 2, 2), (3, 3, 1), (4, 1, 1, 1), (4, 2, 1)]
    for colors, terms in zip(((0, 1, 2), (0, 1, 0)), answers):
        rows = {}
        for mu in partitions(data.n):
            out = Counter()
            for w in assignments(mu):
                if data.valid(w):
                    cnt = data.counts(w)
                    weights = {p: cnt[p]-data.minimum[p] for p in combinations(range(3), 2)}
                    add(out, coefficient(weights, colors))
            rows[mu] = divide(out, max(colors))
        got = schur(rows, data.n)
        expected = {nu: Counter({(i, 0): v for i, v in enumerate(poly)})
                    for nu, poly in zip(indices, terms)}
        assert got == expected, (got, expected)


def catalogs(n, max_parts=4):
    shapes = [p for m in range(1, n) for p in partitions(m)]

    def extend(start, rem, parts):
        if not rem:
            yield parts
        if len(parts) == max_parts:
            return
        for i in range(start, len(shapes)):
            if sum(shapes[i]) > rem:
                break
            yield from extend(i, rem-sum(shapes[i]), parts+(shapes[i],))

    yield from extend(0, n, ())


if __name__ == '__main__':
    published_example()
    print('DK examples for two colorings matched')
    expansion_count = 0
    vanishing = 0
    for n in range(1, 8):
        for lam in partitions(n):
            vanishing += triangular(lam)
            expansion_count += 1
    print('HHL partitions, triangular zeros', expansion_count, vanishing)
    tested = ribbons = support = 0
    for n in range(2, 8):
        for inputs in catalogs(n):
            # Up to four inputs through weight 6, and three inputs at weight 7.
            if n == 7 and len(inputs) != 3:
                continue
            polys = direct(inputs)
            count, by_ribbon = via_ribbons(inputs)
            assert polys == by_ribbon, inputs
            value = schur(polys, n)
            tested += 1
            ribbons += count
            support += sum(map(len, value.values()))
        print('Through', n, 'tuples, ribbon expansions, support', tested, ribbons, support)
