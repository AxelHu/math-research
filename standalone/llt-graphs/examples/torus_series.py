#!/usr/bin/env python3
"""Exact, all-length checks for the torus comparison. Standard library only.

The positive-lattice enumeration sums infinite cones of branch translations.
It does not use the link recursion. A separate Hogancamp--Mellit calculation
is used for comparison. All three exponents are integers in the order s,L,a.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import comb, gcd
import sys

ONE = {(0, 0, 0): 1}


def clean(poly):
    return {key: value for key, value in poly.items() if value}


def add(left, right, sign=1):
    out = Counter(left)
    for key, value in right.items():
        out[key] += sign * value
    return clean(out)


def shift(poly, ds=0, dl=0, da=0):
    return {(s + ds, l + dl, a + da): v for (s, l, a), v in poly.items()}


def mul(left, right):
    out = Counter()
    for (s, l, a), x in left.items():
        for (r, j, t), y in right.items():
            out[s + r, l + j, a + t] += x * y
    return clean(out)


def times_den(poly, power):
    return mul(poly, {(i, 0, 0): (-1)**i * comb(power, i) for i in range(power + 1)})


def divide(poly, coeffs, axis=0):
    """Exact division by a polynomial with constant coefficient one."""
    assert coeffs[0] == 1
    rows = defaultdict(Counter)
    for key, value in poly.items():
        rows[key[:axis] + key[axis + 1:]][key[axis]] += value
    out = {}
    for key, row in rows.items():
        assert min(row) >= 0
        last = max(row)
        for i in range(last + 1):
            if row[i] == 0:
                continue
            value = row[i]
            out[key[:axis] + (i,) + key[axis:]] = value
            for j, c in enumerate(coeffs):
                row[i + j] -= c * value
        assert not clean(row), (coeffs, key, clean(row))
    return out


@cache
def hm(v, w):
    """Definition 1.1 of Hogancamp--Mellit, theta = 1/L.

    Return a numerator and a power of 1-s. No truncation in s is made.
    """
    assert v.count("1") == w.count("1")
    if not v or not w:
        k = len(v) + len(w)
        return {(0, 0, r): comb(k, r) for r in range(k + 1)}, k
    i, j = v[-1], w[-1]
    x, y = v[:-1], w[:-1]
    if i == j == "1":
        f, e = hm(x, y)
        return add(shift(f, dl=-x.count("1")), shift(f, da=1)), e
    if i == "0" and j == "1":
        return hm(x, "1" + y)
    if i == "1" and j == "0":
        return hm("1" + x, y)
    f, e = hm("1" + x, "1" + y)
    k = x.count("1")
    if k == 0:
        return f, e + 1
    g, d = hm("0" + x, "0" + y)
    n = max(d, e)
    value = add(times_den(f, n - e), shift(times_den(g, n - d), ds=1))
    return shift(value, dl=k), n


def shapes(p, d):
    """Generators in one branch, normalized so the minimum is zero."""
    def extend(part):
        if len(part) == p:
            yield tuple(part)
            return
        top = part[-1] + d
        for value in range(top % p, top + 1, p):
            yield from extend(part + [value])

    yield from extend([0])


def cones(b, bound):
    """Order the branch minima stably and sum every long gap geometrically.

    A gap >= bound separates the generating sets by more than n. Extending
    such a gap by one increases the length by the number of branches above
    it. Include the freely varying common minimum. Bring every term to the
    same denominator prod_{j=1}^b (1-s^j).
    """
    for order in permutations(range(b)):
        ranges = [range(int(i > j), bound + 1) for i, j in zip(order, order[1:])]
        for differences in product(*ranges):
            minima = [0] * b
            factor = ONE
            for k, diff in enumerate(differences, 1):
                minima[order[k]] = minima[order[k - 1]] + diff
                if diff < bound:
                    factor = add(factor, shift(factor, ds=b - k), -1)
            yield minima, shift(factor, ds=sum(minima))


def statistics(gens, m, n):
    by_residue = {g % m: g for g in gens}
    assert len(by_residue) == m
    assert all(by_residue[(g + n) % m] <= g + n for g in gens)
    gap_count = sum(t < by_residue[t % m]
                    for g in gens for t in range(g + 1, g + n))
    rank = {g: i for i, g in enumerate(gens)}
    before = tuple(1 << rank[g - n] if g - n in rank else 0 for g in gens)
    attacks = tuple(sum(1 << j for j, x in enumerate(gens) if g < x < g + n)
                    for g in gens)
    terminals = tuple(row.bit_count() for g, row in zip(gens, attacks)
                      if g + n not in rank)
    return gap_count, before, attacks, terminals


@cache
def orders(before, attacks):
    """Standard words, grouped by descent mask and attack inversions."""
    m = len(before)
    result = Counter()

    def visit(used, prev, cuts, inv):
        size = used.bit_count()
        if size == m:
            result[cuts, inv] += 1
            return
        for i in range(m):
            if (used >> i) & 1 or before[i] & ~used:
                continue
            descent = 1 << (size - 1) if prev > i else 0
            visit(used | (1 << i), i, cuts | descent,
                  inv + (attacks[i] & used).bit_count())

    visit(0, -1, 0, 0)
    return tuple(result.items())


@cache
def hook_factors(terminals):
    value = ONE
    for degree in terminals:
        value = add(value, shift(value, dl=degree, da=1))
    return value


def composition(mask, m):
    cuts = [0] + [i + 1 for i in range(m - 1) if mask & (1 << i)] + [m]
    return tuple(y - x for x, y in zip(cuts, cuts[1:]))


def normalized(poly, b):
    """Replace the cone denominator by (1-s)^b, checking exactness."""
    result = clean(poly)
    for j in range(2, b + 1):
        result = divide(result, [1] * j)
    return result


@cache
def count_cells(m, n, all_flags=True):
    b = gcd(m, n)
    p, d = m // b, n // b
    parts = list(shapes(p, d))
    assert len(parts) * (p + d) == comb(p + d, p)
    contributions = [Counter() for _ in range(1 << (m - 1))] if all_flags else []
    terminal_sum = Counter()
    finite = 0
    for minima, factor in cones(b, p * d + 1):
        for branch_sets in product(parts, repeat=b):
            finite += 1
            gens = sorted(i + b * (minima[i] + g)
                          for i, row in enumerate(branch_sets) for g in row)
            s0 = sum(g // p for row in branch_sets for g in row)
            gaps, before, attacks, terminals = statistics(gens, m, n)
            if all_flags:
                for (mask, inv), count in orders(before, attacks):
                    row = contributions[mask]
                    for (s, _, _), value in factor.items():
                        row[s0 + s, gaps + inv, 0] += count * value
            terminal_sum.update(shift(mul(factor, hook_factors(terminals)), s0, gaps))
    # Each descent must be a cut, all other cuts are optional.
    if all_flags:
        for i in range(m - 1):
            for mask, poly in enumerate(contributions):
                if mask & (1 << i):
                    poly.update(contributions[mask ^ (1 << i)])
    flags = {}
    for mask, value in enumerate(contributions):
        parts = tuple(sorted(composition(mask, m)))
        poly = normalized(value, b)
        assert parts not in flags or flags[parts] == poly, (m, n, mask)
        flags[parts] = poly
    return flags, normalized(terminal_sum, b), finite


def hook_from_flags(m, flags):
    """Extract <h_(m-r) e_r,F> by symmetric-function inclusion-exclusion."""
    out = Counter()
    for r in range(m + 1):
        for mask in range(1 << max(0, r - 1)):
            alpha = composition(mask, r) if r else ()
            sign = (-1)**(r - len(alpha))
            parts = tuple(sorted(alpha + ((m - r,) if m > r else ())))
            for (s, l, _), coefficient in flags[parts].items():
                out[s, l, r] += sign * coefficient
    return clean(out)


def group_sizes(b):
    """One ordered tuple of block sizes for each set partition."""
    if b == 0:
        yield ()
        return
    for sizes in group_sizes(b - 1):
        yield sizes + (1,)
        for j, size in enumerate(sizes):
            yield sizes[:j] + (size + 1,) + sizes[j + 1:]


def distribute(nu, sizes, p):
    if len(sizes) == 1:
        yield (tuple(sorted(i for i in nu if i)),)
        return
    for row in product(*(range(v + 1) for v in nu)):
        if sum(row) != p * sizes[0]:
            continue
        rest = tuple(a - b for a, b in zip(nu, row))
        for tail in distribute(rest, sizes[1:], p):
            yield (tuple(sorted(i for i in row if i)),) + tail


@cache
def jacobian(m, n, nu):
    """Invert the partition formula. Check exact division and weights."""
    b = gcd(m, n)
    p, d = m // b, n // b
    delta = (m * n - m - n + b) // 2
    genus = delta - b + 1
    flags, _, _ = count_cells(m, n)
    out = {(s, delta - u, 0): v for (s, u, _), v in flags[nu].items()}
    assert out == {(v, s, 0): x for (s, v, _), x in out.items()}
    for sizes in group_sizes(b):
        if len(sizes) == 1:
            continue
        for assignment in distribute(nu, sizes, p):
            part = ONE
            for size, label in zip(sizes, assignment):
                part = mul(part, jacobian(p * size, d * size, label))
            for _ in range(b - len(sizes)):
                part = add(shift(part, ds=1), part, -1)
                part = add(part, shift(part, dl=1), -1)
            out = add(out, part, -1)
    for _ in range(b - 1):
        out = divide(out, [1, -1])
        out = divide(out, [1, -1], axis=1)
        out = {k: -v for k, v in out.items()}
    assert out == {(v, s, 0): x for (s, v, _), x in out.items()}
    assert all(value > 0 and 0 <= i <= genus and 0 <= j <= genus
               for (i, j, _), value in out.items())
    assert sum(x for (i, j, _), x in out.items() if j == genus) == 1
    return out


def betti(m, n, nu):
    b = gcd(m, n)
    g = (m * n - m - n - b + 2) // 2
    totals = [0] * (g + 1)
    for (_, j, _), x in jacobian(m, n, nu).items():
        totals[g - j] += x
    return totals


def check(m, n, all_flags=True):
    b = gcd(m, n)
    flags, terminal, finite = count_cells(m, n, all_flags)
    poly, e = hm("0" * n, "0" * m)
    assert times_den(poly, b) == times_den(terminal, e), (m, n, "HM")
    for s, l, r in terminal:
        assert l >= comb(r, 2), ("negative nested degree", s, l, r)
    if all_flags:
        assert hook_from_flags(m, flags) == terminal, (m, n, "hook")
        for nu in flags:
            jacobian(m, n, nu)
        if (m, n) == (4, 6):
            assert betti(m, n, (4,)) == [1, 2, 4, 7, 11, 15, 14, 6]
            assert betti(m, n, (1, 1, 1, 1)) == [1, 5, 15, 35, 69, 117, 148, 96]
    print(f"T({m},{n}): {finite} translation cones, {len(terminal)} hook terms,"
          f" {(1 << (m-1)) if all_flags else 0} flag compositions checked", flush=True)


if __name__ == "__main__":
    assert __debug__, "Run with assertions enabled"
    if len(sys.argv) > 1:
        for case in sys.argv[1:]:
            x, y = map(int, case.removesuffix(":hook").split(","))
            check(x, y, not case.endswith(":hook"))
    else:
        for pair in [(1, 1), (2, 2), (2, 3), (3, 2), (4, 4), (4, 6),
                     (6, 4), (4, 10), (4, 8), (5, 7), (6, 9)]:
            check(*pair)
        for pair in [(8, 6), (9, 6), (8, 12)]:
            check(*pair, all_flags=False)
    print("All requested rational identities passed.")
