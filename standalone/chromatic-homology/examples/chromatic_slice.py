"""Small integral checks for the two top degrees of chromatic cohomology.

All input matrices are the original edge-multiplication differential.
The script works over Z, including all nonunit pivot steps. Run with
--matrices DIR for Matrix Market copies of the small disputed cases.
"""
from argparse import ArgumentParser
from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path


def assignments(slots, total, m):
    if slots == 0:
        if total == 0:
            yield ()
        return
    for value in range(max(0, total-(slots-1)*(m-1)), min(m-1, total)+1):
        for rest in assignments(slots-1, total-value, m):
            yield (value,) + rest


def differential(v, edges, m, j):
    """Components other than the contracted one retain vertex order."""
    targets = list(assignments(v-1, j, m))
    index = {word: i for i, word in enumerate(targets)}
    width = len(targets)
    columns = []
    for word in assignments(v, j, m):
        col = {}
        for r, (a, b) in enumerate(edges):
            assert 0 <= a < b < v
            x = word[a] + word[b]
            if x < m:
                key = (x,) + word[:a] + word[a+1:b] + word[b+1:]
                col[r*width + index[key]] = 1
        columns.append(col)
    return width*len(edges), columns


def eliminate_units(height, columns):
    """Choose short relations and solve for a generator having coefficient ±1."""
    rows = [dict(col) for col in columns]
    by_col = [set() for _ in range(height)]
    for i, row in enumerate(rows):
        for c in row:
            by_col[c].add(i)
    queue = [(len(row), i) for i, row in enumerate(rows) if row]
    heapify(queue)
    used = 0
    while queue:
        length, i = heappop(queue)
        pivot = rows[i]
        if len(pivot) != length:
            continue
        units = [k for k, x in pivot.items() if abs(x) == 1]
        if not units:
            continue
        k = min(units, key=lambda s: (len(by_col[s]), s))
        for s in pivot:
            by_col[s].remove(i)
        for j in list(by_col[k]):
            row = rows[j]
            factor = row[k] * pivot[k]
            for s, x in pivot.items():
                value = row.get(s, 0) - factor*x
                if value:
                    row[s] = value
                    by_col[s].add(j)
                else:
                    del row[s]
                    by_col[s].remove(j)
            if row:
                heappush(queue, (len(row), j))
        assert not by_col[k]
        rows[i] = {}
        used += 1
    remaining = [i for i, entries in enumerate(by_col) if entries]
    return used, [[r.get(i, 0) for i in remaining] for r in rows if r]


def smith_tail(rows):
    """Euclidean row and column moves on the remaining small block."""
    out = []
    while rows and rows[0]:
        pos = min(((abs(x), i, j) for i, r in enumerate(rows) for j, x in enumerate(r) if x),
                  default=None)
        if pos is None:
            break
        d, i, j = pos
        rows[i], rows[0] = rows[0], rows[i]
        for r in rows:
            r[0], r[j] = r[j], r[0]
        if rows[0][0] < 0:
            rows[0] = [-x for x in rows[0]]
        for i in range(1, len(rows)):
            c = rows[i][0] // d
            if c:
                rows[i] = [x-c*y for x, y in zip(rows[i], rows[0])]
        if any(r[0] for r in rows[1:]):
            continue
        for j in range(1, len(rows[0])):
            # All entries of column zero below the pivot are zero.
            rows[0][j] %= d
        if any(rows[0][1:]):
            continue
        bad = next((r for r in rows[1:] if any(x % d for x in r[1:])), None)
        if bad is not None:
            rows[0] = [a+b for a, b in zip(rows[0], bad)]
            continue
        out.append(d)
        rows = [r[1:] for r in rows[1:]]
    assert all(b % a == 0 for a, b in zip(out, out[1:]))
    return out


def smith(h, cols):
    units, rows = eliminate_units(h, cols)
    diagonal = [1]*units + smith_tail(rows)
    return h-len(diagonal), [x for x in diagonal if x > 1]


def invariant_factors(orders):
    chain = []
    for x in orders:
        for i, y in enumerate(chain):
            g = gcd(x, y)
            chain[i], x = g, x*y//g
        chain.append(x)
    return [x for x in chain if x != 1]


def edges_of(vertices):
    return list(combinations(vertices, 2))


def nullity(columns):
    table = {}
    count = 0
    for col in columns:
        count += 1
        bits = set(col)
        while bits:
            pivot = min(bits)
            if pivot not in table:
                table[pivot] = bits
                break
            bits ^= table[pivot]
    return count-len(table)


def predicted(v, edges, m):
    edges = set(edges)
    vertices = range(v)

    def complete(s):
        return all(e in edges for e in edges_of(s))

    triangles = [t for t in combinations(vertices, 3) if complete(t)]
    fours, miss = [], []
    free = 0
    for s in combinations(vertices, 4):
        p = sum((s[0], i) in edges and tuple(j for j in s[1:] if j != i) in edges
                for i in s[1:])
        free += max(p-1, 0)
        holes = [set(e) for e in edges_of(s) if e not in edges]
        if not holes:
            fours.append(s)
        elif set.intersection(*holes):
            miss.append(s)
    t, c = len(triangles), len(fours)
    b = c
    d = 0
    if m == 4:
        b += nullity([[r for r in combinations(s, 3) if not complete(r)] for s in miss])
        d = nullity([edges_of(t) for t in triangles])
    elif m % 2 == 0:
        b = (v-3)*c
        d = c
        if m == 6:
            b += nullity([list(combinations(s, 3)) for s in fours])
            b -= sum(complete(s) for s in combinations(vertices, 5))
    return (free, invariant_factors([m]*t + [2]*b)), (0, [2]*d)


def verify(v, edges, m, above=2):
    expected = predicted(v, edges, m)
    for k in range(above+1):
        j = (v-2)*(m-1)+1+k
        actual = smith(*differential(v, edges, m, j))
        goal = expected[k] if k < 2 else (0, [])
        assert actual == goal, (v, edges, m, j, actual, goal)


def graph_samples():
    diamond = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    house = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 4)]
    k4 = edges_of(range(4))
    k5 = edges_of(range(5))
    broken = [(0, 1), (0, 3), (1, 2), (2, 3), (1, 4), (2, 4), (3, 4)]
    return [
        ("diamond-3-lower", 4, diamond, 3, 4, (11, [3])),
        ("diamond-3", 4, diamond, 3, 5, (1, [3, 3])),
        ("house-2", 5, house, 2, 4, (1, [2])),
        ("house-3", 5, house, 3, 7, (1, [3])),
        ("K5-2", 5, k5, 2, 4, (5, [2])),
        ("K5-3", 5, k5, 3, 7, (10, [3, 3, 3, 6])),
        ("K4-4-higher", 4, k4, 4, 8, (0, [2])),
        ("rim3-5", 4, k4, 5, 9, (2, [5, 5, 5, 10])),
        ("rim4-minus-spoke-5", 5, broken, 5, 13, (3, [5, 5])),
    ]


def write_matrix(directory, tag, h, cols):
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / (tag + ".mtx")).open("w", encoding="ascii", newline="\n") as out:
        print("%%MatrixMarket matrix coordinate integer general", file=out)
        print(h, len(cols), sum(map(len, cols)), file=out)
        for j, col in enumerate(cols):
            for i in sorted(col):
                print(i+1, j+1, col[i], file=out)


def small_cases(output):
    for tag, v, e, m, j, known in graph_samples():
        h, cols = differential(v, e, m, j)
        actual = smith(h, cols)
        units = h - actual[0] - len(actual[1])
        print(tag, h, len(cols), "units", units, "coker", actual)
        assert actual == known
        if output is not None:
            write_matrix(output, tag, h, cols)


def cone_orders(n, edges):
    # Count connected and bipartite components by walking each one.
    count = bip = 0
    sign = {}
    for i in range(n):
        if i in sign:
            continue
        count += 1
        sign[i] = 1
        stack = [i]
        ok = True
        while stack:
            a = stack.pop()
            for u, v in edges:
                if a in (u, v):
                    b = u + v - a
                    if b not in sign:
                        sign[b] = -sign[a]
                        stack.append(b)
                    ok = ok and (sign[b] == -sign[a])
        bip += int(ok)
    result = {}
    for k in range(n+1):
        independent = sum(all(i not in s or j not in s for i, j in edges)
                          for s in combinations(range(n), k))
        result[k+2] = [3]*(independent-comb(count, k)) + [6]*(comb(count, k)-comb(bip, k))
    return result


def conic_checks():
    for n in range(5):
        possible = edges_of(range(n))
        for mask in product([False, True], repeat=len(possible)):
            base = [e for x, e in zip(mask, possible) if x]
            edges = base + [(i, n) for i in range(n)]
            target = cone_orders(n, base)
            for j in range(2*(n+1)+1):
                factors = smith(*differential(n+1, edges, 3, j))[1]
                assert factors == target.get(2*(n+1)-j, []), (base, j, target, factors)
        print("cones, labelled bases on", n, "vertices, m = 3, all degrees OK")


def walk(m, k):
    # A mode is 0 (equal), 1 (complement) or 2 (unrestricted).
    steps = [[(1, 0)], [(0, m-2)] + [(2, i) for i in range(m-2)],
             [(2, i) for i in range(m-1)]]
    states = [(0, 0)]
    for _ in range(k-1):
        states = [(m1, d+s) for mode, d in states for m1, s in steps[mode]]
    return states


def polygon_checks():
    for lengths, upper in [((3,), 8), ((4,), 7), ((5,), 6), ((3, 3), 7),
                           ((3, 4), 5), ((3, 5), 4), ((3, 3, 3), 5),
                           ((3, 3, 4), 4), ((4, 4), 4), ((3, 4, 4), 3)]:
        n = 2
        edges = [(0, 1)]
        for k in lengths:
            path = [0] + list(range(n, n+k-2)) + [1]
            n += k-2
            edges.extend((min(a, b), max(a, b)) for a, b in zip(path, path[1:]))
        for m in range(2, upper+1):
            target = Counter()
            for terms in product(*(walk(m, k) for k in lengths)):
                if any(mode == 0 for mode, _ in terms):
                    target[m-1 + sum(d for _, d in terms)] += 1
            for j in range((m-1)*n+1):
                factors = smith(*differential(n, edges, m, j))[1]
                assert factors == [m]*target[(m-1)*n-j], (lengths, m, j, factors)
        print("polygons", lengths, "m = 2 through", upper, "all degrees OK")


def comparisons():
    for n in (4, 5):
        all_edges = edges_of(range(n))
        for m in (4, 5, 6, 7):
            tested = 0
            for mask in product([False, True], repeat=len(all_edges)):
                edges = [e for use, e in zip(mask, all_edges) if use]
                verify(n, edges, m)
                tested += 1
            print("v =", n, "m =", m, "all labelled graphs", tested, "degrees 0, 1, 2 OK")
    for n, upper in [(4, 12), (5, 12), (6, 8), (7, 6)]:
        for m in range(4, upper+1):
            verify(n, edges_of(range(n)), m)
        print("K" + str(n), "m = 4 through", upper, "degrees 0, 1, 2 OK")
    for n in [6, 8]:
        sphere = [(a, b) for a, b in edges_of(range(n)) if a//2 != b//2]
        for m in [4, 6]:
            verify(n, sphere, m)
            print("cross-polytope", n, "vertices, m =", m, "degrees 0, 1, 2 OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without the -O option")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--matrices", type=Path, help="destination for the sample matrices")
    parser.add_argument("--small", action="store_true", help="only check the sample matrices")
    args = parser.parse_args()
    small_cases(args.matrices)
    if not args.small:
        conic_checks()
        polygon_checks()
        comparisons()
