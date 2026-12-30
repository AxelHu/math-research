"""An integer certificate for the corrected deletion basis.

Run with Python 3.10 or later and assertions enabled. No CAS needed.
The trace names generators and S-pairs. All coefficients and all
leading monomials are recomputed. No claimed leading term is an input.
"""
from collections import Counter, defaultdict
from heapq import heappush, heappop
from itertools import combinations
from pathlib import Path


WORD = tuple(map(int, "100110011000101010"))  # First row is 0.
SHAPE = (10, 8)
R = 3
N = len(WORD)
CHANGES = {
    tuple(map(int, t)) for t in (
        "1020101010100000", "1020101010001000",
        "1020101100100000", "1020101100001000",
    )
}


def paths():
    """Enumerate the independent deletion histories. Colours are 0,1,2."""
    rows = [[(n + R-1-c)//R for c in range(R)] for n in SHAPE + (0,)]
    assert rows[:-1] == [[4, 3, 3], [3, 3, 2]]

    def visit(history):
        j = len(history)
        if j == N:
            assert all(not any(row) for row in rows)
            yield history
            return
        i = WORD[j]
        for colour in range(R):
            if rows[i][colour] > rows[i+1][colour]:
                rows[i][colour] -= 1
                yield from visit(history + (colour,))
                rows[i][colour] += 1

    return set(visit(()))


def project(points, j):
    """Fibre of the jth coordinate over all the other coordinates."""
    fibres = defaultdict(set)
    for row in points:
        fibres[row[:j] + row[j+1:]].add(row[j])
    return fibres


def compress(points, stop=0):
    history = Counter()
    for j in reversed(range(stop, N)):
        new = set()
        for row, values in project(points, j).items():
            history.update(combinations(sorted(values), 2))
            for k in range(len(values)):
                new.add(row[:j] + (k,) + row[j:])
        assert len(new) == len(points)
        points = new
    return points, history


def binary_orders(points, pair):
    """Freeze the spectator positions. Encode spectators by symbols >= R.
    Previously processed pair positions use 0 and 1, disjoint from these
    symbols, so different spectator patterns can never be identified."""
    data = {tuple(c if c in pair else c+R for c in path) for path in points}
    degree = 0
    for j in reversed(range(N)):
        new = set()
        for row, values in project(data, j).items():
            active = values.intersection(pair)
            assert len(active) <= 2
            degree += len(active) == 2
            for k in range(len(active)):
                new.add(row[:j] + (k,) + row[j:])
            for c in values.difference(pair):
                assert c >= R
                new.add(row[:j] + (c,) + row[j:])
        assert len(new) == len(data)
        data = new
    assert sum(sum(c for c in row if c < R) for row in data) == degree
    return degree


def generic():
    points = paths()
    assert len(points) == 32282
    generic_set, det = compress(points)
    pairs = list(combinations(range(R), 2))
    orders = [binary_orders(points, p) for p in pairs]
    assert [det[p] for p in pairs] == [83962, 80046, 67389]
    assert orders == [83962, 80046, 67385]
    print("histories", len(points), "orders", [det[p] for p in pairs],
          "binary minima", orders)
    compressed, _ = compress(points, stop=2)
    boards = defaultdict(set)
    for x in compressed:
        boards[x[2:]].add(x[:2])
    special = {b for b, board in boards.items()
               if board == {(0, 0), (1, 0), (2, 2)}}
    print("boards", len(boards), "exceptional", len(special))
    assert special == CHANGES
    corrected = generic_set.copy()
    for b in sorted(special):
        assert sum(b) == 7
        assert all((k, 0)+b in corrected for k in range(3))
        assert (0, 1)+b not in corrected
        corrected.remove((2, 0)+b)
        corrected.add((0, 1)+b)
        print("board", "".join(map(str, b)))
    assert sum(map(sum, generic_set)) == sum(det.values()) == 231397
    assert sum(map(sum, corrected)) == sum(orders) == 231393
    return generic_set, corrected


def generate(word, xs):
    """The nonzero equations in the ring with x_i^3 = 0."""
    shape = [word.count(i) for i in range(max(word)+1)]
    gaps = [[{0: 1}] + [{} for _ in range(a-b)]
            for a, b in zip(shape, shape[1:] + [0])]
    equations = []

    def combine(p, q, x, sign):
        out = p.copy()
        for m, c in q.items():
            if (m//x) % 8 < 2:
                u = m + x
                out[u] = out.get(u, 0) + sign*c
                if not out[u]:
                    del out[u]
        return out

    for i, x in zip(word, xs):
        old = gaps[i]
        assert len(old) > 1
        q = [old[0]]
        for coeff in old[1:]:
            q.append(combine(coeff, q[-1], x, 1))
        remainder = q.pop()
        if remainder:
            equations.append(remainder)
        gaps[i] = q
        if i:
            old = gaps[i-1] + [{}]
            gaps[i-1] = [old[0]] + [combine(b, a, x, -1)
                                      for a, b in zip(old, old[1:])]
    assert all(len(g) == 1 for g in gaps)
    return equations


def verify(word, proof):
    # Use octal digits for the exponents. The top bit in each digit is
    # a borrow or overflow flag. Legal terms have digits at most two.
    xs = [8**i for i in range(len(word))]
    ones = sum(xs)
    flags = 4*ones
    equations = generate(word, xs)
    heads = [3*x for x in xs]
    tails = [{} for _ in heads]
    pivots = Counter()
    total = 0
    maxcoeff = 0

    for i, j in proof:
        step = len(heads)
        pending = []
        row = {}

        def add(f, shift, multiple):
            for m, a in f.items():
                u = m + shift
                # Before truncation a digit is at most 2 + 3 = 5.
                # A digit of at least three makes this term a cube multiple.
                if (u + ones) & flags:
                    continue
                if u not in row:
                    heappush(pending, -u)
                row[u] = row.get(u, 0) + multiple*a

        if j == -1:
            assert 0 <= i < len(equations)
            add(equations[i], 0, 1)
        else:
            assert 0 <= j < i < step
            join = sum(x*max((heads[i]//x) % 8, (heads[j]//x) % 8)
                       for x in xs)
            add(tails[i], join - heads[i], 1)
            add(tails[j], join - heads[j], -1)

        remainder = {}
        while pending:
            m = -heappop(pending)
            c = row.pop(m)
            if not c:
                continue
            for k, h in enumerate(heads):
                # At the first underflow the octal digit is 5, 6 or 7.
                # With no underflow the difference digits are at most two.
                if not ((m - h) & flags):
                    add(tails[k], m - h, -c)
                    total += 1
                    break
            else:
                remainder[m] = c
        assert remainder
        h = max(remainder)
        pivot = remainder.pop(h)
        pivots[pivot] += 1
        assert abs(pivot) == 1
        heads.append(h)
        tails.append({m: c*pivot for m, c in remainder.items()})
        maxcoeff = max(maxcoeff, max((abs(c) for c in tails[-1].values()), default=0))
    assert (len(heads), len(equations), total, maxcoeff) == (213, 16, 146847, 62)
    assert pivots == Counter({1: 105, -1: 90})
    print("heads", len(heads), "equations", len(equations), "reductions", total,
          "pivots", sorted(pivots.items()), "largest stored tail coefficient", maxcoeff)
    return heads


def complements(heads):
    """Enumerate the complement of the monomial ideal by tuple tests.
    This part does not use packed integer arithmetic for divisibility."""
    by_last = [[] for _ in WORD]
    for h in heads:
        a = tuple((h >> (3*i)) & 7 for i in range(N))
        assert 0 < max(a) <= 3
        last = max(i for i, t in enumerate(a) if t)
        by_last[last].append([(i, t) for i, t in enumerate(a) if t])

    def visit(x):
        j = len(x)
        if j == N:
            yield x
            return
        for t in range(R):
            y = x + (t,)
            if any(all(y[i] >= a for i, a in monomial) for monomial in by_last[j]):
                break
            yield from visit(y)

    return set(visit(()))


def main():
    if not __debug__:
        raise RuntimeError("The certificate requires assertions")
    assert SHAPE == tuple(WORD.count(i) for i in (0, 1))
    generic_set, corrected = generic()
    trace = Path(__file__).with_suffix(".trace").read_text().splitlines()
    proof = [tuple(map(int, line.split())) for line in trace]
    assert len(proof) == 195
    standard = complements(verify(WORD, proof))
    assert standard == corrected
    for title, basis in (("generic lex", generic_set), ("corrected", standard)):
        table = Counter(map(sum, basis))
        print(title, len(basis), sum(map(sum, basis)),
              [table[d] for d in range(max(table)+1)])


if __name__ == "__main__":
    main()
