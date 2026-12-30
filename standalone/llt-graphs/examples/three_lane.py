"""Independent checks of the cubic deletion rule, using only Python.

Row indices are zero-based. The word is read in deletion order. Use
--large to include tests with longer sides and more rows.
"""
from collections import Counter
from functools import cache
from itertools import combinations
import argparse
import random


def words(heights):
    if not any(heights):
        yield ()
    for i, (a, b) in enumerate(zip(heights, heights[1:] + (0,))):
        if a > b:
            later = heights[:i] + (a-1,) + heights[i+1:]
            for tail in words(later):
                yield (i,) + tail


def parts(n, width):
    if n == 0:
        yield ()
    for a in range(1, min(n, width)+1):
        for p in parts(n-a, a):
            yield (a,) + p


def history(word):
    h = [0] * (max(word)+2)
    states = [tuple(h)]
    for i in reversed(word):
        h[i] += 1
        assert i == 0 or h[i-1] >= h[i]
        states.append(tuple(h))
    states.reverse()
    assert states[0][1] <= 3
    return states


def length(h, a):
    p, j = a
    return 3*p + h[j]


def transition(h, i, window, k):
    """Return the exact window for one more deletion in front of a tail.
    Each anchor is (power of Z, short row); the final row denotes 1.
    """
    low, high = window
    m = len(h)-1
    n = h[0]
    if i == 0:
        d = n-1-length(h, low)
        e = length(h, high)-(n-1)
        if min(d, e) < 0:
            return None
        a, j = low
        b, l = high
        extra = int(k == 0)
        lower = [(0, 1), low, (b-e, l)]
        upper = [(n, m), (b+extra, l), (a+d+extra, j)]
        if k == 2:
            lower.append((a+1, j))
    else:
        slots = h[i] - h[i+1]
        if k >= slots:
            return None
        a = low[0] if low[1] == i else 0
        b = high[0] if high[1] == i else n
        d = 3*b+h[i]-1-n
        e = n-(3*a+h[i]-1)
        if min(d, e) < 0:
            return None
        j = i+1 if k == 0 else i
        lower = [(0, 1), (a, j), (b-d, j)]
        upper = [(n, m), (b, i), (a+e, i)]
        if slots == k+1:
            upper.append((b, i+1))
        if low[1] != i:
            lower.append(low)
        if high[1] != i:
            upper.append(high)
    lo = max(lower, key=lambda u: length(h, u))
    hi = min(upper, key=lambda u: length(h, u))
    if length(h, lo) <= n <= length(h, hi):
        return lo, hi
    return None


def via_windows(word, explicit=False):
    shapes = history(word)
    final = ((0, 1), (0, len(shapes[-1])-1))
    states = {(final, 0): 1}
    for t in reversed(range(len(word))):
        nxt = Counter()
        windows = {bounds for bounds, _ in states}
        moves = {w: [transition(shapes[t], word[t], w, k) for k in range(3)] for w in windows}
        for (bounds, tail), count in states.items():
            for k, new in enumerate(moves[bounds]):
                if new is not None:
                    val = 3*tail+k if explicit else tail+k
                    nxt[new, val] += count
        states = nxt
    out = Counter()
    for (_, tail), count in states.items():
        out[tail] += count
    return out


def coloured(word):
    """Use the entire colour tree. Output base-three encodings of H."""
    def start(a):
        return tuple((a+2-i)//3 for i in range(3))

    @cache
    def go(t, state):
        if t == len(word):
            return {0}
        row = word[t]
        tails = Counter()
        for c in range(3):
            if state[row][c] > state[row+1][c]:
                branch = [list(u) for u in state]
                branch[row][c] -= 1
                tails.update(go(t+1, tuple(map(tuple, branch))))
        return {3*tail+k for tail, m in tails.items() for k in range(m)}

    ans = go(0, tuple(map(start, history(word)[0])))
    go.cache_clear()
    return ans


def count(word):
    """No exponent test. Only the ordinary, three-colour corner rule."""
    initial = tuple(tuple((a+2-i)//3 for a in history(word)[0]) for i in range(3))
    now = Counter({initial: 1})
    for row in word:
        nxt = Counter()
        for s, ways in now.items():
            for c, u in enumerate(s):
                if u[row] > u[row+1]:
                    v = u[:row] + (u[row]-1,) + u[row+1:]
                    nxt[tuple(sorted(s[:c] + (v,) + s[c+1:]))] += ways
        now = nxt
    return sum(now.values())


def equations(word):
    """Elementary symmetric equations of each row and each crossing.
    Variables are already truncated at exponent three.
    """
    rows = [tuple(j for j, a in enumerate(word) if a == i) for i in range(max(word)+1)]
    generators = {(r, 0) for r in rows}
    for t, i in enumerate(word):
        if i > 0:
            u = tuple(j for j in rows[i-1] if j > t)
            v = tuple(j for j in rows[i] if j >= t)
            assert len(u) >= len(v)
            generators.add((u + tuple(j for j in rows[i] if j < t), len(u)-len(v)))
    for slots, bound in sorted(generators):
        for d in range(bound+1, len(slots)+1):
            yield [sum(3**i for i in sub) for sub in combinations(slots, d)]


def direct(word, prime=10007):
    """Independently reduce the homogeneous relation spaces over a prime field.
    Multiply every generator by every surviving monomial, with no S-pair test.
    """
    n = len(word)
    universe = set(range(3**n))
    mult = []
    for a in range(3**n):
        forbidden = sum(1 << i for i in range(n) if (a // 3**i) % 3 == 2)
        mult.append((a, forbidden))
    pivots = {}
    for eq in equations(word):
        masks = [(m, sum(1 << i for i in range(n) if (m // 3**i) % 3)) for m in eq]
        for a, bad in mult:
            row = {a+m: 1 for m, mask in masks if not bad & mask}
            while row:
                p = max(row)
                if p not in pivots:
                    scale = pow(row.pop(p), -1, prime)
                    pivots[p] = {m: (x*scale) % prime for m, x in row.items()}
                    break
                coeff = row.pop(p)
                for m, x in pivots[p].items():
                    y = (row.get(m, 0) - coeff*x) % prime
                    if y:
                        row[m] = y
                    else:
                        row.pop(m, None)
    return universe.difference(pivots)


def sample(shape, rng):
    h = list(shape)
    result = []
    while any(h):
        i = rng.choice([j for j, (a,b) in enumerate(zip(h, h[1:]+[0])) if a > b])
        result.append(i)
        h[i] -= 1
    return tuple(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    parser.add_argument("--until", type=int, default=8)
    parser.add_argument("--direct", type=int, default=6)
    args = parser.parse_args()
    for n in range(1, args.until+1):
        tested = 0
        total = 0
        for shape in parts(n, n):
            if len(shape) > 1 and shape[1] > 3:
                continue
            for w in words(shape):
                h = coloured(w)
                assert via_windows(w, True) == Counter(h), (shape, w)
                if n <= args.direct:
                    basis = direct(w)
                    assert h == basis, (shape, w, h ^ basis)
                tested += 1
                total += len(h)
        print(n, tested, total, "direct" if n <= args.direct else "tree")
    if args.large:
        rng = random.Random(2985)
        for shape in ((11,3,3,2,1), (21,3,2,2,2,1,1), (41,)+(3,)*8+(1,)*5,
                      (105,)+(3,)*11+(2,)*14+(1,)*8):
            for _ in range(3):
                w = sample(shape, rng)
                a = via_windows(w)
                b = count(w)
                assert sum(a.values()) == b and min(a) == 0
                print("n, degree, count", len(w), max(a), b)


if __name__ == "__main__":
    main()
