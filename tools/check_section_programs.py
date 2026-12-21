"""Small exact certificates for the finite program. Uses only the standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

stats = Counter()


def law(weights):
    total = sum(weights)
    return tuple(F(w, total) for w in weights)


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), F(0))


def program(rows, reward):
    """Primal and dual certificates by exact simplex with Bland's pivot rule."""
    n, m = len(reward), len(rows)
    table = [list(row) + [F(i == j) for j in range(m)] + [F(1)]
             for i, row in enumerate(rows)]
    table.append([-w for w in reward] + [F(0)] * (m+1))
    base = list(range(n, n+m))
    while True:
        entering = next((j for j, c in enumerate(table[-1][:-1]) if c < 0), None)
        if entering is None:
            break
        _, _, leaving = min((row[-1]/row[entering], base[i], i)
                            for i, row in enumerate(table[:-1]) if row[entering] > 0)
        row = table[leaving]
        row = [x/row[entering] for x in row]
        for i, old in enumerate(table):
            if i != leaving and old[entering]:
                table[i] = [x - old[entering]*y for x, y in zip(old, row)]
        table[leaving] = row
        base[leaving] = entering
        stats["pivots"] += 1

    primal = [F(0)]*n
    for i, j in enumerate(base):
        if j < n:
            primal[j] = table[i][-1]
    dual = table[-1][n:-1]
    assert min(primal + dual) >= 0
    assert all(dot(r, primal) <= 1 for r in rows)
    assert all(dot(c, dual) >= w for c, w in zip(zip(*rows), reward))
    value = dot(reward, primal)
    assert value == sum(dual) == table[-1][-1]
    joint = [[u*w*t for u, w in zip(primal, r)] for r, t in zip(rows, dual)]
    assert [sum(r) for r in joint] == dual
    assert [sum(c) for c in zip(*joint)] == [p*u for p, u in zip(reward, primal)]
    stats["dual certificates"] += 1
    return value


def finite(q, a, weights, n):
    b = tuple(x/a for x in q)
    alphabet = range(len(q))
    actual = dict(zip(product(alphabet, repeat=n), weights))
    assert len(actual) == len(q)**n and sum(actual.values()) == 1
    active = [i for i in alphabet if b[i] <= 1]
    words = list(product(active, repeat=n))
    faces = list(product([-1]+active, repeat=n))
    rows = [[prod((b[i] if v == -1 else F(v == i)
                   for v, i in zip(face, x)), start=F(1)) for x in words]
            for face in faces]
    reward = [actual[x] for x in words]
    value = program(rows, reward)

    if len(words) <= 9:
        best = F(0)
        for s in product((0, 1), repeat=len(words)):
            if all(dot(row, s) <= 1 for row in rows):
                best = max(best, dot(reward, s))
            stats["integral candidates"] += 1
        assert best <= value
        if all(v == 0 or v >= 1 for v in b):
            assert best == value
        if n == 3 and q == (F(1,2),)*2 and a == F(7,10):
            print("Binary three-coordinate example, integral", best, "fractional", value)

    levels = [sum(0 < b[i] < 1 for i in x) for x in words]
    for face, row in zip(faces, rows):
        for x, k, w in zip(words, levels, row):
            if w == 0:
                continue
            enlarged = tuple(-1 if b[i] == 1 else v for v, i in zip(face, x))
            row2 = rows[faces.index(enlarged)]
            assert all(t == 0 or t == u for t, u in zip(row, row2))
            j = sum(v == -1 and 0 < b[i] < 1 for v, i in zip(face, x))
            for y, l, u in zip(words, levels, row2):
                if l == k and u > 0:
                    assert sum(v == -1 and 0 < b[i] < 1
                               for v, i in zip(enlarged, y)) == j
                    stats["common-level contributions"] += 1
    return value



def reports(n, u):
    """Independent ready-state tiles, including the last cut through a pair."""
    if n == 0:
        yield (), F(1)
        return
    if u < 1:
        for z, p in reports(n-1, u):
            yield (-1,)+z, (1-u)*p
    if u:
        if n == 1:
            yield (1,), u
        else:
            for z, p in reports(n-2, u):
                yield (1, 0)+z, u*p


def matrix_test(word):
    # h=3, b=1, v=(1,1,0)/sqrt(2) and a=3/4 > cos(pi/4).
    paths = 0
    for i in (0, 1):
        current = i
        for x in word:
            current += 2*x-1
            if not 0 <= current < 3:
                break
        else:
            paths += current in (0, 1)
    return F(paths, 2)


def markov():
    a = F(3, 4)
    q = law([1, 1])
    for n in range(1, 8):
        words = list(product((0, 1), repeat=n))
        test = [matrix_test(x) for x in words]
        for face in product((-1, 0, 1), repeat=n):
            val = sum(weight for x, weight in zip(words, test)
                      if all(c == -1 or c == i for i, c in zip(x, face)))
            assert val <= (2*a)**face.count(-1)
            stats["matrix restrictions"] += 1
        for u in (F(0), F(1, 5), F(1, 2), F(4, 5)):
            actual = Counter()
            tile_bound = F(0)
            for z, p in reports(n, u):
                tile_bound += p * a**z.count(-1)
                for x in product(*[(0, 1) if i == -1 else (i,) for i in z]):
                    actual[x] += p / (2**z.count(-1))
            for x in words:
                plus = (1+u)/2 if x[0] else (1-u)/2
                prob = plus * prod((1-u)/2 if x[i] == x[i-1] else (1+u)/2
                                   for i in range(1, n))
                assert actual[x] == prob
                stats["exact Markov word probabilities"] += 1
            if n <= 4:
                value = program(
                    [[(1/(2*a))**face.count(-1) if all(c == -1 or c == i
                       for i, c in zip(x, face)) else F(0) for x in words]
                     for face in product((-1, 0, 1), repeat=n)],
                    [actual[x] for x in words])
                assert dot([actual[x] for x in words], test) <= value <= tile_bound
                stats["Markov LP sandwiches"] += 1


def check():
    markov()
    for raw, a in [([1, 1], F(7,10)), ([1, 1], F(1,2)), ([3, 1], F(3,4)),
                   ([3, 1], F(2,3)), ([2, 1, 1], F(1,2)), ([1, 1, 0], F(1,2)),
                   ([3, 2, 1, 0], F(1,3)), ([3, 3, 2, 1, 0], F(1,3))]:
        q = law(raw)
        p = law(range(1, len(raw)+1))
        p2 = law([i*i for i in range(len(raw), 0, -1)])
        qactive = sum(x for x in q if x <= a)
        assert finite(q, a, q, 1) == min(a, qactive)
        left = finite(q, a, p, 1)
        right = finite(q, a, p2, 1)
        joint = tuple(x*y for x, y in product(p, p2))
        assert finite(q, a, joint, 2) == left * right
        stats["exact product equalities"] += 1
        dependent = law([1+(3*i+j*j)%7 for i, j in product(range(len(q)), repeat=2)])
        finite(q, a, dependent, 2)
    p = law([F(1,3)**abs(sum(x)-1) for x in product((0,1), repeat=3)])
    finite(law([1,1]), F(7,10), p, 3)
    for name, count in sorted(stats.items()):
        print(name, count)


if __name__ == "__main__":
    check()
