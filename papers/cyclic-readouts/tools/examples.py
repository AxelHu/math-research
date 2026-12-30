"""Finite checks for Cancelling words for cyclic readouts. Python 3.10+."""

from collections import Counter
from itertools import product


def rows(q, d):
    return list(product(range(q), repeat=d))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def plus(x, y, q=4):
    return tuple((a + b) % q for a, b in zip(x, y, strict=True))


def times(a, x, q=4):
    return tuple(a * t % q for t in x)


def mixed_orders():
    # The differences used in (3.2), with all their translates.
    points = rows(9, 2)
    maps = [(9, (1, 0)), (9, (0, 1)), (3, (1, 1)), (3, (1, -1))]
    directions = [(b, -a) for _, (a, b) in maps]
    products = [directions]
    for j in range(1, len(maps)):
        products.append(directions[:j - 1] + [times(maps[j][0], directions[j - 1], 9)])
    basis = {}
    for steps in products:
        for q, column in maps:
            assert any(dot(v, column) % q == 0 for v in steps)
        for base in points:
            values = Counter({base: 1})
            for step in steps:
                translated = Counter({plus(x, step, 9): n for x, n in values.items()})
                translated.subtract(values)
                values = translated
            vector = [values[x] % 3 for x in points]
            for i in range(len(points)):
                factor = vector[i]
                if not factor:
                    continue
                if i not in basis:
                    basis[i] = [(a * factor) % 3 for a in vector]
                    break
                vector = [(a - factor * b) % 3
                          for a, b in zip(vector, basis[i], strict=True)]
    expected = len(points) - 1 - sum(q - 1 for q, _ in maps)
    assert len(basis) == expected == 60
    print("Mixed orders 9, 9, 3, 3. Dimension of differences over F_3 =", expected)


def reduces(word):
    stack = []
    for letter, sign in word:
        if stack and stack[-1] == (letter, -sign):
            stack.pop()
        else:
            stack.append((letter, sign))
    return not stack


def order_four_columns(d):
    return [x for x in rows(4, d) if any(a % 2 for a in x) and x < times(-1, x)]


def reflections():
    points = rows(4, 2)
    columns = order_four_columns(2)
    assert len(columns) == 6
    for missing in columns:
        y = next(x for x in points if dot(x, missing) % 4 == 1)
        v = times(2, y)
        a = (missing[1], -missing[0])
        for t in (0, 1):
            word = []
            for j in range(4):
                word.append((plus(times(t, y), times(j, a)), 1))
                word.append((plus(times(t, y), plus(v, times(-j, a))), -1))
            for col in columns:
                projection = [(dot(col, x) % 4, s) for x, s in word]
                assert reduces(projection) == (col != missing)
            counts = Counter()
            for x, s in word:
                counts[x] += s
            for x in points:
                assert counts[x] == (1, 0, -1, 0)[(dot(missing, x) - t) % 4]
    print("Reflection words verified for all six choices of omitted column.")


def parity(x):
    return times(1, x, 2)


def block_checks():
    points = rows(4, 3)
    directions = rows(2, 3)[1:]
    columns = order_four_columns(3)
    assert len(columns) == 28
    cases = 0
    for missing in columns:
        nu = parity(missing)
        retained = [c for c in columns if parity(c) != nu]
        assert len(retained) == 24
        witness = {x: (1, -1, 0, 0)[dot(missing, x) % 4] for x in points}
        masses = Counter()
        for x, n in witness.items():
            masses[parity(x)] += n
        for mu in rows(2, 3):
            assert masses[mu] == 4 * (-1) ** dot(nu, mu)
        for c in retained:
            values = Counter()
            for x, n in witness.items():
                values[dot(c, x) % 4] += n
            assert not any(values.values())
        for lam in directions:
            if lam == nu:
                continue
            y, t = [x for x in directions if dot(x, nu) % 2 and dot(x, lam) % 2]
            block = [times(dot(y, c), c) for c in retained if parity(c) == lam]
            assert len(set(block)) == 4
            assert all(dot(y, c) % 4 == 1 for c in block)
            for bit in (0, 1):
                masks = {tuple(dot(c, x) % 4 // 2 for c in block)
                         for x in points if dot(x, lam) % 2 == bit}
                assert masks == {m for m in rows(2, 4) if sum(m) % 2 == 0}
            # These are the only simultaneous active coordinates of
            # the two increments. Check the other isolating commutators
            # in the free group with the zero letter killed.
            for c in retained:
                active = dot(c, y) % 2 and dot(c, t) % 2
                assert bool(active) == (parity(c) == lam)
                for base in [(0, 0, 0), y]:
                    u = dot(c, plus(base, times(2, t))) % 4
                    v = dot(c, base) % 4
                    w = dot(c, y) % 4
                    signed = [u, -v, w, v, -u, -w]
                    word = [(abs(i), 1 if i > 0 else -1) for i in signed if i]
                    assert reduces(word) == (parity(c) != lam)
            cases += 1
    assert cases == 168
    print("All 28 witnesses balanced. Block and commutator checks =", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This check needs Python assertions.")
    mixed_orders()
    reflections()
    block_checks()
