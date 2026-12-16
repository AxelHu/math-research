"""Count orbits and check the per-shard counts emitted on stderr."""

from pathlib import Path
from sys import argv
from collections import Counter


def fixed(P, a):
    assert sorted(P) == list(range(10))
    seen = set()
    n = 0
    for i in range(10):
        if i in seen:
            continue
        j = i
        m = 0
        while j not in seen:
            seen.add(j)
            j = P[j]
            m += 1
        assert i == j
        n += int(pow(a, m, 7) == 1)
    return 7**n


with open(argv[1]) as f:
    it = iter(f)
    for i in range(int(next(it))):
        next(it)
    expected = {}
    for j in (34, 35):
        t, n = map(int, next(it).split())
        assert j == t
        for i in range(36):
            next(it)
        for r in range(n):
            x, y, z, u, *v = map(int, next(it).split())
            assert len(v) == 20
            tot = 0
            for i in range(u):
                *P, a = map(int, next(it).split())
                tot += fixed(P, a)
            assert tot % u == 0
            expected[j, r] = tot // u
        print(j, n, sum(v for (h, r), v in expected.items() if h == j))
    assert not f.read().strip()
if len(argv) > 2:
    got = Counter()
    reciprocals = Counter()
    passed = Counter()
    for name in argv[2:]:
        for s in Path(name).read_text().splitlines():
            if s.startswith("done "):
                j, r, n, t, u = map(int, s.split()[1:6])
                got[j, r] += n
                reciprocals[j] += t
                passed[j] += u
    assert got == expected
    for j in (34, 35):
        print(j, "reciprocal", reciprocals[j], "Frob", passed[j])
