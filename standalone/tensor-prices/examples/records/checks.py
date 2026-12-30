"""Independent verification of short order-three, four and five witnesses.
All permutations are by images, from the positive row to the negative row.
The two lists at position i are (x_i,y_i) and (x_i,y_{tau i}).
"""

from collections import Counter


def rank(rows, p):
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                u = pow(row[i], -1, p)
                pivots[i] = [(z * u) % p for z in row]
                break
            row = [(x - y * row[i]) % p for x, y in zip(row, pivots[i])]
    return len(pivots)


def verify(p, L, J, tau, perms, x, y):
    h = len(tau)
    assert len(perms) == len(J)

    def digits(t):
        return tuple(map(int, t))

    def read(s):
        words = tuple(digits(t) for t in s.split())
        assert len(words) == h and all(len(t) == 3 for t in words)
        return words

    x, y = read(x), read(y)
    tau = digits(tau)
    assert sorted(tau) == list(range(h))
    assert x[0] == y[0] == (0, 0, 0)

    def check(v, rows):
        M = []
        for t, perm in zip(J, rows):
            assert sorted(perm) == list(range(h))
            for i, j in enumerate(perm):
                r = [
                    (pow(t, n, p) * (int(i == s) - int(j == s))) % p
                    for s in range(1, h)
                    for n in range(3)
                ]
                assert (
                    sum((v[i][n] - v[j][n]) * pow(t, n, p) for n in range(3)) % p == 0
                )
                M.append(r)
        r = rank(M, p)
        assert r == 3 * (h - 1) - 1
        return r

    rx = check(x, list(map(digits, perms)))
    ry = check(y, [[tau[i] for i in digits(perm)] for perm in perms])
    print("p,h,ranks", p, h, rx, ry)
    delta = (
        sum((x[i][1] + y[i][1]) ** 2 - (x[i][1] + y[tau[i]][1]) ** 2 for i in range(h))
        % p
    )
    assert delta
    print("signed quadratic discrepancy", delta)
    totals = Counter()
    for u in range(1, p):
        counts = Counter()
        for i in range(h):
            for sg, j in [(1, i), (-1, tau[i])]:
                a = [(x[i][n] + u * y[j][n]) % p for n in range(3)]
                q = a[L.index(1)]
                coset = tuple((v - q * b) % p for v, b in zip(a, L))
                counts[coset] += sg
        local = Counter(counts.values())
        print("ratio", u, sorted((s, v) for s, v in local.items() if s))
        totals += local
    re = sum(([1, 0, -1, 0][s % 4] - 1) * v for s, v in totals.items())
    im = sum([0, 1, 0, -1][s % 4] * v for s, v in totals.items())
    assert (delta, re, im) == {3: (1, -24, -2), 4: (5, -44, 2), 5: (1, -56, 4)}[h]
    assert im and abs(im) * (p - 1) < p**4 + re * (p - 1)
    print("real and imaginary increments", re, im)


if __name__ == "__main__":
    verify(
        5,
        (3, 0, 1),
        range(5),
        "120",
        "201 012 102 021 210".split(),
        "000 043 022",
        "000 244 442",
    )
    verify(
        7,
        (0, 1, 0),
        range(1, 7),
        "1230",
        "0312 1023 0321 3210 3102 2103".split(),
        "000 320 462 651",
        "000 331 254 561",
    )
    verify(
        7,
        (4, 0, 1),
        range(7),
        "12340",
        "10432 04321 32104 20143 04231 41023 43210".split(),
        "000 024 252 504 231",
        "000 563 010 446 431",
    )
