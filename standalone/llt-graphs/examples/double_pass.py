"""Finite checks for the two-slot correction. Python 3 and NumPy.

We solve for a single common witness and every alternating entry at once.
The comparison counts actual color pairs, including the rollover at full
string length. The separate monomial test uses none of the slot formulas.
"""
from collections import Counter
from itertools import combinations, product
import numpy as np

P = 10007


def eye(n):
    return np.eye(n, dtype=np.int64)


def zeros(n, m):
    return np.zeros((n, m), dtype=np.int64)


def null_space(rows):
    mat = rows.copy() % P
    width = mat.shape[1]
    pivots = []
    for j in range(width):
        i = len(pivots)
        nonzero = np.flatnonzero(mat[i:, j])
        if not len(nonzero):
            continue
        k = i + nonzero[0]
        mat[[i, k]] = mat[[k, i]]
        row = mat[i] * pow(int(mat[i, j]), -1, P) % P
        active = np.flatnonzero(mat[:, j])
        mat[active] = (mat[active] - mat[active, j, None] * row) % P
        mat[i] = row
        pivots.append(j)
    free = sorted(set(range(width)) - set(pivots))
    basis = eye(width)[:, free]
    basis[pivots] = -mat[:len(pivots), free] % P
    return basis, free


def quotient(*images):
    lift, free = null_space(np.hstack(images).T)
    return lift.T, free


def powers(op, r):
    out = [eye(len(op))]
    for _ in range(r):
        out.append(out[-1] @ op % P)
    assert not out[-1].any()
    return out


def enter(r, length):
    if not length:
        return zeros(1, 1), eye(1)
    n = length
    h = min(n, r-1)
    x = zeros(2*n + h, 2*n + h)
    x[1:n, :n-1] = eye(n-1)
    x[2*n:, :h] = eye(h)
    s = eye(2*n + h)
    s[:2*n] = s[np.r_[n:2*n, 0:n]]
    return x, s


def advance(r, x, s):
    y = s @ x @ s % P
    n = len(x)
    a, b = powers(x, r)[-2], powers(y, r)[-2]
    qx, ix = quotient(a)
    qy, iy = quotient(b)
    qs, _ = quotient(a, b, eye(n) - s)
    m = len(qx)
    assert m == len(qy)
    total = n + 2*m + len(qs)
    keep = slice(0, n)
    first = slice(n, n+m)
    second = slice(n+m, n+2*m)
    both = slice(n+2*m, total)
    u = zeros(total, total)
    u[keep, keep] = x
    u[first, keep] = qx
    u[second, second] = qy @ x[:, iy] % P
    u[both, second] = qs[:, iy]
    swap = zeros(total, total)
    swap[keep, keep] = s
    swap[first, second] = qx @ s[:, iy] % P
    swap[second, first] = qy @ s[:, ix] % P
    swap[both, both] = eye(len(qs))
    return u, swap, u[n+m:, n+m:]


def chains(r, x, ys, s, b):
    """Unknowns are the initial entry and the common witness."""
    n = len(x)
    row = np.hstack([eye(n), zeros(n, n)])
    equations = []
    for j in range(b, r):
        equations.append((s + eye(n)) @ row % P)
        row = x @ row % P
        row[:, n:] -= ys[j]
    equations.append(row)
    return null_space(np.vstack(equations))[0][:n]


class Colors:
    def __init__(self, r, length):
        self.d = zeros(r, r)
        self.g = zeros(r, 1)
        if length == 0:
            self.d[-1, -1] = self.g[-1, 0] = 1
        for c in range(r-length, r):
            self.d[c-1, -1] += 1
            self.d[-1, c-1] += 1
            if c == 0:
                self.g[-1, 0] += 1
            else:
                self.d[-1, -1] += 1
                self.g[-1, 0] += 1

    def ordered(self, a, b):
        return self.d[-a:, -b:].sum() if a and b else 0

    def symmetric(self, a):
        if not a:
            return 0
        return self.g[-a:].sum() + np.triu(self.d[-a:, -a:], 1).sum()

    def advance(self):
        d, g = self.d, self.g
        r = len(d)
        out, sym = zeros(r, r), zeros(r, 1)
        out[:-1, :-1] = d[1:, 1:]
        out[-1, :-1] = d[:, 1:].sum(axis=0)
        out[:-1, -1] = d[1:, :].sum(axis=1)
        out[-1, -1] = d[0, 0] + 2*d[0, 1:].sum() + self.symmetric(r-1)
        sym[-1, 0] = self.symmetric(r)
        sym[:-1] = g[1:]
        drop = [self.symmetric(r-1) + d[0, 1:].sum() + (d[1-a:, 1:].sum() if a > 1 else 0)
                for a in range(1, r+1)]
        self.d, self.g = out, sym
        return drop


def check_slots():
    log = Counter()
    for r in range(2, 9):
        for length in range(r+1):
            x, s = enter(r, length)
            colors = Colors(r, length)
            for step in range(6):
                n = len(x)
                if n > 175:
                    break
                log["states"] += 1
                log["max"] = max(n, log["max"])
                y = s @ x @ s % P
                assert np.array_equal(s @ s % P, eye(n))
                assert np.array_equal(x @ y % P, y @ x % P)
                xs, ys = powers(x, r), powers(y, r)
                for b in range(1, r+1):
                    g = len(quotient(xs[b], ys[b], s-eye(n))[0])
                    assert g == colors.symmetric(b)
                    ch = chains(r, x, ys, s, b)
                    for a in range(1, b+1):
                        actual = len(quotient(xs[a], ys[b])[0])
                        net = len(quotient(xs[a], ys[b], ch)[0])
                        assert net == colors.ordered(a, b), (r, length, step, a, b)
                        assert a <= b < r or actual == net
                        log["pairs"] += 1
                        log["nonzero"] += actual > net
                        log["largest"] = max(log["largest"], actual-net)
                        if not step and length:
                            assert actual - net == (b <= length < r)
                            assert net == (min(a-1, length) + min(b-1, length)
                                           + length + (length == r))
                x, s, drop = advance(r, x, s)
                dims = colors.advance()
                for j, op in enumerate(powers(drop, r)[1:]):
                    assert len(quotient(op)[0]) == dims[j]
                    log["drops"] += 1
    print("two slots", sorted(log.items()))


def monomials(p, cuts, start=0):
    if not any(cuts):
        yield ()
        return
    i = next(k for k, value in enumerate(cuts) if value)
    for j in range(i+1, p):
        if not cuts[j-1]:
            break
        label = p*i+j
        if label < start:
            continue
        reduced = tuple(v-int(i <= k < j) for k, v in enumerate(cuts))
        for tail in monomials(p, reduced, label):
            yield (label,) + tail


def sparse_rank(relations):
    pivots = {}
    for row in relations:
        while row:
            lead = max(row)
            if lead in pivots:
                factor = row[lead]
                for key, value in pivots[lead].items():
                    coeff = (row.get(key, 0) - factor*value) % P
                    if coeff:
                        row[key] = coeff
                    else:
                        row.pop(key, None)
            else:
                factor = pow(row[lead], -1, P)
                pivots[lead] = {key: value*factor % P for key, value in row.items()}
                break
    return len(pivots)


def relations(p, r, cuts):
    for i in range(p-r):
        for j in range(i+r, p):
            reduced = tuple(v-int(i <= k < j) for k, v in enumerate(cuts))
            if min(reduced) < 0:
                continue
            paths = []
            for mid in combinations(range(i+1, j), r-1):
                path = (i,) + mid + (j,)
                paths.append(tuple(p*s+t for s, t in zip(path, path[1:])))
            for tail in monomials(p, reduced):
                yield {tuple(sorted(path+tail)): 1 for path in paths}


def check_matrices():
    checks = 0
    largest = 0
    for p in range(2, 9):
        for cuts in product((1, 2), repeat=p-1):
            mons = list(monomials(p, cuts))
            assert len(set(mons)) == len(mons)
            largest = max(largest, len(mons))
            lengths = [set(i % p - i // p for i in m) for m in mons]
            for r in range(1, p+1):
                free = sum(all(i % r for i in values) for values in lengths)
                actual = len(mons) - sparse_rank(relations(p, r, cuts))
                assert free == actual, (r, cuts, actual, free)
                checks += 1
    print("entry quotients", checks, "largest monomial space", largest)


if __name__ == "__main__":
    check_slots()
    check_matrices()
