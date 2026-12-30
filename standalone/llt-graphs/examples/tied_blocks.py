"""Tests of block transfer with repeated colors. Arithmetic modulo 10007."""
from collections import Counter
from itertools import product
import numpy as np
from double_pass import P, eye, zeros, powers, null_space, quotient


def rank(mat):
    return mat.shape[1] - len(null_space(mat)[1])


def h(xs, ys, b):
    return sum(xs[i] @ ys[b-1-i] % P for i in range(b)) % P


def inputs(r, kind, length=0):
    """X, swap, real-position projection and the colored table on E.

    The extra color r denotes a new position.
    """
    table, diag = zeros(r+1, r+1), zeros(r+1, 1)
    if kind in ("row", "column"):
        table[r, r] = 1
        diag[r, 0] = int(kind == "row")
        sign = 1 if kind == "row" else -1
        return (zeros(1, 1), sign*eye(1), zeros(1, 1)), (table, diag)
    assert kind == "string"
    n = length
    x = zeros(2*n, 2*n)
    x[1:n, :n-1] = eye(n-1)
    sw = eye(2*n)[np.r_[n:2*n, 0:n]]
    proj = zeros(2*n, 2*n)
    proj[:n, :n] = eye(n)
    table[r-n:r, r] = table[r, r-n:r] = 1
    return (x, sw, proj), (table, diag)


def source(r, s, data):
    x, sw, real = data
    n = len(x)
    y = sw @ x @ sw % P
    real2 = sw @ real @ sw % P
    xs, ys = powers(x, r), powers(y, r)
    width = min(r, s+1)
    layout = {}
    size = 0
    for i, j in product(range(width), repeat=2):
        rels = [zeros(n, 0)]
        if i == s:
            rels += [eye(n)-real, xs[r-s]]
        if j == s:
            rels += [eye(n)-real2, ys[r-s]]
        proj, idx = quotient(*rels)
        layout[i, j] = (slice(size, size+len(proj)), proj, idx)
        size += len(proj)
    t = zeros(size, size)
    swap = zeros(size, size)
    for (i, j), (w, _, idx) in layout.items():
        w1, p, _ = layout[j, i]
        swap[w1, w] = p @ sw[:, idx] % P
        if i == s:
            t[w, w] = layout[i, j][1] @ x[:, idx] % P
        elif i+1 < width:
            w2, q, _ = layout[i+1, j]
            t[w2, w] = q[:, idx]
    # Drop terms killed by f_1 f_2 before multiplying by these factors.
    d = null_space(sw + eye(n))[0]
    f1 = (eye(n)-real-x, real)
    f2 = (eye(n)-real2-y, real2)
    rows = max(0, min(s, 2*r-s))
    k = d.shape[1]
    rel = zeros(size, k*rows)
    for a, b in product(range(2), repeat=2):
        v = (f1[a] @ f2[b] % P) @ d % P
        for j in range(rows):
            for degree in range(j, s):
                pos = (degree+a, s-1+j-degree+b)
                if pos in layout:
                    w, p, _ = layout[pos]
                    rel[w, j*k:(j+1)*k] += p @ v % P
    q, idx = quotient(rel)
    assert not ((swap + eye(size)) @ rel % P).any()
    assert not ((q @ t % P) @ rel % P).any()
    return q @ t[:, idx] % P, q @ swap[:, idx] % P


def target(s, colors):
    table, diag = colors
    r = len(table)-1
    out, sym = zeros(r, r), zeros(r, 1)
    old = max(0, r-s)
    n = table.sum()
    plus = diag.sum() + np.triu(table, 1).sum()
    for i, j in product(range(r), repeat=2):
        k, l = (i+s) % r, (j+s) % r
        if i < old and j < old:
            out[i, j] = table[k, l]
        elif i < old:
            out[i, j] = table[k, :].sum()
        elif j < old:
            out[i, j] = table[:, l].sum()
        else:
            out[i, j] = n
        if i == j:
            sym[i, 0] = diag[k, 0] if i < old else plus
            if len(range(k, s, r)) == 1:
                out[i, j] -= n - plus - table[k, :].sum() + diag[k, 0]
    assert (out >= 0).all() and (out.T == out).all()
    return out, sym


def verify(state, colors, log):
    x, sw = state
    table, diag = colors
    n, r = len(x), len(table)
    y = sw @ x @ sw % P
    assert not ((sw @ sw - eye(n)) % P).any()
    assert not ((x @ y - y @ x) % P).any()
    xs, ys = powers(x, r), powers(y, r)
    anti = null_space(sw + eye(n))[0]
    plus_quot = quotient(x-y, sw-eye(n))[0]
    hy = [None] + [h(xs, ys, b) @ anti % P for b in range(1, r+1)]
    alt_diag = hy[r]
    assert rank(alt_diag) == anti.shape[1] - rank((x-y) @ anti % P)
    assert n == table.sum()
    log["states"] += 1
    log["max_dimension"] = max(n, log["max_dimension"])
    for a in range(1, r+1):
        p = diag[-a:].sum()
        m = np.diag(table)[-a:].sum() - p
        assert rank(plus_quot @ null_space(xs[a])[0] % P) == p
        assert len(plus_quot) - rank(plus_quot @ xs[a] % P) == p
        assert rank(quotient(xs[a])[0] @ alt_diag % P) == m
        assert rank(alt_diag) - rank(xs[a] @ alt_diag % P) == m
        log["diagonal_tests"] += 1
        g = len(quotient(xs[a], ys[a], sw-eye(n))[0])
        assert g == p + np.triu(table[-a:, -a:], 1).sum()
        for b in range(a, r+1):
            raw = len(quotient(xs[a], ys[b])[0])
            val = len(quotient(xs[a], ys[b], hy[b])[0])
            assert val == table[-a:, -b:].sum() - m
            log["ordered_tests"] += 1
            log["raw_excess"] += int(raw != val + m)


def step(r, s, entry, log):
    data, colors = entry
    state = source(r, s, data)
    out = target(s, colors)
    verify(state, out, log)
    log["repeated"] += s > r
    table, diag = out
    full = zeros(r+1, r+1)
    full[:r, :r] = table
    return (*state, eye(len(state[0]))), (full, np.vstack([diag, zeros(1, 1)]))


def main():
    log = Counter()
    for r in range(2, 7):
        for first in [inputs(r, "row"), inputs(r, "column")] + [
                inputs(r, "string", i) for i in range(1, r+1)]:
            entered = {}
            for s in range(1, 2*r+2):
                if min(r, s+1)**2 * len(first[0][0]) <= 148:
                    entered[s] = step(r, s, first, log)
            if r > 5:
                continue
            for a in range(1, r+2):
                mid = entered.get(a)
                if mid is None or not len(mid[0][0]):
                    continue
                for b in range(1, 2*r+2):
                    if min(r, b+1)**2 * len(mid[0][0]) > 108:
                        continue
                    end = step(r, b, mid, log)
                    if len(end[0][0]) <= 20:
                        step(r, 1, end, log)
        print(r, sorted(log.items()))


if __name__ == "__main__":
    main()
