#!/usr/bin/env python3
"""Reproduce the radical inequalities and strict chain couplings in #206.

Python 3.10+, standard library only. Every numerical test uses integers or
rational interval arithmetic. Integer flows are corrected to the exact
algebraic marginals by the spanning-tree argument in the paper.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt

PRECISION = 10**30
MASS = 10**12
RESERVE = 100_000


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, other):
        y = interval(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        y = interval(other)
        ends = [u * v for u in (self.lo, self.hi) for v in (y.lo, y.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = interval(other)
        assert y.lo > 0
        return self * Interval(1 / y.hi, 1 / y.lo)

    def __rtruediv__(self, other):
        return interval(other) / self

    def bounds(self, digits=12):
        unit = 10**digits
        return f"[{self.lo * unit // 1},{-((-self.hi * unit) // 1)}] / {unit}"


def interval(value):
    if isinstance(value, Interval):
        return value
    assert isinstance(value, (int, Q))
    return Interval(Q(value), Q(value))


def root(k):
    a = isqrt(k * PRECISION**2)
    assert a*a <= k * PRECISION**2 < (a+1)**2
    return Interval(Q(a, PRECISION), Q(a+1, PRECISION))


def inverse_row(n, k, j):
    """Coefficient of B_j in the mass per k-subset."""
    i = n - j
    if i >= k:
        return 0
    return (-1)**(k-1-i) * comb(k-1, i)


def center(n):
    ranks = range(1, n+1)
    missing = [] if n <= 7 else [3] if n == 8 else [3, 6]
    u = {k: {j: inverse_row(n, k, j) for j in ranks} for k in ranks}
    g = {j: sum(u[k][j] * comb(n, k) * root(k) for k in ranks) for j in ranks}
    rho = {k: sum(u[k][j] * g[j] for j in ranks) for k in missing}
    m = {}
    if n == 8:
        m[3] = -rho[3] / 6
        assert Q(-2818367656, 10**12) < rho[3].lo
        assert rho[3].hi < Q(-2818364840, 10**12)
    if n == 9:
        m[3] = -(252 * rho[3] + 21 * rho[6]) / 1071
        m[6] = -(21 * rho[3] + 6 * rho[6]) / 1071
    for k in missing:
        assert m[k].lo > 0
        print(f"  m{k} {m[k].bounds()}")
    b = {j: g[j] + sum(m[k] * u[k][j] for k in missing) for j in ranks}
    assert b[n].lo > 0
    assert all((b[j] - b[j+1]).lo > 0 for j in range(1, n))
    x = {}
    for k in ranks:
        value = sum(u[k][j] * b[j] for j in ranks)
        if k in missing:
            # The Gram equations force exact zero. Check interval consistency.
            assert value.lo <= 0 <= value.hi
            x[k] = interval(0)
        else:
            assert value.lo > Q(1, 1000)
            x[k] = value
    x[n+1] = interval(0)
    for k in ranks:
        dual = sum(Q(comb(n-j, k-1), comb(n, k)) * b[j] for j in ranks)
        zero = dual - root(k) - m.get(k, interval(0)) / comb(n, k)
        assert zero.lo <= 0 <= zero.hi
    value = sum(b[j] * b[j] for j in ranks) / n
    print("  K(1)", value.bounds())
    return b, x, m


def quadratic(n, b, x):
    """Coefficient in K(1)-K(1+s), with the Euclidean square norm."""
    d = {j: (b[j] - b[j+1]) / 2 for j in range(1, n)}
    v = sum(2*j*(n-j)*d[j]*d[j] for j in range(1, n))
    v += sum(2*(j-1)*(n-j)*d[j-1]*d[j] for j in range(2, n))
    v -= (n-1) * sum(b[j] * b[j] for j in range(1, n+1))
    v += sum(comb(n, k) * k * (n-k)
             * (x[k] + x[k+1]/2 + x[k]/(4*k)) / root(k) for k in range(1, n))
    coefficient = v / (n*n*(n-1))
    assert coefficient.lo > Q(1, 100)
    print("  quadratic coefficient", coefficient.bounds())


def margins(n, b, x, m):
    head = {k: frozenset(range(1, k+1)) for k in range(n+1)}
    first = head[3]
    second = frozenset((1, 2, 4))
    weights = {head[k]: v for k, v in m.items()}
    if n == 9:
        delta = b[6] - b[7]
        eta = (83*m[3] - 64*m[6] - delta) / 84
        assert eta.lo > 0 and 2*eta.hi < m[3].lo
        negative = -eta / delta
        assert Q(-17, 10000) < negative.lo <= negative.hi < Q(-16, 10000)
        print("  uncorrected triple probability", negative.bounds())
        print("  transferred slack", eta.bounds())
        weights[first] -= eta
        weights[second] = eta
    for s, weight in sorted(weights.items(), key=lambda pair: sorted(pair[0])):
        coefficient = weight * x[len(s)+1] / n
        print("  linear coefficient", sorted(s), coefficient.bounds())
    levels = []
    for r in range(n+1):
        row = {}
        for labels in combinations(range(1, n+1), r):
            t = frozenset(labels)
            mass = interval(Q(1, comb(n, r)))
            if 0 < r < n:
                numerator = sum((-1)**(len(s)-r) * w for s, w in weights.items() if t <= s)
                numerator -= sum((-1)**(k-r) * comb(n-r, k-r) * w / comb(n, k)
                                 for k, w in m.items() if r <= k)
                mass -= numerator / (b[n-r] - b[n-r+1])
            if n == 9 and t == first:
                # The formula for eta makes this identically zero.
                assert mass.lo <= 0 <= mass.hi
            else:
                assert mass.lo > Q(1, 200)
                row[t] = mass
        total = sum(row.values())
        assert total.lo <= 1 <= total.hi
        levels.append(row)
    return levels

def rounded(row):
    nominal = {t: v.lo * MASS // 1 for t, v in row.items()}
    nominal[next(iter(row))] += MASS - sum(nominal.values())
    assert sum(nominal.values()) == MASS
    error = sum(max(abs(nominal[t] - MASS * v.lo),
                    abs(nominal[t] - MASS * v.hi)) for t, v in row.items())
    assert error < 300
    return nominal


def find_flow(left, right, edges):
    """Construct integer transport and check it without relying on optimality."""
    source, sink = "source", "sink"
    capacity = {v: {} for v in [*left, *right, source, sink]}

    def connect(u, v, cap):
        assert isinstance(cap, int) and cap >= 0
        capacity[u][v] = cap
        capacity[v][u] = 0

    supply, demand = dict(left), dict(right)
    for u, v in edges:
        connect(u, v, MASS)
        supply[u] -= RESERVE
        demand[v] -= RESERVE
    for u, a in supply.items():
        connect(source, u, a)
    for v, b in demand.items():
        connect(v, sink, b)
    while True:
        prev = {source: None}
        queue = deque([source])
        while queue and sink not in prev:
            u = queue.popleft()
            for v, cap in capacity[u].items():
                if cap > 0 and v not in prev:
                    prev[v] = u
                    queue.append(v)
        if sink not in prev:
            break
        path = []
        v = sink
        while v != source:
            path.append((prev[v], v))
            v = prev[v]
        amount = min(capacity[u][v] for u, v in path)
        for u, v in path:
            capacity[u][v] -= amount
            capacity[v][u] += amount
    flow = {(u, v): RESERVE + capacity[v][u] for u, v in edges}
    # Only the following elementary identities are needed from this construction.
    assert min(flow.values()) >= RESERVE
    checked_l = dict.fromkeys(left, 0)
    checked_r = dict.fromkeys(right, 0)
    for (u, v), amount in flow.items():
        checked_l[u] += amount
        checked_r[v] += amount
    assert checked_l == left and checked_r == right
    return flow


def verify_chains(levels):
    rows = [rounded(row) for row in levels]
    counts = []
    for left, right in zip(rows, rows[1:]):
        edges = [(u, v) for u in left for v in right if u < v]
        # Connectivity ensures that any small, balanced correction
        # to both sets of marginals can be routed along a tree.
        reached = {next(iter(left))}
        while True:
            old = len(reached)
            for u, v in edges:
                if u in reached or v in reached:
                    reached.update((u, v))
            if len(reached) == old:
                break
        assert reached == set(left) | set(right)
        flow = find_flow(left, right, edges)
        counts.append(len(flow))
    print("  positive edges by rank", counts)
    print(f"  exact edge masses exceed {RESERVE-600}/{MASS}")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(2, 10):
        print("n =", n)
        b, x, m = center(n)
        if n <= 7:
            quadratic(n, b, x)
        else:
            verify_chains(margins(n, b, x, m))
    print("PASS")


if __name__ == "__main__":
    main()
