"""Independent bounds for the matching model near a change of phase.

Python 3.10+, no third-party packages. The primal test considers every
matching through e_j and all subsets of four atoms. The dual test uses
only admissible individual call constraints and p_i <= 1. Neither test
uses the one-variable formula to justify a bound on the model.
"""

from fractions import Fraction as F
from functools import cache
from math import isqrt


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


# Endpoints are rounded out to a dyadic grid after each operation.
D = 1 << 224


def floor_grid(x):
    return F((x * D) // 1, D)


def root_floor(x):
    return F(isqrt((x * D * D) // 1), D)


class Box:
    def __init__(self, lo, hi=None):
        self.lo = floor_grid(F(lo))
        self.hi = -floor_grid(-F(lo if hi is None else hi))
        require(self.lo <= self.hi, "inverted interval")

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, x):
        x = box(x)
        return Box(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-box(x))

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        x = box(x)
        products = [a*b for a in (self.lo, self.hi) for b in (x.lo, x.hi)]
        return Box(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = box(x)
        require(x.lo > 0, "nonpositive denominator")
        return self * Box(1/x.hi, 1/x.lo)

    def sqrt(self):
        require(self.lo >= 0, "negative radicand")
        return Box(root_floor(self.lo), root_floor(self.hi) + F(1, D))


def box(x):
    return x if isinstance(x, Box) else Box(x)


def sq(x):
    return x*x


@cache
def words(j):
    # Bit i represents edge e_(i-1). Codes 0,1,2 mean outgoing, free, incoming.
    return tuple(tuple(2 if b & (1 << i) else 0 if b & (2 << i) else 1
                       for i in range(j+1))
                 for b in range(1 << (j+2)) if not b & (b << 1))


def primal(q, prices, tail, last, masses):
    """A lower bound with all infinitely many labels beyond j included."""
    require(min(masses) >= 0 and sum(masses) == 1, "atom masses")
    j = len(q) - 1
    patterns = set()
    for w in words(j):
        row = [prices[i][c].hi for i, c in enumerate(w)] + [last.hi]
        patterns.add((max(row), max(row[-3:]), max(row[-2:]), last.hi))

    # The four atoms contain all labels from 0, j-1, j, j+1 respectively.
    # For each subset, maximize W - t*y - (1-y)^2/2 at y = 1-t.
    # After common thinning by g, g*W <= g*t - (g*t)^2/2 suffices.
    g = F(1)
    for mask in range(1, 16):
        indices = [k for k in range(4) if mask & (1 << k)]
        t = sum(masses[k] for k in indices)
        if t:
            W = max(sum(masses[k]*row[k] for k in indices) for row in patterns)
            g = min(g, 2*(t-W)/sq(t))
    require(g > 0, "primal infeasible")
    x, u, v, _ = masses
    return g*(x*sum(sq(b.lo) for b in q) + u*sq(q[-2].lo)
              + (u+v)*sq(q[-1].lo) + tail.lo)


def dual(q, prices, tail, s, y, z):
    """Construct nonnegative call multipliers and check all coefficients."""
    j = len(q) - 1
    P, m, L = q[0].lo, q[-2].lo, q[-1].lo
    unpaid = [sq(b.hi) for b in q]
    cost = tail.hi

    def cut(sites, threshold, weight):
        nonlocal cost
        require(0 <= threshold <= 1 and weight >= 0, "dual sign")
        edges = sum(1 << i for i in sites if i != 1)
        require(not edges & (edges << 1), "adjacent edges")
        # Label 1 is free whenever requested. Every other site is incoming.
        require(1 not in sites or not edges & 6, "site 1 is not free")
        cost += weight*sq(1-threshold)/2
        nxt = F(0)
        for i in reversed(sites):
            value = max(F(0), prices[i][1 if i == 1 else 2].lo - threshold)
            require(value >= nxt, "unordered cut")
            unpaid[i] -= weight*(value-nxt)
            nxt = value

    cut((0, j-1), z, sq(m)/(m-z))
    early = {i: prices[i][1 if i == 1 else 2].lo for i in range(1, j-1)}
    alpha = sq(L)/(L-y)
    total = sum(sq(q[i].lo)/(price-L) for i, price in early.items())
    t = min(F(1), alpha/total)
    for i, price in early.items():
        cut((0, i, j), y, t*sq(q[i].lo)/(price-L))
        cut((0, i), s, (1-t)*sq(q[i].lo)/(price-s))
    cut((0, j), y, alpha-t*total)
    cut((0,), s, max(F(0), unpaid[0])/(P-s))
    return cost + sum(max(F(0), rem) for rem in unpaid)

def guess(q, s):
    """The proposed scalar solution is just a source of trial points."""
    P, m, L = q[0].lo, q[-2].lo, q[-1].lo
    low, high = 2*max(F(0), s.hi-L), s.lo
    T = sum(sq(b.lo) for b in q[:-1])
    s = s.lo

    def data(d):
        e = d*(L-s+d/2)/(P-L)
        R = root_floor(sq(m-s)+2*(P-m)*e)
        slope = sq(L) - (L-s+d)*(T-sq(m)*(1+(P-m)/R))/(P-L)
        return e, max(F(0), e+R-(m-s)), slope

    for _ in range(205):
        mid = (low+high)/2
        if data(mid)[2] > 0:
            low = mid
        else:
            high = mid
    e, w, _ = data(low)
    return low, e, w


def scalar(q, s, tail, d):
    """Evaluate the proposed optimum separately, using a tangent at d."""
    P, m, L = q[0], q[-2], q[-1]
    T = sum(sq(b) for b in q[:-1])
    require(2*max(0, s.hi-L.lo) <= d <= s.lo, "test point")
    require((T-sq(m)*(P-s)/(m-s)).lo > 0, "concavity")
    base = (1-s)*(T+sq(L)) + tail
    e = (L-s+d/2)*d/(P-L)
    R = (sq(m-s)+2*(P-m)*e).sqrt()
    value = base + sq(L)*d - T*e + sq(m)*(e+R-(m-s))
    slope = sq(L)-(T-sq(m)*(1+(P-m)/R))*(L-s+d)/(P-L)
    left = 2*max(0, s.lo-L.hi)
    extra = max(0, -slope.lo*(d-left), slope.hi*(s.hi-d))
    # Unconstrained maximum if the extra m^2*psi term were dropped.
    reduced = base + sq((P-L)*sq(L)-T*(L-s))/(2*T*(P-L))
    return value.lo, value.hi + extra, reduced.hi


def check(j, name, beta, a, r):
    # The rationalized small root gives q_j - s = beta*s^2 exactly.
    power = Box(1)
    for _ in range(j):
        power = power*a
    t = 1-power/2
    s = power/(t+(sq(t)+2*beta*power).sqrt())
    q = [(1+s)/2]
    for _ in range(j):
        q.append(q[-1]*a)
    L = q[-1]
    last = L*a
    tail = sq(last)/(1-sq(a))
    prices = [(Box(0), b*r, b) for b in q]
    d, e, w = guess(q, s)
    masses = (1-s.lo-e, w, d+e-w, s.lo-d)
    lo = primal(q, prices, tail, last, masses)
    hi = dual(q, prices, tail, s.lo, s.lo-d, s.lo+e-w)
    left, right, reduced = scalar(q, s, tail, d)
    width = max(hi, right) - min(lo, left)
    require(max(lo, left) <= min(hi, right), "disjoint objective intervals")
    require(width < s.lo**5 / 10**15, (j, name, "excess width"))
    # Check the branch test without using a numerically inferred sign of L-s.
    P, m = q[0], q[-2]
    T = sum(sq(b) for b in q[:-1])
    gap = (-beta if name.startswith("-") else beta)*sq(s)
    test = (P-L)*sq(L) - (T-sq(m)*(P-s)/(m-s))*gap
    require(test.lo > 0 or test.hi < 0, "ambiguous branch")
    base = (1-s)*(T+sq(L)) + tail
    at_left = base + (2*sq(L)*gap if name.startswith("-") else 0)
    if test.lo > 0:
        require(lo > at_left.hi, "interior gain")
    else:
        require(lo <= at_left.hi and at_left.lo <= hi, "endpoint disagreement")
    if name == "0":
        gain = ((lo-reduced)*10**6)//s.hi**5
        require(gain > 5650000, "the term at j-1 was not detected")
        print(j, len(words(j)), "matchings, seam gain over reduced formula",
              ">=", gain, "* s^5 / 10^6")
    return "I" if test.lo > 0 else "E"


if __name__ == "__main__":
    r = Box(2).sqrt()/2
    a = 2*r-1
    A = 2*(1-sq(a))
    cases = {"-4": -4, "-2": -2, "-A": -A, "-1": -1, "0": 0,
             "1": 1, "A": A, "2": 2, "4": 4}
    print("beta:", *cases, "(I = interior, E = endpoint)")
    for j in (6, 10, 14):
        print("branches:", *(check(j, name, beta, a, r)
                             for name, beta in cases.items()))
    print("PASS: 27 cases, combined enclosures narrower than 10^-15 s^5")
