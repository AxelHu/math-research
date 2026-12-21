"""Exact checks for Proposition 6.7. All probabilities below are rational."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb


def check_two_levels(n, m, x, theta):
    """Each count pair stands for all events with those two counts."""
    d = 1 / (n + m*x)
    r = x*d
    heavy = n*d
    P = heavy + m*r*theta
    rho = d/P
    assert heavy > theta/P and 1 - m*r/P > theta
    split = m*r*theta*(1 - theta)/P
    gap = Q(1)
    events = 0
    for h in range(n + 1):
        for k in range(m + 1):
            V = (n-h)*d + k*r
            if not V:
                continue
            events += comb(n, h)*comb(m, k)
            delta = ((n-h)*abs(d/V - rho) + h*rho
                     + k*abs(r/V - r*theta/P) + (m-k)*r*theta/P)/2
            if V <= P:
                excess = theta*(P-V)/P
            else:
                excess = ((n-h)*d/V-theta)*(V-P)/P
            assert delta - split == (1-theta)*h*rho + excess
            gap = min(gap, delta - split)
    assert events == 2**(n+m) - 1
    assert gap <= rho/(4*(1+rho))
    return rho, gap


def check_sorted(masses, order):
    """Verify the minimum, attainment criterion and new bounds by enumeration."""
    p = [Q(v, sum(masses)) for v in reversed(masses)]
    Z = sum(v**order for v in p)
    w = [v**(order-1)/Z for v in p]
    endings = [sum(p[:i+1]) for i in range(len(p))]
    cuts = set(endings) | {1/v for v in w if v >= 1}

    def split(P):
        left = Q(0)
        cost = Q(0)
        for d, ratio in zip(p, w):
            filled = min(d, max(Q(0), P-left))
            cost += filled*max(Q(0), 1/P-ratio)
            left += d
        return cost

    best = min(map(split, cuts))
    whole = Q(1)
    for mask in range(1, 2**len(p)):
        selected = [d if mask & (1 << j) else Q(0) for j, d in enumerate(p)]
        V = sum(selected)
        delta = sum(abs(a/V - d*v) for a,d,v in zip(selected, p, w))/2
        assert delta >= split(V) >= best
        whole = min(whole, delta)
    assert (whole == best) == any(split(P) == best for P in endings)
    rho = p[0]*w[0]
    gap = whole - best
    assert 4*(1+rho)*gap <= rho
    # Raise both sides to the (q-1)-st power to avoid evaluating radicals.
    u = Q(order, 2*order-1)
    assert ((gap+gap**2)/rho)**(order-1) <= u**order*(1-u)**(order-1)


tables = 0
events = 0
for m in range(2, 6):
    for masses in combinations_with_replacement(range(1, 6), m):
        for q in (2, 3, 4, 7):
            check_sorted(masses, q)
            tables += 1
            events += 2**m - 1
print(f"Small sorted tables: {tables} cases, {events} nonempty events.")
for n in (16, 64, 256):
    x = Q(2, 3)
    rho, g = check_two_levels(n, 2, x, x)
    assert g/rho == x*x*(Q(n, 1)/(n+2*x)-x)
    assert 0 < Q(4, 27)-g/rho < 1/n
    print(f"Fixed q=2: n={n}, rho={rho}, g/rho={g/rho}, limit=4/27.")
for n in (8, 32, 128, 512):
    x = 1 - Q(1, n*n)
    theta = n/(2*n+x)
    rho, g = check_two_levels(n, 1, x, theta)
    assert g/rho == x*theta**2
    assert abs(g-rho/4+rho**2/4) < rho**3
    print(f"Varying q: n={n}, rho={rho}, g/rho={g/rho}, cubic error below rho^3.")
