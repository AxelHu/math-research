#!/usr/bin/env python3
"""Reproduce the finite certificate and numerical examples of preprint 220.

Run with standard Python 3.11+ and enabled assertions.  The first test
uses only integers and fractions.  The others are numerical diagnostics.
"""
from collections import Counter
from decimal import Decimal as D, getcontext, localcontext
from fractions import Fraction as Q
from heapq import heapify, heapreplace
from itertools import combinations
from math import cosh, log, pi, sqrt

getcontext().prec = 65
ONE, TWO = D(1), D(2)
PI = D("3.141592653589793238462643383279502884197169399375105820974944592307816406")


def certificate():
    """The endpoint signs and disjoint interval table, by exact arithmetic."""
    numerators = [22824, 48157, 79747, 125396, 207652, 438128]
    bands = [(1540, 1606), (1618, 1695), (2035, 2188),
             (2544, 2666), (3379, 3614), (4202, 4425),
             (5314, 5683), (8778, 9435), (18334, 20117)]

    def polynomial(t):
        x = t*t
        c = 1 - 21*x + 35*x*x - 7*x*x*x
        s = 7 - 35*x + 21*x*x - x*x*x
        return c*s

    roots = []
    for n in numerators:
        lo, hi = Q(n, 100000), Q(n+1, 100000)
        assert polynomial(lo) * polynomial(hi) < 0
        roots.append(((199*lo-1)/(199+lo), (199*hi+1)/(199-hi)))
    assert all(0 < a < b < c < d for (a,b),(c,d) in zip(roots,roots[1:]))
    assert all(a < b < c < d for (a,b),(c,d) in zip(bands,bands[1:]))
    counts = Counter()
    for (a,b),(c,d) in combinations(roots,2):
        hit = [i for i,(lo,hi) in enumerate(bands)
               if lo < 1000*c/b and 1000*d/a < hi]
        assert len(hit) == 1
        counts[hit[0]] += 1
    assert [counts[j] for j in range(9)] == [1,2,2,2,2,1,2,2,1]
    assert max(counts.values()) == 2
    assert Q(1, 200)/(1-Q(1, 2*200**2)) < Q(1,199)
    gap = Q(2, 14*4*2*1200**2)
    assert gap > Q(1,10**8)
    print("Exact quotient counts", *(counts[j] for j in range(9)))
    print("Exact separation lower bound", gap)


def sin(x):
    """Only small angles between 0 and pi/8 occur."""
    term = x
    total = x
    j = 0
    while abs(term) > D("1e-65"):
        j += 1
        term *= -x*x / ((2*j)*(2*j+1))
        total += term
    return total


def one_column(k):
    return 2*(k+1)**2 * sin(PI/(4*(k+1)))**2


def choose_blocks(m):
    """Minimize a bound on angular spacing in a family of product grids.

    Float arithmetic chooses integer allocations only. The value of each
    actual grid is evaluated separately in Decimal arithmetic.
    """
    span = log(2*m*m/pi)
    best = None
    for n in range(1,min((m-1)//2, int(5*sqrt(m)))+1):
        width = span/n
        weights = [width/(2*cosh((abs(j+0.5)-0.5)*width))
                   for j in range(-n,n)]
        heap = [(-w,j,1) for j,w in enumerate(weights)]
        heapify(heap)
        for _ in range(m-1-2*n):
            _,j,c = heap[0]
            heapreplace(heap, (-weights[j]/(c+1),j,c+1))
        score = -heap[0][0]
        if best is None or score < best[0]:
            best = (score, [count for _,j,count in sorted(heap,key=lambda x:x[1])])
    return best[1]


def product_example(m):
    """Actual support envelope for two sets of at most m heights each.

    Use a chord of the Euclidean norm on every angular cell.  Dividing
    by the largest half-angle secant enforces the norm constraint.  The
    ratio of mixture to assignment follows by integrating each chord.
    """
    blocks = choose_blocks(m)
    assert sum(blocks)+1 == m
    n = len(blocks)//2
    span = (2*m*m/PI).ln()
    width = span/n
    previous, norm = D(0), ONE
    largest = total = D(0)
    count = 0
    for i,num in enumerate(blocks):
        r = (width*(i-n)).exp()
        step = (width/(num*m)).exp()
        for _ in range(num*m):
            value = (1+r*r).sqrt()
            half = (r-previous)/(norm*value + 1+previous*r)
            assert half > 0
            largest = max(largest,half)
            total += half
            count += 1
            previous, norm = r, value
            r *= step
    r = span.exp()
    value = (1+r*r).sqrt()
    last = (r-previous)/(norm*value + 1+previous*r)
    final = 1/(value+r)
    assert count+1 <= m*m and last > 0
    largest = max(largest,last,final)
    total += last + final
    return 2*total**2/(1+largest**2)


def equal_weights():
    limit = PI**4/384
    print("Equal weights at q=2.  Limiting scaled loss", f"{limit:.12f}")
    print("m    k^2*(Kinf-K1,k)   k^2*(Kinf-product example)  k=m*m")
    for m in [8,16,32,64,128,256,512]:
        k = m*m
        optimum = PI*PI/8
        exact = one_column(k)
        lower = product_example(m)
        assert 1 < lower <= exact < optimum
        assert abs(k*k*(optimum-exact)/limit-1) <= 3/D(k)
        print(f"{m:3d}  {k*k*(optimum-exact):.12f}    {k*k*(optimum-lower):.12f}")


def rare_bounds(e,k):
    """Check q=2 directly with actual crossing positions and line weights.

    e is log(1/eps). The lower bound is the constructed root squared.
    The upper bound uses only the slope count and the concavity cut at
    sqrt(eps), separately from the construction.
    """
    eps = D(-e).exp()
    l = 1-eps
    gap = D(e)/(2*(k+1))
    fall = (-gap).exp()
    # The exact initial root minus one, divided by eps. Rationalize it.
    root0 = (l.sqrt()+eps)/(1+eps).sqrt()
    init = (-2*eps/(1+l.sqrt()) + eps) / ((1+eps)*(root0+1))
    gain = init
    previous = None
    t = fall**(k+1)
    y = t/(1+t*t).sqrt()
    alpha = 1/(1+t*t).sqrt()
    for _ in range(k):
        new = t/fall
        z = new/(1+new*new).sqrt()
        crossing = (new+t)/2
        if previous is not None:
            assert abs(crossing*fall/previous - 1) < D("1e-58")
        alpha -= (z-y)*crossing
        assert alpha > 0 and alpha*alpha+z*z <= 1 + D("1e-58")
        gain += (z-y) / ((eps + l*crossing**2).sqrt() + l.sqrt()*crossing)
        previous, t, y = crossing, new, z
    lower = (2+eps*gain)*gain
    x = D(e)/(2*k)
    phi = (1-(-x).exp())/(1+(-x).exp())
    ceiling = min(k/l.sqrt(), ONE + (1+k*phi)/l.sqrt())
    upper = (2+eps*ceiling)*ceiling
    assert 0 < lower <= upper
    return lower, 2*k*phi, upper


def rare_weights():
    print("Rare weights at q=2.  Scaled gain (K-1)/(eps*E)")
    print("E        k         lower       profile        upper")
    # Repeating decimals are rounded only for display.
    for e in (32,128,512,2048):
        for k in (1,e//4,e):
            lo, target, hi = rare_bounds(e,k)
            print(f"{e:4d} {k:8d}  {lo/e:.10f}  {target/e:.10f}  {hi/e:.10f}")
            if e >= 512:
                assert abs(lo/target-1) < D("0.03")
                assert abs(hi/target-1) < D("0.03")


def direct_chain(q,e,k):
    """Recompute non-quadratic chains from their exact line recursion.

    The precision grows with E here, so each expectation increment can
    be evaluated directly. No quadratic cancellation formula is used.
    """
    with localcontext() as ctx:
        ctx.prec = 75 + e//2
        u = ONE/q
        beta = 1-u
        p = 1/beta
        eps = D(-e).exp()
        l = 1-eps
        d = u*e/(k+1)
        t = (-u*e).exp()
        alpha = (1+t**q)**(-u)
        slope = t*alpha
        moment = alpha*l**beta + slope*eps**beta
        step = d.exp()
        expected = ((q-1)*d).exp()
        previous = None
        for _ in range(k):
            new = t*step
            crossing = (new**q-t**q)/(q*(new-t))
            if previous is not None:
                assert abs(crossing/previous - expected) < D("1e-54")
            next_slope = new*(1+new**q)**(-u)
            delta = next_slope-slope
            assert delta > 0
            alpha -= crossing*delta
            assert 0 < alpha and alpha**q+next_slope**q <= 1+D("1e-54")
            moment += delta*((eps+l*crossing**p)**beta-l**beta*crossing)
            previous, t, slope = crossing, new, next_slope
        x = u*e/k
        phi = (1-(-x).exp())**p/(1-(-q*x).exp())**(p-1)
        cost = beta*q**(p-1)*l**(beta-1)
        ceiling = 1+eps*min(k*cost,1+cost*(1+k*phi))
        assert 1 < moment <= ceiling
        return ((moment**p-1)/(eps*e), q**(p-1)*k*phi/e,
                (ceiling**p-1)/(eps*e))


def non_quadratic():
    print("Direct line recursion.  Scaled gain (K-1)/(eps*E)")
    print("q    E    k        lower       profile        upper")
    for q in [D("1.5"),D(2),D(3)]:
        for e in [32,128,256]:
            k = e//4
            lo, target, hi = direct_chain(q,e,k)
            print(f"{q:3} {e:4d} {k:4d}  {lo:.10f}  {target:.10f}  {hi:.10f}")
            if q == 2:
                assert all(abs(x/e-y) < D("1e-52")
                           for x,y in zip(rare_bounds(e,k),(lo,target,hi)))
            if e == 256:
                assert abs(lo/target-1) < D("0.03")
                assert abs(hi/target-1) < D("0.08")


if __name__ == "__main__":
    assert __debug__, "Do not disable assertions."
    certificate()
    equal_weights()
    rare_weights()
    non_quadratic()
    print("PASS")
