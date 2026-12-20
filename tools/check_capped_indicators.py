"""Certified pairs of transitions for geometric indicator costs.

The unit interval type and forward derivatives are from the first
supplement. The present script solves two triangular systems on each
box and verifies the complementary signs, with no asymptotic estimates.
"""

from fractions import Fraction

from check_geometric_window import I, Jet, ONE, ZERO, UNIT, require


DEN = 10**36
# n, fitted length, first label, lower numerators for the two roots.
# The upper numerator in each case is one greater.
CASES = (
    (32, 30, 15, 592378854929102978884971674392819460, 592406385850443807857151393104563584),
    (64, 62, 31, 554500747838659204020994555023178870, 554500747878510882935324823003584025),
    (86, 84, 42, 545423424513074212908720031575206268, 545423424513077480844009393230792108),
    (88, 86, 42, 544828872553235883649061304337571406, 544828872553236457062529264456989074),
    (105, 103, 51, 540666578286258395059382845664312549, 540666578286258395649789551896014365),
    (106, 103, 51, 540402344999630923397811656527709122, 540402344999630923647045050604468604),
    (128, 125, 62, 535010941979082032634441141365042930, 535010941979082032634459576886622319),
)


def values(n, t, sqrt, one):
    w = sqrt(one+t*t) - t
    c = w+t
    B = [one] * (n+1)
    tail = one
    for i in range(n-1, 0, -1):
        tail = one + w*w*tail
        B[i] = sqrt(tail)
    A = [(x-one)/c for x in B]
    return w,c,B,A


def boxsolve(n, t, B, A, status, zero, one):
    """Solve the free tridiagonal equations with pinned lower/upper edges."""
    rhs = [zero]*(n+1)
    link = [zero]*(n+1)
    for i in range(1,n):
        if status[i] == 'U':
            rhs[i] = A[i]
        elif status[i] == 'F':
            denom = one + t*t - t*link[i-1]
            rhs[i] = (B[i+1]-t*B[i]+t*rhs[i-1])/denom
            link[i] = t/denom
    alpha = [zero]*(n+1)
    for i in range(n-1,0,-1):
        alpha[i] = rhs[i]+link[i]*alpha[i+1]
    z = [B[i]-alpha[i-1]+t*alpha[i] for i in range(n+1)]
    defect = [z[i+1]-t*z[i] for i in range(n)]
    return alpha,z,defect


def constants():
    """Independent rational comparisons used in the finite theorem."""
    f = Fraction
    w0, w1, t0 = f(414, 1000), f(415, 1000), f(999, 1000)
    c0, c1 = t0+w0, 1+w1
    B, A, eps = f(11, 10), f(71, 1000), f(1, 1000)
    z, p, low = B+A, f(457, 1000), f(137, 1000)
    require(w0**2+2*w0 < 1 < w1**2+2*t0*w1, "scale")
    require((1-w1**2)*B**2 > 1 and (B-1)/c0 < A, "global caps")
    require((1-t0)*B/c0 < eps, "singletons")
    require((1+w0**2)*t0**2 > (1+t0*A)**2, "last edge")
    m, a = f(1095, 1000), f(67, 1000)
    require(1+w0**2+w0**4 > m*m and (m-1)/c1 > a, "earlier caps")
    require(a/(w1*z) > low and 6*(B-1) < c0*w0*(B-A-eps), "probabilities")
    require(w1*B < p and 2*z*p/f(14, 10)+p*p+eps**2 < 1, "long blocks")
    require(z*(1+w1)*w1 < 1 and z*(1+w1)*w1**2 < w0, "suffix order")
    require(25*eps < w0**2, "short gap")
    require(f(4, 5)*low*f(24, 25) > w1**2*B**2/2, "rescue")
    require(f(4, 5)*low*(1-w1) > w1**3*B**2/2, "long gap")
    require(3000*low > 625*B**2/2, "raised load")
    require(z/(1-w1) < 3 and w0/8 > f(1, 20), "tag gain")


def tests(n, k, j, lo, hi):
    """Enclose the two residuals and derivatives throughout [lo, hi]/DEN."""
    one, zero = Jet(ONE, ZERO), Jet(ZERO, ZERO)
    low, high = I.ratio(lo, DEN*n*n), I.ratio(hi, DEN*n*n)
    t = one - Jet(I(low.lo, high.hi), I.ratio(1, n*n))
    require(999*UNIT < 1000*t.lo and t.hi < UNIT, "scale window")
    w, c, B, A = values(n, t, Jet.sqrt, one)
    status = list('L' + 'F'*(k-1) + 'L'*(n-k))
    free, z0, d0 = boxsolve(n, t, B, A, status, zero, one)
    status[j] = 'U'
    pinned, z, d = boxsolve(n, t, B, A, status, zero, one)
    for i in range(1, n):
        if i < k:
            require(free[i].lo > 0, ("free positive", i))
            if i != j:
                require(free[i].hi < A[i].lo, ("free cap", i))
                require(0 < pinned[i].lo and pinned[i].hi < A[i].lo,
                        ("pinned bounds", i))
        else:
            require(d0[i].hi < 0 and d[i].hi < 0, ("inactive tail", i))
        require(z0[i].lo > 0 and z[i].lo > 0, ("positive loads", i))
    first = free[j]-A[j]
    # Before it becomes positive this is the analytic continuation
    # of the pinned residual. Equality of the two branches at the
    # first zero follows from the common free equations.
    u = d[j]/c
    x = one
    for _ in range(n-j):
        x *= w
    theta = A[j]/(w*(z[j]-u))
    second = u-x + x*x/(((one+x*x).sqrt()+one)*theta)
    require(first.d.lo > 0, "first derivative")
    require(u.d.lo > 0, "pin derivative")
    require(second.d.lo > 0, "second derivative")
    return first, second


def verify(n, k, j, g, h):
    require(1 < j < k < n and g+1 < h, "coordinates")
    # Prove all branch conditions on a connected interval containing
    # both roots, including the complete region between them.
    tests(n, k, j, g, h+1)
    require(tests(n, k, j, g, g)[0].hi < 0, "left first")
    require(tests(n, k, j, g+1, g+1)[0].lo > 0, "right first")
    require(tests(n, k, j, h, h)[1].hi < 0, "left second")
    require(tests(n, k, j, h+1, h+1)[1].lo > 0, "right second")
    print(n, "length", k, "label", j, "width numerator", h-g-1, h-g+1)


if __name__ == "__main__":
    constants()
    for case in CASES:
        verify(*case)
    print("PASS")
