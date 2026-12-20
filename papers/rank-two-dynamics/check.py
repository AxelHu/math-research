"""Rank-two stability, product identities and transition profiles.

Pure Python. The one-step checks use exact rational arithmetic. The
transition diagnostic uses a finite product for g with an analytic
log-error bound, a change of integration variable and bisection.
None of the finite checks is used to prove an asymptotic assertion.
"""

from fractions import Fraction as Q
from math import exp, log, log1p, prod


def partitions(n, upper):
    if n == 0:
        yield ()
        return
    for i in range(min(upper, n), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,) + rest


def root_sign(a, b, t2):
    """Exact sign of a + b sqrt(t2), t2 positive."""
    if a >= 0 and b >= 0:
        return int(a > 0 or b > 0)
    if a <= 0 and b <= 0:
        return -1
    c = a*a - b*b*t2
    return (1 if a > 0 else -1)*((c > 0) - (c < 0))


def check_profile(points, dust):
    r = sum(points, dust)
    p = r*r - sum(x*x for x in points)
    a, b = (points + [Q(0), Q(0)])[:2]
    B = r-min(a, r/2)-min(b, r/2)
    D = min(B, r-a)
    assert min(r, 2*(r-a))**2 + r*D <= 2*p
    if not p:
        assert D == 0
        return

    new = [x*(1-r+x) for x in points]
    dust2 = dust*(1-r)
    assert sum(new, dust2) == r-p
    p2 = (r-p)**2-sum(x*x for x in new)
    # Clear 2(r+t) in the first line of (stable-step).
    t2 = p/2
    v = p*(1+t2)-p2
    c0 = 2*r*v-2*p*p-p*(2-r)*B**2
    c1 = 2*v-4*r*p+p*B**2
    assert root_sign(c0, c1, t2) >= 0
    if not points:
        assert p2 == p*(1-r)**2
        return

    m = points.count(a)
    lam = 1-r+a
    # Separate the exponent and the rational factors of H'=H Phi.
    assert -dust2/new[0] == -dust/a + dust/lam
    lhs = new[0]*prod(1-x/new[0] for x in new[1:])
    rhs = a*prod(1-x/a for x in points[1:])*lam*prod(1+x/lam for x in points[1:])
    assert lhs == rhs
    for x, after in zip(points, new):
        gap = a-x
        w = x/(1+a/(1-r+x))
        assert after/new[0] == w/(w+gap)
        assert 1+x/lam == a/(w+gap)
    if m >= 2:
        c = Q(m-1, m)
        y = r-m*a
        assert (r-a)**2-c*p >= y*y/m
        assert p2 <= p*(1-r+a)**2
        assert r*r+r*y/(m-1) <= p/c
        assert p2*r*r <= p*(r-p)**2


def exact_tests():
    count = 0
    for q in range(1, 19):
        for s in range(q+1):
            for atoms in partitions(s, s):
                for leftover in range(q-s+1):
                    check_profile([Q(i, q) for i in atoms], Q(leftover, q))
                    count += 1
    print(f"{count} exact profiles including endpoint and diffuse mass.")


def integrate_inverse(v, gaps):
    """Integral from v to infinity of 1/P(u), using u = v/t."""
    m = len(gaps)
    def f(t):
        return v*t**(m-2)/prod(v+d*t for d in gaps)
    n = 256
    even = sum(f(i/n) for i in range(2, n, 2))
    odd = sum(f(i/n) for i in range(1, n, 2))
    return (f(0)+f(1)+2*even+4*odd)/(3*n)


def profile(g, gaps):
    lo, hi = 0.0, 1.0
    while integrate_inverse(hi, gaps) > g:
        hi *= 2
    for _ in range(48):
        mid = (lo+hi)/2
        if integrate_inverse(mid, gaps) < g:
            hi = mid
        else:
            lo = mid
    v = (lo+hi)/2
    poly = prod(v+d for d in gaps)
    atoms = [g*poly/(v+d) for d in gaps]
    r = sum(atoms)
    p = r*r - sum(x*x for x in atoms)
    return atoms[0], r, p


def orbit(n, gaps, eps):
    a = 0.16
    points = [a-eps*d for d in gaps] + [0.071, 0.023]
    dust = 0.095
    m = len(gaps)
    log_g = (2-m)*log(a) - dust/a + sum(log1p(-x/a) for x in points[m:])
    for _ in range(n):
        r = sum(points, dust)
        lam = 1-r+points[0]
        if eps == 0:
            log_g += log(lam)+dust/lam+sum(log1p(x/lam) for x in points[1:])
        points = [x*(1-r+x) for x in points]
        dust *= 1-r
    r = sum(points, dust)
    p = r*r-sum(x*x for x in points)
    return exp(log_g), (n*points[0], n*r, n*n*p)


def transition_tests():
    print("Transition at tau=1, finite approximations only.")
    for gaps in [(0, 0.32), (0, 0.17, 0.39), (0, 0, 0.38),
                 (0, 0.17, 0.28, 0.4), (0, 0, 0, 0)]:
        bound_n = 2**15
        g, _ = orbit(bound_n, gaps, 0)
        log_error = 2/((bound_n+1)*(1-0.16*(len(gaps)-1)-0.071-0.023-0.095))
        target = profile(g, gaps)
        print(f"gaps={gaps}, g={g:.7g}, log truncation <= {log_error:.2g}")
        print("  profile for (n a_n, n r_n, n^2 p_n):", [round(x, 6) for x in target])
        for n in (4096, 65536, 262144):
            eps = n**(-1/(len(gaps)-1))
            _, actual = orbit(n, gaps, eps)
            err = max(abs(x-y) for x, y in zip(actual, target))
            print(f"  n={n:6}, max absolute discrepancy={err:.5g}")


if __name__ == "__main__":
    exact_tests()
    transition_tests()
