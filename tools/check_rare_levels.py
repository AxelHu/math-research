"""Reproducible checks for When do rare tests add pairwise?

The finite certificates use integer arithmetic and rational lower or
upper enclosures. The profile examples use stable floating-point formulas.
"""

from fractions import Fraction as Q
from itertools import product
from math import exp, expm1, fsum, isqrt, log, sqrt, tanh


def lower_sqrt(x, scale):
    """Floor the square root on a grid of step 1/scale."""
    assert x >= 0 and scale >= 1
    lo = Q(isqrt(x.numerator * scale**2 // x.denominator), scale)
    assert lo**2 <= x < (lo + Q(1, scale))**2
    return lo


def assignment_cost(rows):
    """All undominated assignments. Each row is (mass, vector of levels)."""
    choices = [tuple(i for i, h in enumerate(levels) if h)
               for _, levels in rows]
    assert all(choices)
    scores = []
    for s in product(*choices):
        sums = [Q(0)] * len(rows[0][1])
        for i, (mass, levels) in zip(s, rows):
            sums[i] += mass * levels[i]
        scores.append(sum(v*v for v in sums))
    return len(scores), max(scores)


def finite_certificate(n, simple=False):
    assert n >= 4
    t = Q(1, n)
    e = t**4
    l = 1 - e
    c = Q(2, 5) if simple else lower_sqrt(Q(2), n**8) - 1
    a = Q(1)
    d = 2*(a*t-t*t)/(1+t*t)
    assert 0 < d <= 1-c
    rows = [
        ((a-2*t*d)/t, (t, 0, 0)),
        (d, (t, 1, 0)),
        (d, (t, 0, 1)),
        (c*t*t, (0, 1, 0)),
        (c*t*t, (0, 0, 1)),
        ((1-c)*t*t, (0, 1, 1)),
    ]
    assert all(mass > 0 for mass, _ in rows)
    assignments, cost = assignment_cost(rows)
    assert assignments == 8 and cost == a*a + e*(1+c*c)
    lam = (l, e/2, e/2)
    root = sum(mass * lower_sqrt(sum(u*h*h for u, h in zip(lam, heights)), n**16)
               for mass, heights in rows)
    # K = J^2/D in this order. All estimates are exact rationals.
    lower = (root**2/cost-1)/e
    upper = 1 + (4-2*lower_sqrt(Q(2), n**16)) + e/l
    pair_upper = 1 + 1/(1-e/2)
    assert lower <= upper
    if n >= 16:
        assert lower > pair_upper
    return lower, upper, pair_upper


def fixed_decimal(x, digits, upper=False):
    """Outward decimal rounding using signed integer division."""
    scale = 10**digits
    if upper:
        val = -((-x.numerator*scale)//x.denominator)
    else:
        val = x.numerator*scale//x.denominator
    return f"{val//scale}.{val%scale:0{digits}d}"


def check_certificates():
    print("rational bounds on (K-1)/eps for eps=N^-4 and weights (1-eps,eps/2,eps/2)")
    for n in (4, 8, 16, 64, 256, 1024, 4096, 16384):
        lo, hi, pair_hi = finite_certificate(n)
        print(f"N={n:5d} lower={fixed_decimal(lo, 8)} "
              f"upper={fixed_decimal(hi, 8, True)} pair_upper={fixed_decimal(pair_hi, 8, True)}")
    simple = finite_certificate(16, simple=True)
    assert simple[0] > Q(203, 100) and simple[2] < Q(201,100)
    print("six rational rows at N=16 with c=2/5, lower="
          f"{fixed_decimal(simple[0], 8)}, pair_upper={fixed_decimal(simple[2], 8, True)}")


def hinge_root_per_eps(log_scale, k):
    """Power two. Compute (J-1)/eps from the line recursion.

    Use initial tangent parameter sqrt(eps) and logarithmic span
    (E-log E)/2 to remove the last large node even with a fixed k.
    The quotient of the hinge increment by eps cancels the small
    parameter t_i before any floating point operations.
    """
    e = exp(-log_scale)
    length = log_scale - log(log_scale)
    gap = length/(2*k)
    r = exp(-gap)
    r2 = exp(-2*gap)
    a = (1+r)/2
    ell = 1-e
    initial = (1-2/(sqrt(1+e)+sqrt(ell)))/sqrt(1+e)
    terms = []
    for i in range(1, k+1):
        t2 = exp(-(k-i)*length/k)/log_scale
        x, y = sqrt(1+t2), sqrt(1+r2*t2)
        delta_over_t = -expm1(-2*gap)/(x*y*(y+r*x))
        eps_over_t2 = exp(-2*i*gap)
        denom = sqrt(eps_over_t2+ell*a*a) + sqrt(ell)*a
        terms.append(delta_over_t/denom)
    return initial + fsum(terms)


def check_recursion():
    for scale in (8, 16, 20):
        for k in (1, 2, 5, 16):
            e = exp(-scale)
            l = 1-e
            gap = (scale-log(scale))/(2*k)
            nodes = [sqrt(e)*exp(i*gap) for i in range(k+1)]
            slopes = [t/sqrt(1+t*t) for t in nodes]
            alpha = 1/sqrt(1+e)
            moment = alpha*sqrt(l) + slopes[0]*sqrt(e)
            for i in range(1, k+1):
                s = (nodes[i]+nodes[i-1])/2
                increment = slopes[i]-slopes[i-1]
                alpha -= s*increment
                assert alpha > 0 and alpha**2 + slopes[i]**2 <= 1+1e-14
                moment += increment*(sqrt(e+l*s*s)-s*sqrt(l))
            assert abs((moment-1)/e - hinge_root_per_eps(scale,k)) < 3e-6


def layers(scale):
    """Three rare labels. The two smaller weights decay at different rates."""
    n = isqrt(scale)
    assert n*n == scale
    masses = [1-1/n-1/scale, 1/n, 1/scale]
    budgets = [1, n, scale]
    root_gain = fsum(w*hinge_root_per_eps(scale, k) for w, k in zip(masses, budgets))
    realized = 2*root_gain + exp(-scale)*root_gain**2
    profile = fsum(2*w*k*tanh(scale/(4*k)) for w, k in zip(masses, budgets))
    return realized, profile


def check_layers():
    check_recursion()
    limit = 4 + 2*tanh(.25)
    print("three rare weight scales at order two, all figures normalized by eps")
    for n in (8, 16, 32, 64, 128, 256, 512):
        value, profile = layers(n*n)
        print(f"E={n*n:6d} constructed={value:.8f} profile={profile:.8f} limit={limit:.8f}")
    assert abs(value-limit) < .01 and abs(profile-limit) < .01


def norm(values, p):
    return fsum(y**p for y in values)**(1/p)


def coupled_check(q, lam, heights, sheets, pure):
    """Use raw unnormalized rows. Compute D by enumerating the assignments."""
    p = q/(q-1)
    u, beta = 1/q, 1/p
    ell, left, right = lam
    a, b = heights
    columns = ((a, 0), (0, b), (a, b))
    rows = [(1., (1., 0., 0.))]
    for first, masses in [*sheets, (0., pure)]:
        for mass, (x, y) in zip(masses, columns):
            if mass:
                rows.append((mass, (first, x, y)))
    A = fsum(m*row[0] for m, row in rows)
    J = fsum(m*fsum(w*h**p for w, h in zip(lam, row))**beta for m, row in rows)
    choices = [tuple(i for i, h in enumerate(row) if h) for _, row in rows]
    D = 0.
    for s in product(*choices):
        sums = [0., 0., 0.]
        for j, (mass, row) in zip(s, rows):
            sums[j] += mass*row[j]
        D = max(D, fsum(y**q for y in sums))

    # The two-region means contain the raw rare weights, with no eps rescaling.
    rare = (left, right)
    rates = [w*h**p for w, h in zip(rare, heights)]
    means = []
    for winner in range(2):
        region = []
        for j in range(2):
            t = (rates[j]/fsum(rates))**u
            region.append(rare[j]**beta * (t if j == winner else 1-t))
        means.append(region)
    retained = [[0., 0.] for _ in means]
    total_charge = 0.
    active = 0
    for first, masses in [*sheets, (0., pure)]:
        value = 0.
        for mass, (x, y) in zip(masses, columns):
            value += mass*((ell*first**p + left*x**p + right*y**p)**beta
                           - ell**beta*first)
        linear = 0.
        for winner, mean in enumerate(means):
            for j, h in enumerate(heights):
                d = h*(masses[j] + (masses[2] if j == winner else 0.))
                charge = (q*A**(q-1)*(first/h)*d)**u
                keep = max(0., d-charge)
                retained[winner][j] += keep
                linear += mean[j]*keep
                active += int(first > 0 and keep > 0)
        if first == 0:
            assert abs(value-linear) < 1e-11*(1+abs(value))
            continue
        cap = A*beta*ell**(beta-1)*q**(p-1)*(left+right)
        assert value-linear <= cap + 1e-11*(1+abs(value)+abs(linear)+cap)
        total_charge += cap
    for totals in retained:
        assert A**q + fsum(z**q for z in totals) <= D*(1+1e-11)
    M = fsum(norm(v,p) for v in means)
    H = ell**beta + total_charge/A
    upper = A*H + max(D-A**q,0.)**u*M
    assert J <= upper + 1e-10*(1+J)
    assert J**p <= D**(p/q)*(H**p+M**p)*(1+1e-10)
    return active, J/upper


def check_common():
    """Orders on both sides of two, two first levels, mixed and unmixed rows."""
    from random import Random

    rng = Random(230)
    count = 0
    for q in (1.1, 1.25, 1.4, 1.5, 1.9, 2., 3., 5.):
        active = 0
        ratios = []
        for k in range(48):
            eps, w = 2**(-rng.uniform(1, 14)), rng.uniform(.002, .998)
            lam = (1-eps, w*eps, (1-w)*eps)
            heights = [2**rng.uniform(-2, 3) for _ in range(2)]
            sheets = []
            for h in (2**rng.uniform(-5, -1), 2**rng.uniform(-1, 2)):
                masses = [2**rng.uniform(-8, 3) for _ in range(3)]
                if k % 4 < 3:
                    masses[k % 4] = 0.
                sheets.append((h, masses))
            pure = [2**rng.uniform(-8, 1) for _ in range(3)]
            n, ratio = coupled_check(q, lam, heights, sheets, pure)
            active += n
            ratios.append(ratio)
            count += 1
        assert active > 0
        print(f"q={q:4.2f} cases={len(ratios)} active={active} largest_root_ratio={max(ratios):.8f}")
    print(f"PASS {count} two-region raw assignment checks (floating point)")


def main():
    check_certificates()
    check_layers()
    check_common()
    print("PASS exact finite certificates and floating-point profile checks")


if __name__ == "__main__":
    main()
