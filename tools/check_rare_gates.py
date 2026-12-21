"""Verification for Rare gates and entropy transitions on very large Boolean blocks.

Python 3.10+ and mpmath. The tree checks use integers and fractions. The
polynomial identities use finite interpolation over the rationals. The
remaining high-precision calculations are diagnostics of finite expressions.
No floating-point result is needed by the proofs in the paper.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
from typing import NamedTuple

from mpmath import mp

mp.dps = 85


class Tree(NamedTuple):
    value: int
    ors: int
    occupied: int
    pairs: int
    quads: int
    replacements: int
    largest: int


def enumerate_trees(a, b, depth):
    """All ordered gate labellings. Each child value has denominator den."""
    trees = [Tree(a, 0, 0, 0, 0, 0, 0)]
    den = b
    for level in range(depth):
        size = 2**level
        grown = []
        for x, y in product(trees, repeat=2):
            xy = x.value * y.value
            ors = x.ors + y.ors
            grown.append(Tree(xy, ors, x.occupied + y.occupied,
                              x.pairs + y.pairs, x.quads + y.quads,
                              x.replacements + y.replacements,
                              max(x.largest, y.largest)))
            joined = (x.value + y.value) * den - xy
            pair = int(size == 1)
            quad = int(size == 2 and ors == 0)
            replacement = 0 if pair or quad else max(2, size // 2)
            grown.append(Tree(joined, ors + 1, size, pair, quad, replacement, size))
        den *= den
        trees = grown
    return den, trees


def real(x):
    return mp.mpf(x.numerator) / x.denominator


def exact_tree_checks(a, b):
    depth = 4
    n = 2**depth
    m = n // 2
    den, trees = enumerate_trees(a, b, depth)
    assert den == b**n and len(trees) == 2**(n-1)
    p = Q(a, b)
    r = 2/p - 1
    d = (2/p**2 - 1) / r
    counts = Counter()
    by_cell = {t: Counter() for t in (1, 2, 4)}
    values = Counter()
    growth = Q()
    for tree in trees:
        x = Q(tree.value, den)
        growth += x
        assert x >= p**(n - tree.ors)
        assert 1-x >= (1-p)**(1 + tree.ors)
        ratio = x / p**n
        assert p**(-tree.occupied) <= ratio <= p**(-2*tree.occupied)
        new_j = tree.pairs + tree.quads + tree.replacements
        ref = r**new_j * d**tree.quads
        assert ref <= ratio <= ref * p**(-4*tree.replacements)
        assert new_j + tree.quads <= tree.occupied
        if tree.replacements == 0:
            counts[new_j, tree.quads] += 1
        for t in by_cell:
            if tree.largest <= t:
                by_cell[t][tree.value] += 1
        values[tree.value] += 1
    assert growth == len(trees) * p
    predicted = Counter({
        (j, k): comb(m//2, k) * comb(m-2*k, j-k)
        for j in range(m+1) for k in range(min(j, m-j)+1)
    })
    assert predicted == counts
    assert sum(predicted.values()) == 5**(m//2)
    spectrum = sorted(values)
    assert [Q(v, a**n) for v in spectrum[:4]] == [
        1, r, r*d, r**2
    ]
    third = 2/p**3 - 2/p + 1
    assert r**2 < third < r**2*d
    assert values[third * a**n] == m

    # Compare by-cell partition sums to the unrestricted enumeration
    # restricted separately at each of three complete cell sizes.
    z = mp.mpf("0.1729")
    for t, exact in by_cell.items():
        _, small = enumerate_trees(a, b, t.bit_length())
        assert sum(exact.values()) == len(small)**(m//t)
        inv_log_r = 1/mp.log(real(r))

        def term(value, power):
            return z**(mp.log(mp.mpf(value)/a**power) * inv_log_r)

        direct = mp.fsum(mult * term(v, n) for v, mult in exact.items())
        cell = mp.fsum(term(s.value, 2*t) for s in small)
        assert mp.almosteq(direct, cell**(m//t), rel_eps=mp.mpf("1e-72"))

    # At a small block size, mix the exact conditional masses per word.
    k = 15
    weights = [sum(mult * x**i * (den-x)**(k-i)
                   for x, mult in values.items()) for i in range(k+1)]
    assert sum(comb(k, i) * w for i, w in enumerate(weights)) == den**k*len(trees)
    assert max(weights[1:k]) == max(weights[1], weights[k-1])
    assert all(weights[i]**2 <= weights[i-1]*weights[i+1] for i in range(1, k))
    if 2*a == b:
        assert weights == weights[::-1]
    mass = sum(comb(k, i)*weights[i] for i in range(1, k))
    collision = Q(sum(comb(k, i)*weights[i]**2 for i in range(1, k)), mass**2)
    print(f"p={p}: {len(trees)} labellings, {len(values)} parameters, "
          f"{sum(counts.values())} retained. H2(k=15)={mp.nstr(-mp.log(real(collision)), 12)}")
    return values, den


def square_modulus(coeff, t, cosine):
    """|sum c_j z^j|^2 via division-free Chebyshev recursion."""
    cheb = [1, cosine]
    for _ in range(2, len(coeff)):
        cheb.append(2*cosine*cheb[-1] - cheb[-2])
    return sum(ci*cj*t**(i+j)*cheb[abs(i-j)]
               for i, ci in enumerate(coeff) for j, cj in enumerate(coeff))


def separation_certificate():
    """Bivariate polynomial identity by interpolation in x and u."""
    # 48*t^-2 times the squared-modulus identity, after t=1/(1+x),
    # has bidegree at most (6,3). The discriminant has degree at most 10.
    for x in range(11):
        t = Q(1, x+1)
        a2 = 36*x**4 + 192*x**3 + 300*x**2 + 168*x + 24
        a1 = 42*x**4 + 216*x**3 + 216*x**2 + 48*x
        a0 = 3*x**6 + 12*x**5 + 48*x**4 + 72*x**3 + 8*x**2 + 8*x
        p = 0
        for c in (36, 336, 1497, 3792, 4800, 2480, 112, 96, 320, 64):
            p = x*p + c
        assert 4*a2*a0 - a1**2 == 12*x*p
        for u in range(4):
            A2 = square_modulus([-1, 2, 1], t, 1-u) / (4*t**2)
            B2 = square_modulus([1, -1, 3, 1], t, 1-u) / (16*t**4)
            left = 48/t**2 * (A2+B2-1-t*t + (1-t)/6)
            right = a2*u*u - a1*u + a0 + 24*(1+x)**3*u*u*(1-u) + 6*x**5*u
            assert left == right

    assert Q(17, 6)**4 > 4**3
    assert Q(7, 2)**4 > Q(21, 4)**3
    assert Q(13, 9)**3 > 3
    print("Separation certificate: exact (6,3) modulus identity and degree-10 discriminant.")


def counted_term_identity():
    """Check the exact binomial change of measure at nonzero integer shifts."""
    m, j = 16, 5
    p = Q(j, m)
    z = p / (1-p)
    for b in range(m//2+1):
        for c in range(m-2*b+1):
            i = c+b-j
            x = Q(comb(m-2*b, c), comb(m, j))
            tilted = x * p**(c-j) * (1-p)**(j-c-2*b)
            assert x == tilted * z**(b-i) / (1+z)**(2*b)
    print("Exact shifted binomial identity on all 81 admissible pairs for m=16, j=5.")


def periodic_kernel(r, L, V, offset):
    # The diagnostic uses a fixed real-space truncation and checks the
    # result against the Fourier sum separately.
    shift = offset - mp.floor(offset)
    return mp.fsum(mp.exp(L*(i+shift) - V*r**(i+shift)) for i in range(-20, 14))


def poisson_average(r, tau, L, V, D, phase):
    weight = mp.exp(-D)
    total = mp.mpf(0)
    limit = int(mp.ceil(D + 22*mp.sqrt(D) + 55))
    for b in range(limit+1):
        total += weight * periodic_kernel(r, L, V, phase + tau*b)
        weight *= D / (b+1)
    return total


def transformed_average(r, tau, L, V, D, phase):
    s = L / mp.log(r)
    total = mp.mpf(1)
    for h in range(1, int(mp.ceil(5*s))+50):
        t = 2*mp.pi*h/mp.log(r)
        ratio = mp.gamma(s - 1j*t) / mp.gamma(s)
        coefficient = ratio * V**(1j*t) * mp.exp(D*(mp.expjpi(2*h*tau)-1))
        total += 2*mp.re(coefficient * mp.expjpi(2*h*phase))
    return total


def two_type_local(m, j, r, tau, V, bmax, radius):
    """Direct T_{j+i,b}/P via falling factorials evaluated at high precision."""
    # Quotients are expressed by small changes to the three factorials
    # rather than by forming an enormous central binomial coefficient.
    total = mp.mpf(0)
    factorials = {}

    def lg(n):
        if n not in factorials:
            factorials[n] = mp.loggamma(n+1)
        return factorials[n]

    for b in range(min(m//2, bmax)+1):
        log_count = (lg(m//2) - lg(b) - lg(m//2-b)
                     + lg(m-2*b) - lg(m) + lg(j) + lg(m-j))
        for l in range(-radius, radius+1):
            i = l - int(mp.floor(tau*b))
            c = j+i-b
            if 0 <= c <= m-2*b:
                x = i+tau*b
                log_term = (log_count - lg(c) - lg(m-2*b-c)
                            + x*mp.log(r) - V*r**x)
                total += mp.exp(log_term)
    return total


def critical_diagnostics():
    r = mp.mpf(3)
    d = mp.mpf(7)/3
    theta = mp.mpf(2)/3
    tau = mp.log(d)/mp.log(r)
    beta_star = tau/(1+tau)
    beta_third = 1 - mp.log(3)/mp.log(13)
    print("Fair exponents:", mp.nstr(theta/(1+theta), 12),
          mp.nstr(beta_star, 12), mp.nstr(beta_third, 12))
    target = 2 + d/(2*r**theta)
    print("First tie, finite S/A_j and Poisson estimate. Limit", mp.nstr(target, 16))
    for exponent in (10, 25, 50, 80):
        m, j = 2**exponent, 2**(2*exponent//5)
        V = mp.log(r*(m-j)/(j+1))/(r-1)
        L = mp.log(r*(m-j)/j)
        D = d*j*mp.exp(-tau*L)/2
        direct = two_type_local(m, j, r, tau, V, 60, 15)
        wider = two_type_local(m, j, r, tau, V, 84, 21)
        assert mp.almosteq(direct, wider, rel_eps=mp.mpf("1e-23"))
        ref = mp.exp(D) * poisson_average(r, tau, L, V, D, mp.mpf(0))
        print(f"  log2(m)={exponent}: {mp.nstr(wider*mp.exp(V), 16)},"
              f" {mp.nstr(ref*mp.exp(V), 16)}")
    print("Gamma coefficients versus the Poisson periodic sum, fair bias")
    for exponent in (18, 48, 90):
        m = 2**exponent
        j = int(mp.nint(mp.mpf(m)**mp.mpf("0.475")))
        L = mp.log(r*(m-j)/j)
        V = mp.log(m)/2
        D = d*j*mp.exp(-tau*L)/2
        s = L/mp.log(r)
        G = mp.gamma(s)/(mp.log(r)*V**s)
        errors = []
        for phase in (mp.mpf(0), mp.mpf("0.173"), mp.mpf("0.8")):
            direct = poisson_average(r, tau, L, V, D, phase) / G
            transformed = transformed_average(r, tau, L, V, D, phase)
            errors.append(abs(direct-transformed))
        print(f"  log2(m)={exponent}: maximum absolute discrepancy {mp.nstr(max(errors), 4)}")
        assert max(errors) < mp.mpf("1e-35")


def expansion_checks():
    """Check the ordering polynomial and a saddle expansion independently."""
    for r in range(3, 9):
        first = Q(r*r + 2*r - 1, 2)
        second = Q(r**3 + 3*r**2 - r + 1, 4)
        third = Q(r*(r*r + 1), 2)
        assert 4*r*(first**2/r - third) == -(r*r-1)*(r*r-4*r+1)
        assert 26*r*(r*r+1) - 60*second == (r-3)*(11*r*r-12*r+5)
    assert 15**5 > 2*13**5
    print("Fourth type and interaction. Residual coefficient, expected coefficient")
    for p in (mp.mpf("0.5"), 1-1/mp.sqrt(3), mp.mpf("0.25")):
        r = 2/p - 1
        costs = [mp.log(x)/mp.log(r) for x in
                 (2/p**2-1, 2/p**3-2/p+1, (1-(1-p)**4)/p**4)]
        e1, e2, e3 = costs
        z0 = mp.mpf("1e-18")
        jfrac = z0/(1+z0)

        def stats(v):
            z = z0 * mp.exp(v)
            polynomial = (1+z)**2 + z**e1 + 2*z**e2 + z**e3
            derivative = (2*z*(1+z) + e1*z**e1 + 2*e2*z**e2 + e3*z**e3)
            return mp.log(polynomial)/2, derivative/(2*polynomial)

        saddle = mp.findroot(lambda v: stats(v)[1] - jfrac, (-mp.mpf("0.01"), 0))
        rate = stats(saddle)[0] - mp.log1p(z0) - jfrac*saddle
        residual = (rate-z0**e1/2-z0**e2-z0**e3/2) / z0**(2*e1-1)
        expected = -(e1**2)/8
        assert abs(residual-expected) < mp.mpf("0.002")
        print(f"  p={mp.nstr(p, 10)}: {mp.nstr(residual, 13)}, {mp.nstr(expected, 13)}")


def uniform_certificate():
    """Exact rational bounds in the uniform separation estimate."""
    assert Q(83521, 82944) > Q(1001, 1000)**4
    assert Q(28, 27) > Q(1001, 1000)**4
    assert Q(2197, 2187) > Q(1001, 1000)**3
    assert Q(8, 729) > Q(1, 100)
    assert Q(1, 1001) > Q(8, 10000)
    assert Q(1, 101) > Q(32, 10000)
    assert Q(1, 18) > Q(24, 10000)
    assert 2**20 < 3**13
    assert 240**2 * 10 < 760**2
    assert 6*Q(76, 100)**9 < 1
    for r in map(Q, range(3, 11)):
        a = 1 + (r-1/r)/2
        b = 1 + (r-1/r)*(1-1/r)/4
        assert 36*r*r*(b-r/4-Q(25, 36)) == (r-3)*(2*r-3)
        assert 4*r**2*(a*a-r*b) == (r-1)*(r*r+4*r-1)
        assert 8*r**3*(r*r*b-a**3) == (r*r-1)*(r**4-10*r*r+6*r-1)
    triples = 0
    for h in range(1, 65):
        for i in range(3*h//4+1, h):
            for j in range(h//3+1, h):
                if 2*i <= h+j or 2*h+j <= 3*i:
                    continue
                assert h-i >= 2 and h >= 9 and j < i
                u = {2*h: 1, h: 2, 0: -1, h+i: -2}
                v = {3*h: 1, 2*h: 3, h: -1, 0: 1, 2*h+j: -4}
                w = {0: 1, h: -1, h+i: 1, 2*h+i: 1, 2*h+j: -2}
                residual = Counter(v)
                for k, c in u.items():
                    residual[k] -= c
                    residual[k+h] -= c
                assert residual == Counter({k: 2*c for k, c in w.items()})
                assert sum(c*c for c in u.values()) == 10
                assert sum(c*c for c in w.values()) == 8
                triples += 1
    print(f"Uniform separation margins and {triples} degree triples checked.")


def outward(x, upper):
    scale = 10**14
    sign = -1 if upper else 1
    return Q(sign*((sign*x.numerator*scale)//x.denominator), scale)


def log_bounds(x):
    """Enclose the logarithm by the atanh series with a geometric tail."""
    z = (x-1)/(x+1)
    assert 0 < z <= Q(10, 11)
    n = 200
    value = 2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    tail = 2*z**(2*n+1)/((2*n+1)*(1-z*z))
    return outward(value, False), outward(value+tail, True)


def one_orientation():
    """Enclose both limiting moduli by rational intervals."""
    from math import factorial

    def a(r):
        return 1 + (r-1/r)/2

    def b(r):
        return 1 + (r-1/r)*(1-1/r)/4

    r0 = Q("20.17053652379")
    r1 = Q("20.17053652380")
    assert a(r0)**5 < r0**4 and a(r1)**5 > r1**4
    assert 5 < b(Q(20)) < b(Q(21)) < 6 and 6**5 < 20**3
    lo = outward(2 + log_bounds(b(r0))[0]/log_bounds(r1)[1], False)
    hi = outward(2 + log_bounds(b(r1))[1]/log_bounds(r0)[0], True)
    assert Q("2.58402838312") < lo < hi < Q("2.58402838313")

    def atan_inv(d, n):
        return sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(n))

    # Machin's formula, then alternating Taylor sums on [0,1].
    pi0 = 16*atan_inv(5, 14) - 4*atan_inv(239, 15)
    pi1 = 16*atan_inv(5, 15) - 4*atan_inv(239, 14)
    arg0 = outward(2*pi0*(13-5*hi), False)
    arg1 = outward(2*pi1*(13-5*lo), True)
    assert 0 < arg0 < arg1 < 1

    def cosine(x, n):
        return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n))

    def decay(x, n):
        return sum((-x)**j/factorial(j) for j in range(n))

    y0 = outward((1-cosine(arg0, 9))/2, False)
    y1 = outward((1-cosine(arg1, 8))/2, True)
    assert 0 < y0 < y1 < 1
    m0 = decay(y1, 12)
    m1 = decay(y0, 13)
    assert Q("0.9402287816") < m0 < m1 < Q("0.9402287817")
    assert Q("0.8840301618") < m0*m0 < m1*m1 < Q("0.8840301619")
    print("One orientation: frequency-five modulus in (0.9402287816, 0.9402287817).")
    print("Two orientations: frequency-five modulus in (0.8840301618, 0.8840301619).")


def orientation_cells():
    """Finite cell characteristic function at the critical order, C=1."""
    r = mp.findroot(lambda r: (1+(r-1/r)/2)**5-r**4, (20, 21))
    e2 = 2 + mp.log(1+(r-1/r)*(1-1/r)/4, r)
    phase = mp.exp(10*mp.pi*mp.j*e2)
    for count in (1, 2):
        limiting = mp.exp(count*(phase.real-1)/2)
        values = []
        for n in (24, 60, 120):
            m = mp.mpf(2)**n
            z = m**(-1/e2)
            old = (1+z)**2 + z**mp.mpf("1.8")
            psi = (old+count*z**e2*phase)/(old+count*z**e2)
            modulus = abs(psi)**(m/2)
            values.append(mp.nstr(modulus, 14))
        assert abs(modulus-limiting) < mp.mpf("1e-12")
        print(f"  orientations={count}, m=2^(24,60,120), cell moduli: {', '.join(values)}")


def main():
    print("Exact identities and enumeration, with high-precision cell checks")
    separation_certificate()
    uniform_certificate()
    one_orientation()
    counted_term_identity()
    for a, b in ((1, 2), (1, 4), (2, 5)):
        exact_tree_checks(a, b)
    print("Finite numerical diagnostics, not bounds on convergence rates")
    orientation_cells()
    critical_diagnostics()
    expansion_checks()


if __name__ == "__main__":
    main()
