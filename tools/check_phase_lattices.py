"""Checks for Drifting orders and local fluctuations of Boolean layer sizes.

Python 3.10+ and mpmath. The exact checks use integer or rational arithmetic.
The independent Fourier, moment and finite-sum comparisons are diagnostics.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial

from mpmath import mp

mp.dps = 85


def parameters(a, b, levels):
    """Integer numerators for every ordered AND/OR labelling."""
    values = Counter({a: 1})
    den = b
    for _ in range(levels):
        grown = Counter()
        for x, nx in values.items():
            for y, ny in values.items():
                grown[x*y] += nx*ny
                grown[(x+y)*den - x*y] += nx*ny
        den *= den
        values = grown
    return values, den


def exact_layers(a, b, k):
    """Check normalized layers and q=2 collision directly on the finite tree."""
    values, den = parameters(a, b, 3)
    assert sum(values.values()) == 128 and den == b**8
    masses = [sum(mult*x**i*(den-x)**(k-i) for x, mult in values.items())
              for i in range(k+1)]
    assert sum(comb(k, i)*w for i, w in enumerate(masses)) == 128*den**k
    assert all(masses[i]**2 <= masses[i-1]*masses[i+1] for i in range(1, k))
    if 2*a == b:
        assert masses == masses[::-1]
    total = sum(comb(k, i)*masses[i] for i in range(1, k))
    collision = sum(comb(k, i)*masses[i]**2 for i in range(1, k))
    pairs = 0
    for x, nx in values.items():
        for y, ny in values.items():
            h = x*y
            l = (den-x)*(den-y)
            pairs += nx*ny*((h+l)**k-h**k-l**k)
    assert collision == pairs
    print(f"Exact p={a}/{b}, k={k}: 128 trees, {k-1} layers, "
          f"collision by both counts. H2={mp.nstr(mp.log(total**2)-mp.log(pairs), 13)}.")

    v = mp.mpf("0.71")
    t = mp.exp(-v)
    eta = v/mp.log(k)
    q = 1+eta
    lambdas = [(mp.mpf(x)*k/den, w) for x, w in values.items()]
    analytic = mp.fsum(w*mp.exp(-(1-t)*z)*(-mp.expm1(-t*z)) for z, w in lambdas)
    # Compute Xi/i! recursively, keeping all ordered labellings in Xi.
    terms = [w*mp.exp(-z) for z, w in lambdas]
    pi_total = mp.mpf(0)
    powered = mp.mpf(0)
    factorized = mp.mpf(0)
    log_factorial = mp.mpf(0)
    for i in range(1, 5*k+201):
        for j, (z, _) in enumerate(lambdas):
            terms[j] *= z/i
        xi_div = mp.fsum(terms)
        mass = t**i*xi_div
        log_factorial += mp.log(i)
        log_xi = mp.log(xi_div) + log_factorial
        pi_total += mass
        powered += mp.exp(i*mp.log(t)+q*log_xi-log_factorial)
        factorized += mass/analytic * mp.exp(eta*(mp.log(mass/analytic)+log_factorial+v*i))
    err = max(abs(pi_total/analytic-1), abs(powered/(analytic**q*factorized)-1))
    assert err < mp.mpf("1e-65")
    print("  Finite Poisson identity and entropy factorization, relative error", mp.nstr(err, 5))


def cell_comparison():
    """Direct periodized mixture versus independent one-cell Fourier coefficients."""
    r = mp.mpf(3)
    m = 16
    j = 4
    V = mp.mpf("3.4")
    t = mp.mpf("0.63")
    alpha = 1-t
    costs = [mp.log(mp.mpf(x), r) for x in (7, 13, 15)]

    def cell(z):
        return [(mp.mpf(0), (1+z)**2), (costs[0], z**costs[0]),
                (costs[1], 2*z**costs[1]), (costs[2], z**costs[2])]

    def derivative(z):
        rows = cell(z)
        return (m//2)*(2*z*(1+z)+mp.fsum(e*w for e, w in rows))/mp.fsum(w for _, w in rows)

    z = mp.findroot(lambda x: derivative(x)-j, (mp.mpf("0.1"), mp.mpf("0.4")))
    s = -mp.log(z, r)
    raw = cell(z)
    normalizer = mp.fsum(w for _, w in raw)
    rows = [(e, w/normalizer) for e, w in raw]
    assert abs(derivative(z)-j) < mp.mpf("1e-75")
    n = m//2
    states = []
    for k1 in range(n+1):
        for k2 in range(n-k1+1):
            for k3 in range(n-k1-k2+1):
                counts = (n-k1-k2-k3, k1, k2, k3)
                phase = mp.frac(mp.fsum(e*k for (e, _), k in zip(rows, counts)))
                pr = factorial(n)*mp.fprod(w**k/factorial(k) for (_, w), k in zip(rows, counts))
                states.append((phase, pr))
    assert abs(mp.fsum(w for _, w in states)-1) < mp.mpf("1e-75")
    direct = [mp.mpf(0)]*22
    y = mp.mpf("0.23")
    moment = mp.mpf(0)
    normal = mp.mpf(0)
    for phase, pr in states:
        for l in range(-120, 8):
            x = phase+l
            R = V*r**x
            weight = pr*z**(-x)*mp.exp(-R)
            normal += weight
            moment += weight*mp.exp(y*(R-s)/mp.sqrt(s))
            term = weight*mp.exp(-t*R/alpha)
            for i in range(len(direct)):
                direct[i] += term
                term *= t*R/(alpha*(i+1))

    char = []
    for h in range(1, 81):
        char.append(mp.fsum(w*mp.expjpi(2*h*e) for e, w in rows)**n)

    def periodic(u, H):
        total = mp.mpf(1)
        for h, coeff in enumerate(char, 1):
            vh = 2*mp.pi*h/mp.log(r)
            total += 2*mp.re(mp.gamma(u-mp.j*vh)/mp.gamma(u)*H**(mp.j*vh)*coeff)
        return total

    base = periodic(s, V)
    errors = [abs(normal*mp.log(r)*V**s/mp.gamma(s)-base)]
    for i, prob in enumerate(direct):
        mass = mp.rf(s, i)/factorial(i)*alpha**s*t**i
        errors.append(abs(prob/normal-mass*periodic(s+i, V/alpha)/base))
    z1 = 1-y/mp.sqrt(s)
    mgf = mp.exp(-y*mp.sqrt(s))*z1**(-s)*periodic(s, V*z1)/base
    errors.append(abs(mgf-moment/normal))
    assert max(errors) < mp.mpf("1e-55")
    print(f"{len(states)} phase histograms, 22 local probabilities and the mixing MGF.")
    print("  Maximum direct/Fourier error", mp.nstr(max(errors), 5))


def atomic_and_continuous():
    """Test the limiting discrete distribution and the smoothing step."""
    U = mp.mpf("0.035")
    t = mp.mpf("0.67")
    alpha = 1-t
    phase = mp.mpf("0.125")
    xi = mp.mpf("0.19")
    poisson = mp.mpf("0.5")

    def periodic(width, x):
        def term(h):
            rotated = mp.exp(poisson*(mp.expjpi(2*h*xi)-1))
            return mp.exp(-2*mp.pi**2*h*h*width)*mp.re(mp.expjpi(2*h*x)*rotated)
        return 1+2*mp.fsum(term(h) for h in range(1, 33))

    def phi(x):
        return mp.exp(-x*x/2)/mp.sqrt(2*mp.pi)

    normal = periodic(U, phase)
    atoms = []
    for k in range(50):
        pr = mp.exp(-poisson)*poisson**k/factorial(k)
        center = mp.frac(phase+k*xi)
        for l in range(-5, 7):
            value = (center-l)/mp.sqrt(U)
            atoms.append((value, pr*phi(value)/(mp.sqrt(U)*normal)))
    errors = [abs(mp.fsum(w for _, w in atoms)-1)]
    for x in map(mp.mpf, ("-2.5", "-0.3", "0", "1.1", "2.7")):
        mgf = mp.exp(x*x/2)*periodic(U, phase-mp.sqrt(U)*x)/normal
        errors.append(abs(mp.fsum(w*mp.exp(x*z) for z, w in atoms)-mgf))
        direct = mp.fsum(w*phi((x-mp.sqrt(t)*z)/mp.sqrt(alpha)) for z, w in atoms)/mp.sqrt(alpha)
        formula = phi(x)*periodic(alpha*U, phase-mp.sqrt(t*U)*x)/normal
        errors.append(abs(direct-formula))
    assert max(errors) < mp.mpf("1e-58")
    print("Atomic and smoothed non-Gaussian limits, maximum error", mp.nstr(max(errors), 5))


def pell():
    """Exact identities and inequalities for the two different limits."""
    checks = 0
    for h in range(-24, 25):
        for n in range(-24, 25):
            h1 = 7*h+8*n
            n1 = 6*h+7*n
            assert 3*h1*h1-4*n1*n1 == 3*h*h-4*n*n
            if h:
                assert abs(3*h*h-4*n*n) >= 1
            # 4*tau times the second limiting form, tau^2=3/4.
            assert 21*h*h+28*n*n-48*h*n == (-3*h+4*n)**2+12*(n-h)**2
            checks += 1
    assert 7**2-3*4**2 == 1
    assert Q(3, 4) > Q(5, 6)**2
    assert 2*9*Q(5, 6) == 15 and 10/(2*Q(5, 6)) == 6
    exp15_lower = sum(Q(15**j, factorial(j)) for j in range(27))
    u = 1/exp15_lower
    assert (1+2*u/(1-u))**2-1 < Q(2, 10**6)
    exp6_upper = sum(Q(6**j, factorial(j)) for j in range(16))
    exp6_upper += Q(6**16, factorial(16))/(1-Q(6, 17))
    assert exp6_upper < 500
    print(f"{checks} exact Pell and form identities. The rational oscillation bounds hold.")

    tau = mp.sqrt(3)/2
    unit = 7+4*mp.sqrt(3)
    r = mp.findroot(lambda r: mp.log(1+(r-1/r)/2)/mp.log(r)-tau, (100, 220))
    print("  Realizing bias p", mp.nstr(2/(1+r), 17))
    for y2, shortest in [(1/(2*tau), tau), ((1+1/tau)/(2*(1-tau)), 1/(4*tau))]:
        def form(h, n):
            return (h+n/tau)**2/(4*y2)+y2*(tau*h-n)**2

        # At both phases the torus form is diagonal in a unimodular basis.
        if shortest == tau:
            basis = ((1, 0), (0, 1))
        else:
            basis = ((1, 1), (-4, -3))
        (a, b), (c, d) = basis
        assert abs(a*d-b*c) == 1
        assert abs(form(a, b)-shortest) < mp.mpf("1e-75")
        assert abs(form(c, d)-1/shortest) < mp.mpf("1e-75")
        assert abs(form(a+c, b+d)-shortest-1/shortest) < mp.mpf("1e-75")
        y = mp.sqrt(y2)
        if y < 1:
            y *= unit
        first = mp.exp(-2*mp.pi**2*shortest)
        other = mp.exp(-2*mp.pi**2/shortest)
        # A one-mode approximation, with explicit analytic bound on the remainder.
        approx = 2*first/mp.pi
        error = first**4/(1-first**5)+other/(1-other**3)
        print(f"  phase y={mp.nstr(y, 12)}, one-mode TV={mp.nstr(approx, 12)}, "
              f"tail bound {mp.nstr(error, 6)}.")


def main():
    exact_layers(1, 2, 64)
    exact_layers(1, 3, 192)
    cell_comparison()
    atomic_and_continuous()
    pell()


if __name__ == "__main__":
    main()
