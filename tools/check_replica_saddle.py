"""Independent numerical tests for both upper-tail formulas.

Use a toy compound Poisson process with jumps log(2) minus a Gamma(1/2,1)
variable, so that every conditional sum has an elementary gamma CDF.
Its upper edge agrees in shape with the entropy edge. The toy law allows
negative jumps. It is used only to check the saddle point computations.
"""
from math import comb, factorial, prod

import mpmath as mp

mp.mp.dps = 50
a = mp.log(2)


def tilted_moment(d, z):
    return mp.fsum(
        comb(d, j) * a**(d-j) * mp.rf(mp.mpf("0.5"), j) * (-1/(1+z))**j
        for j in range(d+1)
    )


def normalized_tail(n, z):
    """Sum gamma CDFs at the original rate with tilted Poisson weights."""
    y = n * tilted_moment(1, z)
    V = n * tilted_moment(2, z)
    factor = z * mp.sqrt(2 * mp.pi * V)
    radius = 12 * mp.sqrt(n)
    first = max(1, int(mp.floor(max(y/a, n-radius))))
    last = int(mp.ceil(n+radius))
    # Each conditional expectation under the tilt is in [0,1].
    # Multiply the standard Poisson Chernoff tail bound by the prefactor.
    tail = mp.exp(-radius**2/(2*(n+radius/3)))
    if n > radius:
        tail += mp.exp(-radius**2/(2*n))
    assert factor*tail < mp.mpf("1e-15")

    def term(k):
        d = k*a-y
        if d <= 0:
            return mp.mpf(0)
        log_count = -n+k*mp.log(n)-mp.loggamma(k+1)
        shape = mp.mpf(k)/2
        cdf = mp.gammainc(shape, 0, d, regularized=True)
        return cdf*mp.exp(log_count-z*d+shape*mp.log1p(z))

    return V, factor * mp.fsum(term(k) for k in range(first, last+1))


def coefficient(order, z):
    """Formal Gaussian expectation in the upper-tail expansion."""
    moment2 = tilted_moment(2, z)
    eta = [tilted_moment(j, z)/moment2 for j in range(2*order+3)]

    def expand(d, budget, power, factor):
        if d-2 > budget:
            total = power+budget
            assert total % 2 == 0
            normal = (-1)**(total//2) * prod(range(1, total, 2))
            return factor * (-1/z)**budget * normal
        return mp.fsum(
            expand(d+1, budget-m*(d-2), power+m*d,
                   factor*(eta[d]/factorial(d))**m/factorial(m))
            for m in range(budget//(d-2)+1)
        )

    return expand(3, 2*order, 0, mp.mpf(1))


def check():
    print("Upper tail in an independent shifted Gamma compound Poisson model.")
    print("Fixed saddle z=6. Columns show Q and errors at orders 0, 1, 2.")
    z = mp.mpf(6)
    p1, p2 = (coefficient(j, z) for j in (1, 2))
    v = tilted_moment(2, z)
    k3, k4 = (tilted_moment(j, z)/v for j in (3, 4))
    assert abs(p1-(k4/8-5*k3**2/24-k3/(2*z)-1/z**2)) < mp.mpf("1e-40")
    print("P1 =", mp.nstr(p1, 15), "P2 =", mp.nstr(p2, 15))
    for count in (128, 256, 512, 1024):
        V, Q = normalized_tail(mp.mpf(count), z)
        errors = Q-1, Q-1-p1/V, Q-1-p1/V-p2/V**2
        print(f"{count:5d}", *(f"{float(x):+.8e}" for x in (Q, *errors)))
        assert abs(errors[-1]) < 0.05/V**3

    lam = mp.mpf("0.05")
    print("Small time, nominal lambda = 0.05. Integer and half-integer phases.")
    for phase in (mp.mpf(0), mp.mpf("0.5")):
        theta = a/mp.sqrt(mp.pi*lam)*mp.fsum(
            mp.exp(-a**2*(j-phase)**2/lam) for j in range(-12, 13)
        )
        print("phase", phase, "limit", mp.nstr(theta, 12))
        previous = mp.inf
        for count in (256, 1024, 4096, 16384):
            n = count + phase
            V, Q = normalized_tail(n, mp.sqrt(n/lam))
            error = abs(theta-Q)
            print(f"{count:5d} {float(Q):+.8e} error={float(error):.6e}")
            assert error < previous
            previous = error
        assert previous < mp.mpf("0.015")
    print("Passed. Poisson truncation bounds < 1e-15. Ordinary 50-digit arithmetic.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
