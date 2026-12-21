"""Check the multiple-Gamma coefficients against an independent finite model.

Python 3 with mpmath. No stochastic simulation. For jumps of intensity
rho*y**(alpha-1) dy on (0,1), condition on the Poisson count and integrate
the simplex exactly by the Dirichlet integral. The omitted tail in this
series is bounded by the corresponding Poisson upper tail. The displayed
arithmetic uses ordinary high precision. Only the sum tail is bounded.
"""
from functools import lru_cache
from itertools import product
from math import factorial, prod

import mpmath as mp

mp.mp.dps = 70


def compositions(n):
    if n == 0:
        yield ()
    else:
        for j in range(1, n + 1):
            for rest in compositions(n - j):
                yield (j,) + rest


def gamma_coefficients(rho, order):
    """Exponentiate the multivariate log Gamma series by Euler's identity."""
    psi_base = [None] + [mp.polygamma(i, 1) for i in range(2*order)]
    psi_shift = [None] + [mp.polygamma(i, 1+rho) for i in range(2*order)]

    @lru_cache(maxsize=None)
    def log_coeff(index):
        degree = sum(index)
        numerator = -psi_shift[degree]
        if sum(j != 0 for j in index) == 1:
            numerator += psi_base[degree]
        return numerator / prod(factorial(j) for j in index)

    @lru_cache(maxsize=None)
    def coeff(index):
        degree = sum(index)
        if not degree:
            return mp.mpf(1)
        pieces = []
        for part in product(*(range(j+1) for j in index)):
            if not sum(part):
                continue
            left = tuple(i-j for i, j in zip(index, part))
            pieces.append(sum(part) * log_coeff(part) * coeff(left))
        return mp.fsum(pieces) / degree

    values = [mp.mpf(1)]
    for degree in range(1, order + 1):
        values.append(mp.fsum(
            rho**len(js) * coeff(tuple(i+1 for i in js)) / factorial(len(js))
            for js in compositions(degree)
        ))
    return values


def dirichlet_sum(rho, alpha):
    """Return P(sum <= 1) and a bound on the omitted positive tail."""
    mean = rho/alpha
    single = rho*mp.gamma(alpha)
    terms = [mp.exp(-mean)]
    poisson = terms[0]
    numerator = terms[0]
    n = 0
    while True:
        n += 1
        numerator *= single / n
        poisson *= mean / n
        terms.append(numerator/mp.gamma(1+n*alpha))
        if n > 2*mean:
            tail = poisson*mean/(n+1)/(1-mean/(n+2))
            if tail < mp.mpf("1e-55"):
                return mp.fsum(terms), tail


def check():
    print("Multiple-Gamma perturbation vs. compound Poisson Dirichlet law.")
    print("Errors after removing d(rho)=exp(-Euler*rho)/Gamma(1+rho).")
    print("Columns correspond to total logarithmic degrees 0 to 4.")
    for rho in map(mp.mpf, ("0.2", "0.55", "1")):
        leading = mp.exp(-mp.euler*rho)/mp.gamma(1+rho)
        coefficients = gamma_coefficients(rho, 4)
        first = ((mp.euler + mp.digamma(1+rho))**2
                 + mp.zeta(2) - mp.polygamma(1, 1+rho)) * rho/2
        assert abs(first-coefficients[1]) < mp.mpf("1e-60")
        if rho == 1:
            second = -1+(6-2*mp.zeta(2)-2*mp.zeta(3)-mp.zeta(4)/4)/2
            assert abs(second-coefficients[2]) < mp.mpf("1e-60")
        print("rho =", mp.nstr(rho, 5))
        for scale in (16, 32, 64, 128):
            alpha = mp.mpf(1)/scale
            probability, tail = dirichlet_sum(rho, alpha)
            assert tail < mp.mpf("1e-55")
            exact = probability/leading
            errors = []
            for degree in range(5):
                approx = mp.polyval(list(reversed(coefficients[:degree+1])), alpha)
                errors.append(abs(exact-approx))
            print(f"1/{scale:3d}", *(f"{float(err):.6e}" for err in errors))
            assert errors[-1] < 10*rho**2*alpha**5

    # Two analytic consistency checks for the leading coefficient.
    integral = mp.quad(lambda y: mp.log(1/y)*(-mp.log1p(-y))/y, [0, 0.5, 1])
    assert abs(integral-mp.zeta(3)) < mp.mpf("1e-60")
    tiny = mp.mpf("1e-15")
    limit = gamma_coefficients(tiny, 1)[1]/tiny**2
    assert abs(limit-mp.zeta(3)) < mp.mpf("1e-14")
    print("Logarithmic integral and the thin-intensity limit agree with zeta(3).")
    print("All comparisons passed. Bounds on the infinite sum omit < 1e-55.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
