"""Finite sign certificates and an independent check of the pair correction.

Use Python 3.10 or later with assertions enabled. The functions ending at
real_error use integers and rational numbers. The final comparison is a
diagnostic in Decimal arithmetic and is not used as a theorem certificate.
The example is the two-atom reference law, rho=0 and beta=1.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import factorial


def scaled_coefficients(n):
    """Compute a_i = (i+2)! g_i by forward integer substitution."""
    a = [2 * factorial(i + 1) for i in range(n + 1)]
    for i in range(1, n):
        term = i * (i + 3) * a[i] // 2
        for d in range(2, min(i + 1, n + 1 - i) + 1):
            a[i + d - 1] += term
            # Consecutive binomial coefficients give an exact quotient.
            term, rem = divmod(-(i + d + 2) * (i + 1 - d) * term, d + 1)
            assert rem == 0
    assert a[:4] == [2, 4, 20, 148]
    return a


def signs(a, limit):
    """J_n = 2^n (n+2)! E_n(1/2). Each change gives a positive zero."""
    j = 4
    count = [0] * 4
    for n in range(limit + 1):
        if n:
            assert j != 0 and a[n] != 0
            if j * a[n] < 0:
                count[n % 4] += 1
        j = 2 * (n + 3) * (j - a[n])
    return count


def interval(q, scale):
    num = scale * q.numerator
    return num // q.denominator, -(-num // q.denominator)


def product(x, y, scale):
    values = [u * v for u in x for v in y]
    return min(values) // scale, -(-max(values) // scale)


def polynomial(coeff, x, scale):
    lower = upper = 0
    for v, w in reversed(coeff):
        lower, upper = product((lower, upper), x, scale)
        lower += v
        upper += w
    return lower, upper


def real_error(a, n, w):
    """Enclose E_n(w) on a binary mesh. This does not use the Borel series."""
    scale = 1 << (2 * n + 200)
    coeff = [interval(F(a[i], factorial(i + 2)), scale) for i in range(n)]
    # Coefficient norm of 2w+(1-w)((1-2w)P(w-w^2)-P(w)).
    bound = 2 * scale
    for i, (v, z) in enumerate(coeff):
        bound += 2 * (3 * (1 << i) + 1) * max(abs(v), abs(z))
    # Its first possible degree is n+1. For x <= 1/n use sum x_i^2 = x.
    terminal = -(-bound // ((n - 1) * n**(n - 1)))
    start = interval(w, scale)
    x = start
    orbit = []
    while n * x[1] > scale:
        lo, hi = x
        assert 0 < lo <= hi <= scale // 2
        orbit.append(x)
        x = lo * (scale - lo) // scale, -(-hi * (scale - hi) // scale)
    lo, hi = polynomial(coeff, x, scale)
    val = lo - terminal, hi + terminal
    for lo, hi in reversed(orbit):
        v, z = product(val, (scale - 2 * hi, scale - 2 * lo), scale)
        val = (v + 2 * lo * scale // (scale - lo),
               z - (-2 * hi * scale // (scale - hi)))
    v, z = polynomial(coeff, start, scale)
    return (F(val[0] - z, scale), F(val[1] - v, scale))


def decimal(q):
    return D(q.numerator) / D(q.denominator)


RADIUS = D("6.28318530717958647692528676655900576839433879875021164194989")


def local_amplitude(a, n):
    # b_n/2 = Re(A_n) - R Im(A_n)/(2n) + O(n^-2)
    # b_(n+1)/2 = Im(A_n) + 3R Re(A_n)/(2n) + O(n^-2)
    u, v = [(RADIUS**j) * D(a[j]) / (2 * D(factorial(j+2) * factorial(j+1)))
            for j in (n, n+1)]
    return u + RADIUS * v / (2*n), v - 3 * RADIUS * u / (2*n)


def error_midpoint(a, n, center):
    w = F(RADIUS / center)
    lo, hi = real_error(a, n, w)
    assert decimal(hi - lo) < (-center).exp() / 10**15
    return decimal((lo + hi) / 2)


def test_pair(a, n):
    """Check the two-term asymptotics at L approximately n.

    Extract the local complex amplitude from b_n, b_(n+1) through first
    order. This avoids any independent numerical integration in the
    complex plane. The two real errors are separately enclosed above.
    """
    r = RADIUS
    e = [error_midpoint(a, k, D(n)) for k in (n, n + 1)]
    x, y = local_amplitude(a, n)
    amplitude = (x*x + y*y).sqrt()
    s = (y - x) / (D(2).sqrt() * amplitude)
    c = (x + y) / (D(2).sqrt() * amplitude)
    # beta=1, N-L negligible, hence nu=1.
    predicted = r / 2 + D(1) / 12 + D("1.5") * s*s + (r - D("0.5")) * c*s
    base = (2 * r * n**3).sqrt() * amplitude * (-D(n)).exp()
    observed = n * (((e[0]**2 + e[1]**2).sqrt() / base) - 1)
    print("N", n, "prediction %.8f observed %.8f discrepancy %.8f" %
          (predicted, observed, observed - predicted))


def endpoint_checks(a):
    """Sample the two limiting configurations in the parity rule.

    The orders displayed are a finite list, not certified global minimizers.
    Estimate the common amplitude from orders 2048 and 2049.
    """
    x, y = local_amplitude(a, 2048)
    amplitude = (x*x + y*y).sqrt()
    cases = [
        (D(1096), [1093, 1094, 1095, 1096], RADIUS/2 + D(1)/12),
        (D("1240.5"), [1239], -D(1)/24),
    ]
    for center, indices, endpoint in cases:
        needed = sorted(set(indices + [n+1 for n in indices]))
        errors = {n: error_midpoint(a, n, center) for n in needed}
        base = (2 * RADIUS * center**3).sqrt() * amplitude * (-center).exp()
        values = []
        for n in indices:
            pair = (errors[n]**2 + errors[n+1]**2).sqrt()
            values.append(center * (pair / base - 1))
        print("L", center, "orders", indices, "cluster endpoint %.8f candidates" % endpoint,
              ["%.8f" % value for value in values])


if __name__ == "__main__":
    assert __debug__, "Run with assertions enabled."
    a = scaled_coefficients(2049)
    for n in (64, 128, 256, 512, 1024, 2048):
        counts = signs(a, n)
        print("orders 1 through", n, "sign changes by residue", counts, "total", sum(counts))
    assert counts == [219, 282, 222, 286]
    with localcontext() as ctx:
        ctx.prec = 55
        for n in (64, 128, 256, 512, 1024):
            test_pair(a, n)
        endpoint_checks(a)
