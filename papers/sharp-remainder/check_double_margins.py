"""A second, untruncated certificate for the two-atom comparison margins.

Run with Python 3.10 or later. All operations use exact rationals.
We solve the cleared recurrences column by column and bound the actual
rational residuals, including both derivatives, by a homogeneous change
of variable. No numerical coefficients or external files are needed.
"""

from fractions import Fraction as Q


ORDER = 18
LEFT, RIGHT = Q(7, 20), Q(13, 25)
ONE, X = [Q(1)], [Q(0), Q(1)]


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def add(*parts):
    result = [Q(0)]*max(map(len, parts))
    for p in parts:
        for i, a in enumerate(p):
            result[i] += a
    while len(result) > 1 and not result[-1]:
        result.pop()
    return result


def times(c, p):
    return [c*a for a in p]


def mul(*parts):
    result = ONE
    for p in parts:
        tmp = [Q(0)]*(len(result)+len(p)-1)
        for i, a in enumerate(result):
            if a:
                for j, b in enumerate(p):
                    tmp[i+j] += a*b
        result = tmp
    return result


def der(p):
    return [i*p[i] for i in range(1, len(p))] or [Q(0)]


def strip(p, k):
    require(len(p) > k and not any(p[:k]), f"not divisible by x^{k}")
    return p[k:]


V = times(Q(1, 2), X)
C = add(ONE, times(-1, X))
L = add(ONE, times(-1, V))
T = mul(X, L)


def at_T(p):
    result = [Q(0)]
    for a in reversed(p):
        result = add(mul(result, T), [a])
    return result


def solve(rhs, direct, shifted):
    """Solve direct*f - shifted*f(T) = rhs through degree 19."""
    fit = []
    rem = rhs
    xi = ti = ONE
    for i in range(ORDER+1):
        column = add(mul(direct, xi), times(-1, mul(shifted, ti)))
        pivot = strip(column, i+1)[0]
        require(pivot > 0, "singular diagonal")
        coeff = strip(rem, i+1)[0]/pivot
        fit.append(coeff)
        rem = add(rem, times(-coeff, column))
        xi, ti = mul(xi, X), mul(ti, T)
    rebuilt = add(rhs, mul(shifted, at_T(fit)), times(-1, mul(direct, fit)))
    require(rem == rebuilt, "full residual")
    strip(rem, ORDER+2)
    return fit, rem


def polynomials():
    M, N = solve(X, L, mul(C, L))
    F, U = solve(add(mul(V, C), times(-1, mul(V, C, L, at_T(M)))),
                 mul(L, L), mul(C, L))
    G, W = solve(add(mul(V, V, add([2], times(-1, V))),
                     times(-2, mul(V, V, C, L, L, at_T(der(M))))),
                 mul(L, L), mul(C, C, L))
    require(M[:3] == [1, Q(1, 3), Q(5, 24)], "M")
    require(F[:3] == [0, Q(1, 12), Q(1, 24)], "F")
    require(G[:3] == [0, Q(1, 6), Q(1, 5)], "G")
    return M, F, G, N, U, W


def homogeneous(p, left, right, n):
    """Coefficients of (1+t)^n p((left + right*t)/(1+t))."""
    out, power = [Q(0)], ONE
    for i in range(n, -1, -1):
        coef = p[i] if i < len(p) else Q(0)
        out = add(mul(out, [left, right]), times(coef, power))
        power = mul(power, [1, 1])
    return out + [Q(0)]*(n+1-len(out))


def bounds(p, den=ONE, left=Q(0)):
    n = max(len(p), len(den))-1
    numer = homogeneous(p, left, RIGHT, n)
    denom = homogeneous(den, left, RIGHT, n)
    require(min(denom) > 0, "nonpositive denominator coefficient")
    ratios = [a/b for a, b in zip(numer, denom, strict=True)]
    return min(ratios), max(ratios)


def enclosure(name, low, high):
    print(name, (low*10**12)//1, -((-high)*10**12//1))


def main():
    M, F, G, N, U, W = polynomials()
    # N/L = R_M, D/L^2 = R_M', E/L^3 = R_M''.
    D = add(mul(L, der(N)), times(Q(1, 2), N))
    E = add(mul(L, der(D)), D)
    eps = Q(1, 10000)
    print("Cleared degrees M F G:", len(N)-1, len(U)-1, len(W)-1)
    print("All following enclosures are scaled by 10^12.")
    for name, p, k, den, tol in (
        ("R_M/x^3", N, 3, L, eps),
        ("R_M'/x^2", D, 2, mul(L, L), eps),
        ("R_M''/x", E, 1, mul(L, L, L), 10*eps),
        ("R_F/x^3", U, 3, mul(L, L), eps),
        ("R_G/x^3", W, 3, mul(L, L), eps),
    ):
        lo, hi = bounds(strip(p, k), den)
        require(-tol < lo <= hi < tol, name)
        enclosure(name, lo, hi)

    alpha = strip(add(F, times(Q(-1, 12), X)), 2)
    beta = strip(add(G, times(Q(-1, 6), X)), 2)
    gamma = strip(mul(V, add([Q(1, 3)], times(-1, der(M)))), 2)
    for name, p, target, sign in (
        ("beta+gamma", add(beta, gamma), Q(4, 1000), 1),
        ("alpha-beta-gamma", add(alpha, times(-1, beta), times(-1, gamma)),
         Q(24, 1000), -1),
        ("beta-alpha", add(beta, times(-1, alpha)), Q(28, 100), 1),
    ):
        lo, hi = bounds(p, left=LEFT)
        slope_lo, slope_hi = bounds(der(p), left=LEFT)
        require(min(sign*slope_lo, sign*slope_hi) > 0, "derivative sign")
        endpoint = LEFT if sign > 0 else RIGHT
        actual = sum(a*endpoint**i for i, a in enumerate(p))
        require(actual == lo and lo > target, name)
        enclosure(name, lo, hi)
        enclosure("derivative", slope_lo, slope_hi)
    lo, hi = bounds(der(der(M)))
    require(bounds(der(der(der(M))))[0] > 0, "M'''")
    require(lo == Q(5, 12), "convexity")
    enclosure("M''", lo, hi)
    print("PASS")


if __name__ == "__main__":
    main()
