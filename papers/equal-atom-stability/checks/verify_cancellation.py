"""Certified sign changes of real truncation errors using directed integers.

All intervals [l,h] store integer bounds for a quantity multiplied by SCALE.
The index N means that powers 0 through N-1 are retained.
"""
from fractions import Fraction as F
from math import comb


SCALE = 10**135
ORDER = 48
END = 1024


def ceiling(a, b):
    return -((-a)//b)


def interval(q):
    a = q.numerator * SCALE
    return a//q.denominator, ceiling(a, q.denominator)


def times(x, y):
    a, b = x
    c, d = y
    vals = (a*c, b*c, a*d, b*d)
    return min(vals)//SCALE, ceiling(max(vals), SCALE)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def coefficients(rho, n):
    g = []
    for j in range(n):
        rhs = 2 * sum(rho**k for k in range(j+1))
        for i in range(j//2, j):
            d = j+1-i
            multiplier = comb(i, d) + 2 * comb(i, d-1)
            rhs += (-1)**d * multiplier * g[i]
        g.append(rhs/(j+2))
    return g


def terminal_bound(rho, g):
    """Bound the difference between F and its degree ORDER polynomial."""
    # defect = 2w/((1-w)(1-rho*w)) + (1-2w)P(w-w*w)-P(w)
    p = [F(0)]*(2*ORDER+2)
    for i in range(ORDER+1):
        p[i] -= g[i]
        for j in range(i+1):
            term = (-1)**j * comb(i, j) * g[i]
            p[i+j] += term
            p[i+j+1] -= 2*term
    numerator = [F(0)]*(len(p)+2)
    numerator[1] = F(2)
    for j, c in enumerate(p):
        numerator[j] += c
        numerator[j+1] -= (1+rho)*c
        numerator[j+2] += rho*c
    assert not any(numerator[:ORDER+2])
    # |defect| <= B*w^2 on [0,1/END].
    bound = sum(abs(c) * F(1, END)**(j-2) for j, c in enumerate(numerator) if c)
    bound /= (1-F(1, END))**2
    # Sum w_i^2 = w <= 1/END, and averaging preserves the bound.
    return interval(bound/END)[1]


def polynomial(z, values, n):
    out = (0, 0)
    for c in reversed(values[:n]):
        out = plus(c, times(z, out))
    return out


def triple_source(x):
    # (4/w) log(1+w^2/(4(1-w))) = (8/w) atanh(h)
    # h = w^2/(8(1-w)+w^2), increasing on [0,1/2].
    a, b = x
    h = (a*a*SCALE//(8*SCALE*(SCALE-a)+a*a),
         ceiling(b*b*SCALE, 8*SCALE*(SCALE-b)+b*b))
    h2 = times(h, h)
    assert 2*h2[1] < SCALE
    power = h
    lower = upper = j = 0
    while power[1] > 2:
        lower += power[0]//(2*j+1)
        upper += ceiling(power[1], 2*j+1)
        power = times(power, h2)
        j += 1
    # The remaining positive terms have sum at most twice the first power.
    upper += 2*power[1]
    return 8*lower*SCALE//b, ceiling(8*upper*SCALE, a)


def error_interval(z, beta, coeff, n, terminal):
    """Enclose the true error independently of the Borel representation."""
    w = interval(z)
    orbit = []
    while END*w[1] > SCALE:
        orbit.append(w)
        a, b = w
        assert 0 < a <= b <= SCALE//2
        w = (a*(SCALE-a)//SCALE, ceiling(b*(SCALE-b), SCALE))
    remaining = plus(polynomial(w, coeff, ORDER+1), (-terminal, terminal))
    for a, b in reversed(orbit):
        if beta == 1:
            source = (2*a*SCALE//(SCALE-a), ceiling(2*b*SCALE, SCALE-b))
        else:
            source = triple_source((a, b))
        multiplier = (SCALE-(1+beta)*b, SCALE-(1+beta)*a)
        remaining = plus(source, times(multiplier, remaining))
    lo, hi = polynomial(interval(z), coeff, n)
    return plus(remaining, (-hi, -lo))


def verify(beta, n, left, right, direction, nearest):
    rho = F(0) if beta == 1 else F(1, 2)
    g = coefficients(rho, max(n, ORDER+1))
    terminal = terminal_bound(rho, g)
    coeff = [interval(c if beta else c/(j+1)) for j, c in enumerate(g)]
    for j, sign in ((left, direction), (right, -direction)):
        w = F(j, n*16384)
        lo, hi = error_interval(w, beta, coeff, n, terminal)
        assert (lo > 0 if sign == 1 else hi < 0), (n, j, lo, hi)
        print("beta", beta, "N", n, "16384*N*w", j, "sign", sign)
        print("  error times 10^135 in", lo, hi)
    # 157/25 < 2*pi < 44/7 suffices to check the nearest integer.
    assert F(157, 25)*n*16384/right > nearest-F(1, 2)
    assert F(44, 7)*n*16384/left < nearest+F(1, 2)


if __name__ == "__main__":
    verify(1, 70, 101459, 101462, -1, 71)
    verify(0, 89, 103124, 103127, 1, 89)
    print("PASS")
