"""Exact checks for the integral response and the two-atom determinant."""
from fractions import Fraction as F
from math import comb
import sys


sys.dont_write_bytecode = True
import check_orders as series


def determinant():
    mass, f, g, j = series.double_expansions()
    rows = [(f[i], g[i], j[i]) for i in (2, 3, 4)]
    assert rows == [
        (F(1, 24), F(1, 5), F(-5, 24)),
        (F(3, 160), F(39, 160), F(-37, 160)),
        (F(1, 720), F(797, 2880), F(-343, 1440)),
    ]
    a, b, c = rows
    det = sum(a[i] * (b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
              for i in range(3))
    assert det == F(91, 1382400)
    for n in range(series.CUT):
        assert j[n] == -F(n, 2)*mass[n]
    print("Two-atom determinant", det)
    return mass


def responses(mass):
    """D[j] is the coefficient of z_j at mass a = r/2."""
    D = [series.ZERO]
    h = (F(0),) + tuple(F(1, 2**j) for j in range(1, series.CUT + 1))
    gap = series.add(series.ONE, series.scale(h, -1))
    for j in range(1, series.CUT+1):
        D.append(tuple(
            F((-1)**(j+1)*comb(k-1, j-1), 4*j)*mass[k-1] if k >= j else F(0)
            for k in range(series.CUT+1)
        ))
        terms = [series.scale(series.product(*([h]*j)), F((-1)**(j+1), j))]
        if j == 1:
            terms.append(series.scale(series.R, F(-1, 2)))
        for i in range((j+1)//2, j+1):
            part = series.product(series.compose(D[i], series.T),
                                  *([gap]*(2*i-j)), *([h]*(j-i)))
            terms.append(series.scale(part, comb(i, j-i)))
        assert D[j] == series.total(*terms), j
    print("Integral generating function satisfies each triangular equation through",
          series.CUT)
    return D


def cross_check(D):
    # Differentiate the independent homogeneous functionals at P(v) = v.
    values = series.homogeneous_system(4)
    for k in range(1, series.MASS_ORDER+1):
        for j in range(1, 4):
            derivative = F(0)
            for i in range(j+1):
                key = (1,)*(k-1) + (i+1,)
                multiplicity = k if i == 0 else 1
                delta = F((-1)**(i+1)*comb(j, i), j)
                derivative += multiplicity * delta * values[k].terms.get(key, 0)
            assert derivative == 2**k * D[j][k], (j, k, derivative)
    print("First three responses agree with the homogeneous recursion through order",
          series.MASS_ORDER)


if __name__ == "__main__":
    cross_check(responses(determinant()))
    print("PASS")
